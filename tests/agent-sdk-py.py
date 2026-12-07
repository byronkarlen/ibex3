#!/usr/bin/env python3
"""End-to-end Python SDK suite for ibex3-agent (LLP 0017.000 - 0017.003)."""
import errno
import hashlib
import json
import os
import platform
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "sdk" / "python"))

from ibex3_agent import (  # noqa: E402
    ArtifactResult,
    EffectLedgerRecorder,
    IbexAgentClient,
    ToolSpec,
    WorkerError,
)

BIN = os.environ.get("IBEX3_AGENT_BIN", str(ROOT / "target" / "release" / "ibex3-agent"))
IBEX3C = os.environ.get("IBEX3C_BIN", str(ROOT / "target" / "release" / "ibex3c"))
SANDBOX_OS = (
    "strict"
    if sys.platform == "linux" and platform.machine() in ("x86_64", "aarch64")
    else "auto"
)


def test_core_durability_midturn_get_plan_commit_resume_check():
    print("[py] 1. Mid-turn artifact_get, IBXC v2 export/import, plan/commit_plan, resume, check, result_schema, read_timeout_s...")

    midturn_read_bytes = []
    price_box = [100]
    buys = []
    flaky_calls = [0]

    with IbexAgentClient(
        binary=BIN,
        sandbox_os=SANDBOX_OS,
        web_core="all",
        read_timeout_s=15.0,
    ) as client_a:
        def handle_upload(args, ctx):
            art_id = ctx["artifacts"][0]["artifactId"]
            got = client_a.artifact_get(art_id)
            midturn_read_bytes.append(got["bytes"])
            return {"len": len(got["bytes"]), "sha": got["sha256"]}

        def handle_price(args):
            return price_box[0]

        def handle_buy(args):
            buys.append(args["amount"])
            return {"bought": args["amount"]}

        def handle_flaky(args):
            flaky_calls[0] += 1
            if args.get("step") == 2 and flaky_calls[0] == 2:
                raise RuntimeError("transient step 2 failure")
            return {"done": args.get("step"), "attempt": flaky_calls[0]}

        client_a.init_tools([
            ToolSpec(
                name="store.upload",
                description="Accepts opaque artifact and reads it mid-turn",
                effect="effect",
                input_schema={
                    "type": "object",
                    "properties": {"blob": {"x-ibex-artifact": True}},
                    "required": ["blob"],
                },
                handler=handle_upload,
            ),
            ToolSpec(
                name="market.price",
                description="Reads live price",
                effect="read",
                input_schema={"type": "object", "properties": {}},
                handler=handle_price,
            ),
            ToolSpec(
                name="market.buy",
                description="Buys at amount",
                effect="effect",
                input_schema={
                    "type": "object",
                    "properties": {"amount": {"type": "number"}},
                    "required": ["amount"],
                },
                handler=handle_buy,
            ),
            ToolSpec(
                name="flaky.step",
                description="Side-effecting step",
                effect="effect",
                input_schema={
                    "type": "object",
                    "properties": {"step": {"type": "number"}},
                    "required": ["step"],
                },
                handler=handle_flaky,
            ),
        ])

        # 1a. Mid-turn artifact_get
        r_mid = client_a.run("""
            const a = artifacts.fromText("mid-turn-payload-xyz", "text/plain", "note.txt");
            return await tools.store.upload({ blob: a });
        """)
        assert r_mid["ok"], f"mid-turn run failed: {r_mid}"
        assert midturn_read_bytes == [b"mid-turn-payload-xyz"], f"got {midturn_read_bytes}"
        assert r_mid["result"]["len"] == len("mid-turn-payload-xyz")

        # 1b. Idle artifact_get + session state + describe + check
        art_put = client_a.artifact_put(
            b'{"items":[{"id":1,"name":"alpha","pad":"xxxx"},{"id":2,"name":"beta","pad":"yyyy"}]}',
            media_type="application/json",
            label="data.json",
            taint_mask_hex="0x4",
            guest_readable=True,
        )
        art_id = art_put["artifactId"]
        r_bind = client_a.run("""
            const bigPad = "A".repeat(250_000);
            const savedGuestArt = artifacts.fromText("persisted-artifact-body", "text/plain", "saved.txt");
            return { ok: true, len: bigPad.length };
        """)
        assert r_bind["ok"], r_bind
        idle_got = client_a.artifact_get(art_id)
        assert idle_got["bytes"].startswith(b'{"items":')
        assert idle_got["taintMaskHex"] == "0x4"

        desc = client_a.describe(dts_prefix="market.")
        assert "baseStateDigest" in desc
        assert desc["turnEpoch"] >= 2
        assert any(b["name"] == "bigPad" for b in desc.get("bindings", []))
        assert "market" in desc["dts"]

        chk_ok = client_a.check("const x = 1 + 2; return x;")
        assert chk_ok["ok"], chk_ok
        chk_bad = client_a.check("return totallyMissingSymbol + 1;")
        assert not chk_bad["ok"]
        assert any(d["code"] == "E_UNBOUND_IDENT" for d in chk_bad.get("preflightDiagnostics", [])), chk_bad

        # 1c. plan() with live Read -> commit_plan() divergence & success
        plan1 = client_a.plan("const p = await tools.market.price({}); return await tools.market.buy({ amount: p });")
        assert plan1["ok"], plan1
        assert plan1.get("planId"), plan1
        assert len(buys) == 0

        price_box[0] = 500
        div = client_a.commit_plan(plan1["planId"])
        assert not div["ok"], "expected plan_diverged!"
        assert div["exitCode"] == 6, div
        assert len(buys) == 0, "0 buys when plan diverged!"

        plan2 = client_a.plan("const p = await tools.market.price({}); return await tools.market.buy({ amount: p });")
        assert plan2["ok"], plan2
        ok_commit = client_a.commit_plan(plan2["planId"])
        assert ok_commit["ok"], ok_commit
        assert buys == [500]

        # 1d. auto_checkpoint + failed run effectLedger + resume + EffectLedgerRecorder
        recorder = EffectLedgerRecorder()
        r_fail = client_a.run(
            """
            const r1 = await tools.flaky.step({ step: 1 });
            const r2 = await tools.flaky.step({ step: 2 });
            return { r1, r2 };
            """,
            auto_checkpoint=True,
            ledger_recorder=recorder,
        )
        assert not r_fail["ok"]
        assert r_fail.get("preTurnCheckpointId")
        assert r_fail.get("effectLedger")
        assert flaky_calls[0] == 2

        r_res = client_a.run(
            """
            const r1 = await tools.flaky.step({ step: 1 });
            const r2 = await tools.flaky.step({ step: 2 });
            return { r1, r2 };
            """,
            resume={
                "fromCheckpoint": r_fail["preTurnCheckpointId"],
                "ledger": r_fail["effectLedger"],
                "divergencePolicy": "failOnOrphanedCommitted",
            },
        )
        assert r_res["ok"], r_res
        assert flaky_calls[0] == 3, f"expected step 1 replayed, step 2 live -> 3 total, got {flaky_calls[0]}"
        assert r_res["result"]["r1"]["attempt"] == 1
        assert r_res["result"]["r2"]["attempt"] == 3

        # 1e. result_schema + rollback_on_invalid_result
        r_schema_fail = client_a.run(
            "const shouldRollBack = 12345; return { ok: 'nope' };",
            result_schema={
                "type": "object",
                "properties": {"ok": {"type": "boolean"}},
                "required": ["ok"],
            },
            rollback_on_invalid_result=True,
        )
        assert not r_schema_fail["ok"]
        assert r_schema_fail["error"]["kind"] == "result_schema_invalid", r_schema_fail
        desc_after_rb = client_a.describe()
        assert not any(b["name"] == "shouldRollBack" for b in desc_after_rb.get("bindings", []))

        # 1f. Chunked export_checkpoint -> import_checkpoint in fresh worker with reversed tools
        ckpt_id = client_a.checkpoint()
        exported = client_a.export_checkpoint(ckpt_id, chunk_bytes=32768)
        assert exported["bytes"][:4] == b"IBXC"
        assert exported["totalBytes"] == len(exported["bytes"])
        assert exported["sha256"] == hashlib.sha256(exported["bytes"]).hexdigest()
        manifest = exported["artifactManifest"]
        assert len(manifest) >= 2, manifest

        blobs_for_b = []
        for entry in manifest:
            assert "artifactId" in entry, entry
            blobs_for_b.append(client_a.artifact_get(entry["artifactId"]))

    with IbexAgentClient(binary=BIN, sandbox_os=SANDBOX_OS, web_core="all", read_timeout_s=15.0) as client_b:
        client_b.init_tools([
            ToolSpec(name="flaky.step", description="step", effect="effect", input_schema={"type": "object"}, handler=lambda a: {"b": True}),
            ToolSpec(name="market.buy", description="buy", effect="effect", input_schema={"type": "object"}, handler=lambda a: {"bought": a.get("amount", 0)}),
            ToolSpec(name="market.price", description="price", effect="read", input_schema={"type": "object"}, handler=lambda a: 777),
            ToolSpec(name="store.upload", description="upload", effect="effect", input_schema={"type": "object"}, handler=lambda a: {"ok": True}),
        ])
        bindings = []
        for a_got in blobs_for_b:
            put_b = client_b.artifact_put(
                a_got["bytes"],
                media_type=a_got["mediaType"],
                label=a_got["label"],
                taint_mask_hex=a_got["taintMaskHex"],
                guest_readable=a_got["guestReadable"],
            )
            bindings.append({"artifactId": put_b["artifactId"]})
        imp = client_b.import_checkpoint(
            exported["bytes"],
            artifact_bindings=bindings,
            min_taint_mask_hex=exported["taintMaskHex"],
            min_turn_epoch=exported["turnEpoch"],
            activate=True,
            chunk_bytes=32768,
        )
        assert imp["activated"] is True
        r_after = client_b.run("""
            const livePrice = await tools.market.price({});
            const txt = artifacts.text(savedGuestArt);
            return { padLen: bigPad.length, livePrice, txt };
        """)
        assert r_after["ok"], r_after
        assert r_after["result"] == {
            "padLen": 250_000,
            "livePrice": 777,
            "txt": "persisted-artifact-body",
        }, r_after

        # Verify read_timeout_s aborts cleanly with WorkerError("read_timeout")
        with IbexAgentClient(binary=BIN, sandbox_os=SANDBOX_OS, fuel_budget=500_000_000, read_timeout_s=0.15) as c_slow:
            timed_out = False
            try:
                c_slow.run("while (true) {}")
            except WorkerError as exc:
                timed_out = exc.code == "read_timeout"
            assert timed_out, "expected WorkerError('read_timeout') when read_timeout_s expires!"

    print("  PASS  python-sdk-durability-and-rpc")


def test_preludes_and_artifact_json():
    print("[py] 2. --prelude-ibc + --emit-dts auto-discovery + artifacts.jsonOutline/jsonSelect...")
    with tempfile.TemporaryDirectory() as tmp:
        src_path = os.path.join(tmp, "helpers.ts")
        ibc_path = os.path.join(tmp, "helpers.ibc")
        dts_path = os.path.join(tmp, "helpers.d.ts")
        with open(src_path, "w") as f:
            f.write("""
interface Metric { name: string; score: number; }
export function makeMetric(name: string, score: number): Metric { return { name, score }; }
export const FACTOR: number = 3;
""")
        subprocess.run([IBEX3C, src_path, "-o", ibc_path, "--emit-dts", dts_path], check=True)
        assert os.path.exists(dts_path)

        with IbexAgentClient(
            binary=BIN,
            sandbox_os=SANDBOX_OS,
            extra_args=["--prelude-ibc", f"helpers={ibc_path}"],
        ) as client:
            desc = client.describe()
            assert "declare namespace prelude" in desc["dts"], desc["dts"]
            assert "makeMetric" in desc["dts"]
            assert "interface Metric" in desc["dts"]

            payload = json.dumps(
                {"rows": [{"id": i, "tag": f"t-{i}", "junk": "z" * 40} for i in range(1000)]}
            ).encode()
            art_id_box = [0]
            client.init_tools([
                ToolSpec(
                    name="data.load",
                    description="load artifact",
                    effect="read",
                    input_schema={"type": "object"},
                    handler=lambda a: ArtifactResult(art_id_box[0]),
                )
            ])
            put = client.artifact_put(
                payload, media_type="application/json", label="rows.json", guest_readable=True
            )
            art_id_box[0] = put["artifactId"]
            res = client.run("""
                const ref = await tools.data.load({});
                const out = artifacts.jsonOutline(ref);
                const sel = artifacts.jsonSelect(ref, "/rows", { offset: 500, limit: 2, fields: ["id", "tag"] });
                const m = prelude.helpers.makeMetric(sel.value[0].tag, sel.value[0].id * prelude.helpers.FACTOR);
                return { outlineKind: out.type, total: sel.totalLength, m };
            """)
            assert res["ok"], res
            assert res["result"] == {
                "outlineKind": "object",
                "total": 1000,
                "m": {"name": "t-500", "score": 1500},
            }, res

    print("  PASS  python-sdk-preludes-and-artifact-json")


def test_path_resolution_and_prepared_result_schema():
    print("[py] 3. PATH resolution for bare worker name, missing worker ENOENT, and run_prepared result_schema...")
    orig_path = os.environ.get("PATH")
    try:
        with tempfile.TemporaryDirectory() as tmp:
            decoy_dir = os.path.join(tmp, "decoy")
            bin_dir = os.path.join(tmp, "custom-bin")
            os.makedirs(decoy_dir)
            os.makedirs(bin_dir)
            decoy = os.path.join(decoy_dir, "ibex3-agent")
            with open(decoy, "w") as f:
                f.write("#!/bin/sh\nexit 1\n")
            os.chmod(decoy, 0o644)  # non-executable decoy must be skipped
            os.symlink(os.path.abspath(BIN), os.path.join(bin_dir, "ibex3-agent"))

            os.environ["PATH"] = f"{decoy_dir}{os.pathsep}{bin_dir}"
            with IbexAgentClient(sandbox_os=SANDBOX_OS, read_timeout_s=15.0) as client:
                chk = client.check("return 1 + 2;")
                assert chk["ok"], chk

                # Verify run_prepared enforces result_schema & rollback_on_invalid_result identically to run()
                direct_bad = client.run("return 42;", result_schema={"type": "string"})
                assert not direct_bad["ok"], direct_bad
                assert direct_bad["error"]["kind"] == "result_schema_invalid", direct_bad

                prep = client.prepare("const preparedGhost = 99; return 42;")
                prep_id = prep["preparedId"]
                prep_bad = client.run_prepared(
                    prep_id,
                    result_schema={"type": "string"},
                    rollback_on_invalid_result=True,
                )
                assert not prep_bad["ok"], prep_bad
                assert prep_bad["error"]["kind"] == "result_schema_invalid", prep_bad
                desc = client.describe()
                assert not any(b["name"] == "preparedGhost" for b in desc.get("bindings", [])), desc

                prep_ok = client.run_prepared(prep_id, result_schema={"type": "number"})
                assert prep_ok["ok"] and prep_ok["result"] == 42, prep_ok

        # Genuinely missing bare executable fails cleanly with FileNotFoundError (ENOENT)
        try:
            IbexAgentClient(binary="ibex3-agent-definitely-missing-xyz")
            raise AssertionError("expected FileNotFoundError for missing bare binary")
        except FileNotFoundError as exc:
            assert exc.errno == errno.ENOENT, exc

        # Empty PATH must fail cleanly without falling back to system directories
        os.environ["PATH"] = ""
        try:
            IbexAgentClient()
            raise AssertionError("expected FileNotFoundError when PATH is empty")
        except FileNotFoundError as exc:
            assert exc.errno == errno.ENOENT, exc
    finally:
        if orig_path is None:
            os.environ.pop("PATH", None)
        else:
            os.environ["PATH"] = orig_path

    print("  PASS  python-sdk-path-and-prepared-schema")


if __name__ == "__main__":
    test_core_durability_midturn_get_plan_commit_resume_check()
    test_preludes_and_artifact_json()
    test_path_resolution_and_prepared_result_schema()
    print("Python SDK E2E summary: 3/3 passed, 0 failed.")

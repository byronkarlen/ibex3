# Agent Instructions

This repository uses **[cdcstack](https://github.com/ccheever/cdcstack)** and **Linked Literate Programming ([LLP](https://github.com/ccheever/llp))**.

Read [rules/RULES.md](./rules/RULES.md) and [rules/NOT-DOING.md](./rules/NOT-DOING.md) before making substantial changes — they bind.

## Rules and budgets (`cdcstack`)

- `rules/RULES.md` declares the project's loop budgets, structural caps, and five blocking checks. Enforce it with `node scripts/caps.mjs` (self-test: `node scripts/caps.test.mjs`).
- `rules/NOT-DOING.md` is the scope fence. Moving something onto the doing-list requires naming what it unblocks and taking something off in the same change.
- Filesystem issues live under `issues/` (closed under `issues/closed/`). Format and commands are in [docs/issues.md](./docs/issues.md):
  - `node scripts/issue.mjs new "<title>" --systems "<a, b>"`
  - `node scripts/issue.mjs close issues/<file>.md --resolution "<one line>"`
  - `node scripts/issue.mjs check --fix`
- Project workflow skills under `skills/` (capped at 1,100 words each by `caps.mjs`):
  - `ibex-ts-lifter` — writing & lifting hot TypeScript kernels into certified `.ibx.ts` modules (pairs with `ibex3c --ibx --guide`)
  - `orchestrate` — multi-lane program supervision
  - `panel` — four-family blind directional / RFC review (replaces `llp-super-refine` in most cases)
  - `style` — structural judgment, load before large-scale work

## Linked Literate Programming (`llp/`)

- Root document: [LLP 0000](./llp/0000-ibex3.explainer.md).
- Documents live flat in `llp/` (`NNNN-slug.type.md`; dotted sub-LLPs `NNNN.NNN-slug.type.md`). Numbers are never reused and files never move.
- `llp/current/` holds relative links to the active working set (remove the link to archive); `llp/foundation/` holds relative links to the enduring `Active` kernel.
- Only implemented specs bind. Do not write speculative LLPs without an implementer and a date.
- Add `@ref LLP NNNN#section — short gloss` on code implementing a non-obvious documented decision. Update or remove stale `@ref`s when editing referenced code.
- Validate references and metadata with `./ref-check`.

<!-- BEGIN LLP SKILLS MANAGED BLOCK -->
Before editing a subsystem with documented design, orient first: read its
governing LLP, and for non-trivial work invoke `llp-orient` to assemble a
context pack of the constraints the change must respect.

Skills: orient = context before coding · create = author one LLP · review = LLP 0005 loop, scaled to stakes · adopt = set up LLP in any repo or package, install/update the skills · maintain = drift / pre-PR / reconcile / retire / curate (promote → archive → realign)
<!-- END LLP SKILLS MANAGED BLOCK -->

## Working here

- Keep code changes and their LLP updates in the same commit.
- Never `git stash` — the stash stack is global across worktrees. Use a temporary commit.
- Run `./ref-check`, `node scripts/caps.mjs`, and `node scripts/issue.mjs check` before landing.

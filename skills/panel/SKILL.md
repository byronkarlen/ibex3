---
name: panel
description: Take a hard directional decision, or an RFC/LLP that needs refining, to the panel — five frontier models across four families in order of weighted importance (Neon, Fable, Astra, Opus, Grok), mutually blind, one pass (two at most), asked only about fundamental and directional issues. Use instead of llp-super-refine in almost every case. Use when the user says "take it to the panel," "ask the panel," or when a fork in direction is too consequential to decide alone.
---

# panel

Five models across four families, asked the same question, blind to each other, in order of
weighted importance: **Neon, Fable, Astra, Opus, Grok**. You go to the panel to get the
**direction** right — not to finish the design.

## Who sits on it

Seats are listed in descending order of weighted importance (**Neon > Fable > Astra > Opus > Grok**):

| Weight | Seat | Command |
|---|---|---|
| 1 | Neon, xhigh | `agy -p "<prompt>" --model gemini-4-neon-xhigh --effort xhigh --mode plan --sandbox` |
| 2 | Fable, xhigh | `claude -p --model fable --effort xhigh "<prompt>"` |
| 3 | Astra, max | `codex exec -s read-only -m gpt-6.2-astra -c model_reasoning_effort="max" "<prompt>"` |
| 4 | Opus, xhigh | `claude -p --model opus --effort xhigh "<prompt>"` |
| 5 | Grok, xhigh | `grok -p "<prompt>" -m grok-4.7 --effort xhigh` |

Each seat runs the latest model in its family. `--model fable` and `--model opus` always
resolve to the latest of each. Antigravity, Codex and Grok take an exact version, so before
a pass check `agy models`, `codex debug models` and `grok models` (or
[xAI's model list](https://docs.x.ai/docs/models)); if any names a newer model in the seat's
family, use it and update the row.

All five seats sit by default. If a seat fails to start or is out of quota, never silently
substitute another model: say which seat is unavailable (noting its weight on the panel)
and ask whether to proceed short.

Run all seats in parallel, as harness-tracked background tasks, on the same revision of the
same text. No seat sees another's answer.

## When to go

- **A hard decision about direction.** Two architectures, a build-vs-buy, whether to change
  course mid-program. The kind of fork where being wrong wastes the work built on top of it.
- **Refining an RFC or LLP.** One pass before implementation starts.

Not for code review — that is orchestrate's blind multi-family review, on a diff. Not for anything
you would decide above ~80% confidence on your own.

**The panel replaces `llp-super-refine` in almost every case.** Super-refine iterates until
two families agree a document is ready, which spends rounds polishing details that are
cheaper to settle in code. Reserve it for planning a genuinely complex system where a
foundational error would be ruinous and impossible to see until late — and say why when
you reach for it.

## What to ask

**Foundational, directional, structural issues only.** Is this the right problem? The right
approach? Is there a load-bearing assumption that is wrong, a simpler shape that does the
same job, a constraint that kills it? Those are what the panel is for.

Nitpicks are explicitly out of scope. Naming, edge cases, API details, missing error paths —
they get worked out during implementation, where they are concrete and easier to judge.
Resolving them in prose first is effort spent twice.

Every seat gets the same prompt, scoped like this:

```
You are one reviewer on a panel. Do not spawn agents, clone anything, run remote
commands, or edit files. Read only.

<the document, or the decision with its context and the options>

Report only fundamental issues: wrong problem, wrong approach, a load-bearing
assumption that does not hold, a materially simpler design, a constraint that
breaks it. At most five, most serious first. For each: the issue, why it is
fundamental, and what you would do instead.

Do not report nitpicks, naming, edge cases, or details that implementation will
surface. If you have no fundamental concerns, say so — that is a useful answer.
For a decision: state which option you would choose and your confidence as a
number.
```

## Passes

**One pass by default.** Run a second only when the first changed the direction — the
revised direction deserves a look of its own. Never a third: if two passes have not
converged, the disagreement is the finding, and it goes to the user.

## Reading the results

- **Agreement across families is signal.** Fable and Opus are both Anthropic; three or more
  distinct families raising the same fundamental issue is close to a fact, and cross-family
  agreement carries more weight than two seats from the same family.
- **Weight informs how to read splits and lone flags.** Seats carry weight in panel order:
  **Neon > Fable > Astra > Opus > Grok**. Weigh higher-ranked seats more heavily when seats
  diverge or when deciding which concerns matter most.
- **A concern only one seat raises is a hypothesis.** Check it yourself before acting on it,
  starting with higher-weight seats.
- **A split on direction is not a mechanical vote to count.** Bring it to the user with each
  side's strongest argument and which seats hold it.
- Anything a seat raises that is below the bar goes on a list for implementation, not into
  another round.

For an LLP, record each review actually received — one provenance-tracked artifact per seat,
never fabricated, never summarized into one — following the repository's own review-artifact
and privacy rules where it declares them (otherwise as `llp-review` does).

## Report

List seats in panel order (`Neon, Fable, Astra, Opus, Grok`):

```
PANEL: <question or document>        <seats that sat> · pass <N>

DIRECTION     <what the panel converged on, or "split">
AGREED        <fundamental issues raised by two or more seats>
SINGLE-SEAT   <issues one seat raised — checked: held up / did not>
SPLIT         <where seats disagreed on direction, each side's best argument>
DEFERRED      <below-the-bar items, left for implementation>
NEXT          <revise and implement / second pass / needs you>
```

Then move. The point of the panel is to start implementation pointed the right way, not
to start it later.

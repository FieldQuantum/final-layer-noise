# Proof optimizations

[Working paper](../paper/) · [Manuscript versions](../manuscript-versions/) · [Lean guide](../lean/Paper/README.md)

Each dated directory is a self-contained draft with its own sources, PDFs and handoff notes. The timestamp records when the source package was assembled, in Beijing time (UTC+08:00). Keep relative filenames stable for LaTeX. Add a new directory for a revised proof.

| Package time | Changes | Review material | Lean status |
| --- | --- | --- | --- |
| [2026-12-24 21:44:17](./2026-12-24_214417/) | Two band comparisons and a joint row and column sum give a constant sufficient mean loss count at fixed accuracy. | [SM](./2026-12-24_214417/SM.pdf) · [Source](./2026-12-24_214417/SM.tex) · [Lean handoff](./2026-12-24_214417/#lean-handoff) | [33 finite and scalar results](./2026-12-24_214417/BandNoiseAudit.lean) checked. Circuit instantiation pending. |
| [2026-12-24 20:11:08](./2026-12-24_201108/) | One boundary count, one induction for past and future rows, and a sharper TV prefactor. | [SM](./2026-12-24_201108/SM.pdf) · [Figures S7–S8](./2026-12-24_201108/figures-SM/SM-block-figures.tex#L97) · [Lean handoff](./2026-12-24_201108/#lean-handoff) | New steps and the sharper bound await formalization |
| [2026-12-24 18:13:09](./2026-12-24_181309/) | S2.4 witness count and S3 first stopping rectangles. S9 summarizes two depth bounds. | [SM](./2026-12-24_181309/SM.pdf) · [Depth note](./2026-12-24_181309/depth/depth-bound.pdf) · [Lean handoff](./2026-12-24_181309/#lean-handoff) | New arguments await formalization |

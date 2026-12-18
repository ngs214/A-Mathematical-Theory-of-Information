# A Mathematical Theory of Information

Yihan Nie · 18 December 2026 · *To Claude E. Shannon*

[Interactive website](https://ngs214.github.io/A-Mathematical-Theory-of-Information/) · [Lean 4 proofs](https://ngs214.github.io/A-Mathematical-Theory-of-Information/proofs.html) · [中文网站](https://ngs214.github.io/A-Mathematical-Theory-of-Information/zh.html) · [中文证明索引](https://ngs214.github.io/A-Mathematical-Theory-of-Information/proofs-zh.html) · [Read the paper](A-Mathematical-Theory-of-Information.pdf) · [LaTeX source](A-Mathematical-Theory-of-Information-source.zip) · [BibTeX](citation.bib)

[![A Mathematical Theory of Information](preview.png)](https://ngs214.github.io/A-Mathematical-Theory-of-Information/)

What must be preserved when the question is still unknown? The paper starts with four points, compares channels by their uses, and asks when a single number captures the comparison.

## Reading guide

| Question | Pages |
| --- | --- |
| What is information? | 1, 6–9 |
| How do we compare two channels? | 10–12 |
| How do we measure information? | 13–25 |
| How does information combine? | 26–43 |
| When does one number suffice? | 44–55 |
| Why Shannon capacity? | 56–58 |

Open [index.html](index.html) or [zh.html](zh.html) in a browser after downloading the repository. The interactive examples run locally without a build step. All page references use the 70-page author preprint.

## Lean 4 formalization

[Browse the 61 numbered entries](https://ngs214.github.io/A-Mathematical-Theory-of-Information/proofs.html) · [Lean project](lean/) · [Download source](https://ngs214.github.io/A-Mathematical-Theory-of-Information/lean/releases/submission.zip) · [Source and audit logs](https://ngs214.github.io/A-Mathematical-Theory-of-Information/lean/releases/complete.zip) · [Checksums](lean/releases/SHA256SUMS)

The [proof browser](https://ngs214.github.io/A-Mathematical-Theory-of-Information/proofs.html#T1) connects each result to its PDF page, Lean types, source files and axiom dependencies. The [extended index in Chinese](https://ngs214.github.io/A-Mathematical-Theory-of-Information/lean/review/index.html) also covers unnumbered claims and displayed formulas. The formalization uses the exact LaTeX archive listed in [SHA256SUMS.txt](SHA256SUMS.txt).

Two clean builds checked all 337 modules with Lean 4.19.0 and pinned mathlib dependencies. The recursive [axiom audit](lean/verification.txt) found only `propext`, `Classical.choice` and `Quot.sound`. Lean verifies the formal statements. Language models helped write the proofs and compare the formalization with the paper. The full download includes the review notes, build logs and declaration audits for independent inspection.

With Lean 4.19.0, Lake and Python 3.10+ on Linux or WSL, run the following from the repository root.

```bash
cd lean
lake exe cache get
lake build
python3 scripts/rebuild.py local
python3 scripts/verify.py local
```

See the [reproduction guide](lean/README.md) for the public dependency cache option. The full download includes the original logs for both builds.

## Rebuilding the paper

Extract the source archive into an empty folder. In that folder run `pdflatex -interaction=nonstopmode -halt-on-error main.tex` three times with the included bibliography. To regenerate the bibliography after changes, use `latexmk -pdf main.tex`.

The author used language models for proofs and prose. The four-point channel comes from [Cubitt, Leung, Matthews and Winter, Definition 18](https://arxiv.org/pdf/1003.3195#page=11).

The bundled Source Serif 4 and Inter fonts are distributed under the SIL Open Font License. The [Source Serif 4](fonts/source-serif-4-LICENSE.txt) and [Inter](fonts/inter-LICENSE.txt) license files apply to the fonts.

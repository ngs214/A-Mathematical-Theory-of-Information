# A Mathematical Theory of Information

Yihan Nie · 18 December 2026 · *To Claude E. Shannon*

[Interactive website](https://ngs214.github.io/A-Mathematical-Theory-of-Information/) · [中文网站](https://ngs214.github.io/A-Mathematical-Theory-of-Information/zh.html) · [Read the paper](A-Mathematical-Theory-of-Information.pdf) · [LaTeX source](A-Mathematical-Theory-of-Information-source.zip) · [BibTeX](citation.bib)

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

## Rebuilding the paper

Extract the source archive into an empty folder. In that folder run `pdflatex -interaction=nonstopmode -halt-on-error main.tex` three times with the included bibliography. To regenerate the bibliography after changes, use `latexmk -pdf main.tex`.

The author used language models for proofs and prose. The four-point channel comes from [Cubitt, Leung, Matthews and Winter, Definition 18](https://arxiv.org/pdf/1003.3195#page=11).

The bundled Source Serif 4 and Inter fonts are distributed under the SIL Open Font License. The [Source Serif 4](fonts/source-serif-4-LICENSE.txt) and [Inter](fonts/inter-LICENSE.txt) license files apply to the fonts.

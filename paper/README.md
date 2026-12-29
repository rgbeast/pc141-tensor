# A sharp spin-two criterion for the physical mass gap from tensor Wightman data

Grigory I. Rubtsov · December 2026

[Manuscript](../paper.pdf) · [LaTeX source](main.tex) · [Lean source map](lean-map.md) · [Proof verification](../README.md#reproduction) · [Observations](../observations/README.md)

The main theorem takes an admissible mixed tensor Wightman hierarchy, a symmetric conserved stress tensor generating local time translations on every field, and a positive timelike spin-two threshold. It yields a physical gap at least half that threshold in every cyclic realization. The hypotheses still have to be established in a physical Yang–Mills phase. The application uses the public [TensorWightman v1.0.0 source](https://github.com/rgbeast/TensorWightman/tree/29dc10e95a256338594ace80c7468d945cf5fea1) and its [companion article](https://github.com/rgbeast/TensorWightman/releases/download/v1.0.0/paper.pdf).

## Reading the paper

| Sections | Question | Main source files |
|---|---|---|
| 1–2 | What does the universal implication assume and prove? | [Introduction](introduction.tex), [hypotheses](hypotheses.tex) |
| 3–4 | How does the measured tensor channel enter the signed energy flux? | [Stress law](stress.tex), [charge identity](charge.tex) |
| 5–6 | Where does the sharp factor come from? | [Continuation and transverse tail](continuation.tex), [maximum-modulus proof](sharp.tex), [figure](strip.tex) |
| 7 | What are the two lower edges and what attains the bound? | [Edges and free example](edges.tex) |
| 8–9 | How much information about the hierarchy is needed? | [Shear autocorrelation](shear.tex), [linear functional](single.tex) |
| 10–11 | Which limits preserve the certificate? When can finite data be misleading? | [Limits](limits.tex), [examples and matching](obstructions.tex) |
| 12–13 | What is new relative to [Stage I](https://github.com/OpenRSI-Foundation/physics-commons/issues/5218), and what has Lean checked? | [Comparison and PC-141](discussion.tex), [verification](verification.tex), [references](references.tex) |
| A–B | How can bounded-time observations miss an interval of gaps? How many heavy masses suffice in the additive case? | [Continuous family](family.tex), [size bounds](count.tex) |

The PDF's green application identifiers lead to file and line numbers in the proof index. Selecting a name there returns to the first occurrence. Library names open the exact public revision. For direct links to both sets of files, use the [Markdown index](lean-map.md).

The Lean claim covers the declarations recorded in the verification reports. The algebraic matching lemma in Section 11 has a [formal proof](../observations/PC141MassMatching.lean). Its free-multiplet application at separated events and both appendices are paper proofs. In particular, the massive single-species sharpness witness in Section 7 is formalized, while the massless multiplet argument in Section 11 is separate.

## Build

Use Git, Python 3.11 or newer, a modern XeLaTeX installation with TikZ and the usual LaTeX packages listed in [main.tex](main.tex), and the TeX Gyre Pagella, TeX Gyre Pagella Math, DejaVu Sans Mono and Lato fonts. Run from the application root.

```sh
python3 -B verification/dependency.py --fetch
sh paper/build.sh
```

The first command fetches only the pinned Git library if absent. An existing checkout is checked in place. The paper build needs neither compiled Mathlib nor compiled proof objects. It works offline with the pinned source checkout. The script checks the joint report, the input digests and the four subsidiary reports, validates citations and Lean declaration locations, runs XeLaTeX three times with shell escape disabled, rejects final-pass warnings and underfull or overfull boxes, and copies the resulting PDF to the application root. Its working files stay under `.work/paper`. The date used for reproducibility is fixed. Different font files or TeX distributions can change the PDF bytes.

## Additional checks

With `pypdf` installed, verify the rendered navigation without network access.

```sh
python3 -B paper/check_pdf.py
```

This checks the named destinations, reciprocal links between the article and the proof index, the set of cited bibliography keys, and the exact library URLs. It does not check the availability of remote servers. To update the Markdown map after an intentional change to declarations or citations, run `python3 -B paper/links.py --write-map`, rebuild, and review the diff.

The build also runs [shear_table.py](shear_table.py) for Appendix B. This script uses Python standard-library rational arithmetic to bound both endpoints of each of ten intervals. It reports an error if either interval endpoint would give a different integer count. This is a numerical check with explicit remainder bounds. It is separate from the Lean verification.

The earlier [short supplement](../probe/fixed.pdf) explains the fixed-insertion and three-function results. Its separate build uses Bash, XeLaTeX and Poppler utilities. Run `bash probe/build.sh`.

The [joint Lean verification](../README.md#reproduction) is a separate step. Rebuilding the PDF alone cannot establish any of the mathematical claims.

# Coherent Sealing for the Berkeley model

[Paper (PDF)](paper/CoherentSealing.pdf) · [TeX source](paper/CoherentSealing.tex) · [Lean proofs](Canonical) · [Axiom audit](Audit.lean)

The [Berkeley Inner Model Theory Group](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf) compares the canonical model in different forcing extensions by passing to a common collapse. Do the comparisons factor through the model in an intermediate universe?

Under a proper class of supercompact cardinals, the paper gives a proposed affirmative proof using the tower and companion results listed in §2. For each successive pair of set forcing extensions it constructs an external elementary map preserving the club predicate. The maps compose along chains. The key step is to recover a canonical set of ordinals in the intermediate universe whose tower image is the **entire** original image. This extends the comparison problem studied for [families of universally Baire sets](https://github.com/vltanh/lean4-ub-powerset-sealing).

The paper also gives an exact preservation criterion in §7. The expanded model stays fixed precisely when the extension adds no countable sequences of ordinals. The example in §10 explains the limit for CH. A countably closed collapse can change ambient CH while leaving the expanded model fixed. The preservation needed for this example already follows from the Berkeley manuscript.

## Checking the proof

| Paper | Key step | Lean files |
| --- | --- | --- |
| §3, Lemma 3.1 | Fix one sample before the arbitrary extension. Copy the old argument of a mixed term by its table of forcing decisions. | [Hull](Canonical/Hull.lean), [Amalgamation](Canonical/Amalgamation.lean) |
| §3, Lemmas 3.2–3.3 | Derive minimum decisions from amalgamation and pull back dense sets using the generic seed. | [Minimum](Canonical/Minimum.lean), [Generic](Canonical/Generic.lean) |
| §4, Lemma 4.1 | Meet the image decision and every limit requirement for tuples from an old cover. Apply closure to the actual new input. | [Cover](Canonical/Cover.lean), [Bridge](Canonical/Bridge.lean) |
| §§4–5, Proposition 5.1 | Transfer both signs of a tree test. Use an exact input for each target ordinal, including ordinals outside the pointwise range. | [Transport](Canonical/Transport.lean), [Range](Canonical/Range.lean), [Bridge](Canonical/Bridge.lean) |
| §§5–6 | Apply recovery to the lower tower, compare heights and descend elementary embeddings. | [Range](Canonical/Range.lean), [Coherence](Canonical/Coherence.lean) |

**Formal scope.** Lean verifies set-sized implications. For the assembled range argument read the hypotheses of `Comparison`, `Chart` and `range_inclusion` in [Bridge.lean](Canonical/Bridge.lean). The proof of `trace_alone_fails` illustrates why checking old coordinates alone is insufficient. Section 11 lists the mathematical inputs that remain on paper. They include the forcing and tower constructions, realization of the coding hypotheses, existence of a generic seed and the construction of the two trees. The class-model theorem and its applications have no end-to-end Lean verification.

## Reproducing the checks

Use Lean and Mathlib 4.19.0, Bash and Python 3. With elan installed, run from the repository root

```sh
lake exe cache get
./check.sh
```

The script builds the library, checks for proof escapes and checks the axiom reports for 29 declarations. It allows only `propext`, `Classical.choice` and `Quot.sound`. Mathematical hypotheses are explicit arguments and must be examined separately.

To rebuild the paper with a TeX installation including AMS, Latin Modern and microtype, run

```sh
cd paper
for pass in 1 2 3; do pdflatex -halt-on-error -interaction=nonstopmode CoherentSealing.tex || exit 1; done
```

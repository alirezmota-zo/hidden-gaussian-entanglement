# How much Gaussian entanglement can local spectra miss?

**Revision of 26 December 2026.** The byline, dedication and contribution statement have been standardized. The statements, assumptions and proof arguments are unchanged.

Ali Reza Motavalli · Independent researcher · 22 December 2026, revised 24 December 2026 · Unrefereed research preprint

[Paper](hidden.pdf) · [LaTeX](hidden.tex) + [cactus extension](CactusExtension.tex) · [complete reproducibility ZIP](hidden_entanglement_complete.zip) · [Main Lean theorem](lean/HiddenEntanglement.lean) · [Build](verification.txt) · [Kernel replay](kernel-replay.txt) · [Numerics](checks.txt)

## Result

Fix any integer k ≥ 2. Put m = 2(⌊k/2⌋+1) and choose any n ≥ 9. The two connected pure real Gaussian states have N = 2mn sites. Every site has mean occupation 25/44. Every labelled subsystem of size at most k has identical reduced spectra. One- and two-site spectra single out the same half A in both systems, so no permutation can fix the entropy discrepancy while preserving the small spectra.

The Rényi-2 difference on A is 2n log((1+2⁻ᵐ)/(1−2⁻ᵐ)) nats. The von Neumann difference is at least this large. At fixed k the coefficient of N stays positive. The result concerns spectra. The reduced density matrices themselves can differ. If k increases with system size the coefficient changes.

## Revised weighted-cycle and cactus extremality

The uniformly weighted cycle maximizes the determinant contrast of a single sign twist among positive weighted simple-cycle contractions. Under the specified flat-involution Gaussian model, a balanced bipartite cactus cut with absolute adjacency norm ≤1 has asymptotically sharp von Neumann hidden gap per site (7/4)ζ(3)(L−1)m₀⁻³, where m₀=2(⌊k/2⌋+1), and sharp asymptotic Rényi-2 gap 2q^(m₀/2)/m₀ with q=(√L−1)/(√L+1). Finite upper and lower bounds differ by the factor m₀/(m₀−1). The proof uses the classical matrix-forest expansion and a normalized rotation-orbit AM–GM comparison, then a Schur complement telescoping argument.

This class-specific result does not close the unrestricted spectral-ceiling problem. The subsequent [bounded-energy Gaussian entanglement preprint](https://github.com/alirezmota-zo/bounded-energy-gaussian-entanglement) already establishes growing-cutoff energy-only persistence, unrestricted O(k⁻²) and folded-cube Ω(k⁻⁵ᐟ²) bounds, and the sharp relaxed moment-only Θ(k⁻²) barrier. The preceding manuscript remains available at [commit 405b568](https://github.com/alirezmota-zo/hidden-gaussian-entanglement/tree/405b5687b3bb248724cbebad7131d6ef7bdd68f8).

## Where to start in Lean

All the following declarations are in the namespace GaussianLoops.Tilt.

| File | Main declaration and content |
| --- | --- |
| [HiddenEntanglement.lean](lean/HiddenEntanglement.lean) | hidden_entropy quantifies over k, n, both matrices, the half and all permutations. |
| [Result.lean](lean/Result.lean) | separation, fixes_half and inequivalent combine the exact matrix claims. |
| [Network.lean](lean/Network.lean) | state and weave specify the construction. |
| [VonGap.lean](lean/VonGap.lean) | entanglement proves the extensive von Neumann gap from the thermal integrals and shifted determinants. |
| [WalkMoments.lean](lean/WalkMoments.lean) | local_powers transfers low spectral moments from all small sets to any cut. |
| [EntropyBound.lean](lean/EntropyBound.lean) | local_to_global bounds the Rényi-2 difference under a squared-mode ceiling. |
| [Sharpness.lean](lean/Sharpness.lean) | lower_rate gives a labelled balanced-ring witness with the same exponential and inverse-degree factors. |

The seven additive modules in namespace `HiddenCactus` verify actual determinant multilinearity, exact forest determinant classification, rotation invariance, finite product and AM–GM, and [actual_normalized_det_min](lean/CactusDetMin.lean): the normalized determinant of a stochastic cycle with p,q≥0, p+q=1, equal positive products and z∈[0,1] is minimized by uniform p=q=1/2. It is valid for arbitrary finite additive commutative groups and shifts (with coincident destinations summed). The passage via Perron similarity, strict equality, signed full-cycle determinant contrast, cactus Schur complement and final entropy assembly are written proofs rather than end-to-end Lean.

The statements use positive definite matrices and the normal-mode formula for a Gaussian reduction. The code checks multiset equality with multiplicities, per-site energy from the covariance, precision connectivity, the two entropy formulas on the specified cut and impossibility of matching all mode lists by any permutation. The standard Gaussian correspondence with state vectors, density operators and product unitaries is explained in the paper. The strengthened sparse realization, the minimax bound over all permutations, the general covariance extension, the zeta asymptotic and the bound under energy alone are analytic arguments. Section 7 gives the exact division.

Six supporting files are included unchanged from the [preceding preprint](https://github.com/alirezmota-zo/gaussian-two-copy). They are Links, Marginals, Extremes, ShiftCycle, CycleFactor and RingEntropy. The two balanced-ring sign conventions differ from the equal-angle formula in the text by a common parity on all b sites, which does not affect any spectrum.

## Reproduce the formal check

Lean 4.34.1 and Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612 are pinned in the project. With elan, git, and access to the pinned dependencies, run from the extracted directory

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean ../ProjectReplay.lean
```

The supplied compiler log was produced by running the Lean compiler in dependency order into an empty output directory with a prebuilt copy of that Mathlib revision. The fresh dependency-order source closure covered all 34 modules with strict warnings-as-errors and native kernel replay. ProjectReplay.lean calls LeanChecker.replayFromImports for each. No proof placeholders or custom axioms are used. Replay trusts the imported dependencies. The Lake commands are the portable rebuild route.

## Numerical and manuscript files

With Python 3 and NumPy, run `python3 -B checks.py` from the extracted directory. The script enumerates all one-, two- and three-site subsets of the 72-site tilted and 32-site sparse systems, samples larger systems, and evaluates the scaled von Neumann gap at increasing ring lengths. Roundoff can differ across machines. The report used NumPy 2.3.5. The separate `python3 -B exact_cactus_checks.py` uses Python Fraction arithmetic only and verified 300 weighted stochastic-cycle cases plus 1,440 one-flip cactus determinant contrasts; finite tests are not a proof.

Build the paper with `tectonic hidden.tex`. Verify the extracted payload with `shasum -a 256 -c SHA256SUMS`. Compiled Lean objects and third-party dependencies are excluded from the archive.

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.**  OpenAI ChatGPT and Codex assisted with mathematical development, formalization, computation, literature review and drafting; Google Gemini assisted with mathematical critique and refinement. The manuscript has not been peer reviewed.

## Revision record

OpenAI Codex assisted with the citation review, editing and typesetting of this revision. The [revision record](REVISION-2026-12-26.md) distinguishes these edits from the earlier proof checks. The original contribution disclosures remain in the manuscripts.

---

[Voluntary gifts](https://alirezmota-zo.github.io/donate)

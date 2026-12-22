# How much Gaussian entanglement can local spectra miss?

Ali Reza Motavalli · Independent researcher · 22 December 2026 · Research draft

[Paper](hidden.pdf) · [LaTeX](hidden.tex) · [Main Lean theorem](lean/HiddenEntanglement.lean) · [Build](verification.txt) · [Kernel replay](kernel-replay.txt) · [Numerics](checks.txt)

## Result

Fix any integer k ≥ 2. Put m = 2(⌊k/2⌋+1) and choose any n ≥ 9. The two connected pure real Gaussian states have N = 2mn sites. Every site has mean occupation 25/44. Every labelled subsystem of size at most k has identical reduced spectra. One- and two-site spectra single out the same half A in both systems, so no permutation can fix the entropy discrepancy while preserving the small spectra.

The Rényi-2 difference on A is 2n log((1+2⁻ᵐ)/(1−2⁻ᵐ)) nats. The von Neumann difference is at least this large. At fixed k the coefficient of N stays positive. The result concerns spectra. The reduced density matrices themselves can differ. If k increases with system size the coefficient changes.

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

The statements use positive definite matrices and the normal-mode formula for a Gaussian reduction. The code checks multiset equality with multiplicities, per-site energy from the covariance, precision connectivity, the two entropy formulas on the specified cut and impossibility of matching all mode lists by any permutation. The standard Gaussian correspondence with state vectors, density operators and product unitaries is explained in the paper. The strengthened sparse realization, the minimax bound over all permutations, the general covariance extension, the zeta asymptotic and the bound under energy alone are analytic arguments. Section 7 gives the exact division.

Six supporting files are included unchanged from the [preceding preprint](https://doi.org/10.5281/zenodo.25513828). They are Links, Marginals, Extremes, ShiftCycle, CycleFactor and RingEntropy. The two balanced-ring sign conventions differ from the equal-angle formula in the text by a common parity on all b sites, which does not affect any spectrum.

## Reproduce the formal check

Lean 4.34.1 and Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612 are pinned in the project. With elan, git, and access to the pinned dependencies, run from the extracted directory

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean ../ProjectReplay.lean
```

The supplied compiler log was produced by running the Lean compiler in dependency order into an empty output directory with a prebuilt copy of that Mathlib revision. The two compiler invocations covered all 27 modules. ProjectReplay.lean calls LeanChecker.replayFromImports for each. No proof placeholders or custom axioms are used. Replay trusts the imported dependencies. The Lake commands are the portable rebuild route.

## Numerical and manuscript files

With Python 3 and NumPy, run `python3 -B checks.py` from the extracted directory. The script enumerates all one-, two- and three-site subsets of the 72-site tilted and 32-site sparse systems, samples larger systems, and evaluates the scaled von Neumann gap at increasing ring lengths. Roundoff can differ across machines. The report used NumPy 2.3.5.

Build the paper with `tectonic hidden.tex`. Verify the extracted payload with `shasum -a 256 -c SHA256SUMS`. Compiled Lean objects and third-party dependencies are excluded from the archive.

OpenAI Codex assisted with the mathematics, proofs, numerical checks and writing. Priority has not been established. The manuscript has not been peer reviewed.

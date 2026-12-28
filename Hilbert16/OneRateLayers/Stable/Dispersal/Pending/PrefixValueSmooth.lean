import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.AnalyticStepAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.PrefixValueSmooth
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LatePrefixFinite
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.TruncationWeightSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The prefix functions of a stable jet are real analytic

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

/- Proof sketch. `⊤ = ω`: prove real analyticity at each point `x₀` of the (open) domain.
(1) Finiteness: for fixed `j, α` the set of matching multi-indices
`{β | (stablePresentation …).Matches j hj α β}` is finite (all exponents are lexicographically positive,
`stableExponent_positive`; matching fixes the prefix sum of positive vectors supported on early arguments,
whose leading entries are bounded below — iterated left finiteness, as in
`PrefixLeftFinite.addSubmonoid_closure`), and it does not depend on `d`. So each extraction is a finite
sum of products of `smallTaylorCoeff value (pointAt j x) β` (holomorphic in `x`: `analyticOnNhd_stableValue`,
`AnalyticOnNhd.iteratedFDeriv`, composed with the holomorphic `pointAt j`) and powers of `shifted`
(holomorphic): each `extract` is holomorphic on the extraction domain.
(2) Case `stableInverseIndex A < j`: the weight is `1`, and `h₀` (index 2) is early. Every summand of
`stableValue … κ d` carries the factor `y.1 2 ^ d`, so its Taylor coefficients vanish for `β 2 < d`;
matching bounds `β 2` on the finite set above. Hence only finitely many `d` give a nonzero summand,
the `tsum` is a finite sum (`tsum_eq_sum`) of holomorphic functions, real analytic by `restrictScalars`.
(3) The case `j ≤ stableInverseIndex A` is the separate sheet `contDiffOn_stablePrefixValue_early`
(Pending/PrefixValueSmoothEarly.lean, through the bidisk estimates). Inputs here: finiteness of the matching
multi-indices `FlagPresentation.matches_finite` (Pending/MatchesFinite.lean), holomorphy of the extractions
`FlagPresentation.analyticOnNhd_extract` (Pending/ExtractAnalytic.lean) and the finite late sum
`stablePrefixValue_late_eq_sum` (Pending/LatePrefixFinite.lean, on the wide domain, which contains the prefix
domain); then `ContDiffOn` of a finite sum of holomorphic functions (`AnalyticOnNhd.restrictScalars`,
`AnalyticOnNhd.contDiffOn`). -/
private theorem stablePrefixDomain_subset_domain (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E) (j : ℕ) :
    stablePrefixDomain X C word Y j ⊆ {x | complexOrdinaryPart x ∈ E.domain} := by
  intro x hx
  exact (stablePresentation X C word Y 0 0).ordinaryDomain_chart hx.1.1

private theorem contDiffOn_stableBandWeight (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (E : FlagChartExtension D)
    (j κ d : ℕ) :
    ContDiffOn ℝ ⊤ (stableBandWeight X C word A E j κ d) {x | complexOrdinaryPart x ∈ E.domain} := by
  by_cases hj : j ≤ stableInverseIndex A
  · have heq : stableBandWeight X C word A E j κ d = fun x => (stableTruncationWeight X C word A E κ d x : ℂ) := by
      funext x
      simp [stableBandWeight, hj]
    rw [heq]
    exact contDiffOn_stableTruncationWeight X C word A E κ d
  · have heq : stableBandWeight X C word A E j κ d = fun _ => 1 := by
      funext x
      simp [stableBandWeight, hj]
    rw [heq]
    exact contDiffOn_const

private theorem contDiffOn_stableBandWeight_prefixDomain (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (j κ d : ℕ) :
    ContDiffOn ℝ ⊤ (stableBandWeight X C word A E j κ d) (stablePrefixDomain X C word Y j) :=
  (contDiffOn_stableBandWeight X C word A E j κ d).mono (stablePrefixDomain_subset_domain X C word Y j)

/-- After the first index of the inverse leading clock the prefix functions of a stable jet are real analytic on their
domain. Source: `07-regular.tex:459–509`. -/
theorem contDiffOn_stablePrefixValue_late (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (hσ : stableInverseIndex A < j) :
    ContDiffOn ℝ ⊤ (stablePrefixValue X C word Y j hj α) (stablePrefixDomain X C word Y j) := by
  classical
  obtain ⟨Dd, hDd⟩ := stablePrefixValue_late_eq_sum X C word Y j hj α hσ
  have hwide : stablePrefixDomain X C word Y j ⊆ stableWideDomain X C word Y j := by
    intro x hx
    rcases hx.1 with ⟨hord, hroom⟩
    change (stablePresentation X C word Y 0 0).pointAt j x ∈ stableRoom (B := B) Y at hroom
    rcases hroom with ⟨hordinary, hbox, htheta⟩
    exact ⟨hord, ⟨hordinary, hbox, lt_of_lt_of_le htheta (by norm_num)⟩⟩
  have hdom : stablePrefixDomain X C word Y j ⊆
      (stablePresentation X C word Y 0 0).extractDomain j := fun _ hx => hx.1
  let f : ComplexSpace (n + k) → ℂ :=
    ∑ d ∈ Finset.range (Dd + 1),
      fun x => (stablePresentation X C word Y (stableCharge A α) d).extract j hj α x
  have han : AnalyticOnNhd ℂ f (stablePrefixDomain X C word Y j) := by
    dsimp [f]
    apply Finset.analyticOnNhd_sum
    intro d hd
    exact ((stablePresentation X C word Y (stableCharge A α) d).analyticOnNhd_extract
      j hj α).mono hdom
  have hcont : ContDiffOn ℝ ⊤ f (stablePrefixDomain X C word Y j) :=
    (han.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  apply hcont.congr
  intro x hx
  simpa [f, Finset.sum_apply] using hDd x (hwide hx)

end Hilbert16.OneRateLayers

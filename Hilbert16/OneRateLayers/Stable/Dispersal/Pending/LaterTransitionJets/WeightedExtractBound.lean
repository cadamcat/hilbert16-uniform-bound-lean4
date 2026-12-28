import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.LaterTransitionJets.TransitionLate
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableJetGevreyWide
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedTaylorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Inverse-clock degrees of a weighted extraction

Before the first index of the inverse leading clock, the band-`j` extraction of the stable value
of charge `κ` and inverse-clock degree `d` is bounded by a Gevrey term
`G^{d+1} d! ((4/3) |h₀|)^d` times a polynomial in `d` and in the sizes of the shifted arguments.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- A product of nonnegative bound factors is monotone in the factors. -/
private theorem weightedExtract_term_monotone {a p p' g f r r' w w' : ℝ} (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hf : 0 ≤ f) (hp : 0 ≤ p) (hpp : p ≤ p') (hr : 0 ≤ r) (hrr : r ≤ r')
    (hw : 0 ≤ w) (hww : w ≤ w') : a * p * g * f * r * w ≤ a * p' * g * f * r' * w' := by
  have hp' : 0 ≤ p' := hp.trans hpp
  have hr' : 0 ≤ r' := hr.trans hrr
  have h1 : a * p ≤ a * p' := mul_le_mul_of_nonneg_left hpp ha
  have h2 : a * p * g ≤ a * p' * g := mul_le_mul_of_nonneg_right h1 hg
  have h3 : a * p * g * f ≤ a * p' * g * f := mul_le_mul_of_nonneg_right h2 hf
  have hpos : 0 ≤ a * p' * g * f := mul_nonneg (mul_nonneg (mul_nonneg ha hp') hg) hf
  have h4 : a * p * g * f * r ≤ a * p' * g * f * r' := mul_le_mul h3 hrr hr hpos
  exact mul_le_mul h4 hww hw (mul_nonneg hpos hr')

/-- **Weighted extraction bound.** For `lead < j ≤ σ(i)` and a prefix `α`, there are constants
`Cb ≥ 0` and `Nb` such that at every point `x` whose ordinary part lies in the chart data with
bounded arguments in the enlarged box, with `|Θ| ≤ 1/4` at the band-`j` evaluation point and the
shifted arguments of band `j` at most `Wsh ≥ 1`, every inverse-clock degree `d` of the extraction
is at most `Cb Wsh^Nb (1 + d)^Nb G^{d+1} d! ((4/3) |h₀|)^d`, `h₀` the value of slot `2` at the
band-`j` evaluation point and `G` the Gevrey constant of the derived coefficients.

Proof sketch. `FlagPresentation.extract_eq_sum` with `matches_finite`; for each matching
`β` (supported on the arguments early at `j`, `Matches`.1) take `Cβ` from
`stableValue_smallTaylorCoeff_bound_weighted` at `y := pointAt j x` (early coordinates zero by the
definition of `pointAt`; `‖Θ y‖ ≤ 1/4 ≤ 3/8`), so `‖1 + Θ‖ ≥ 3/4` and
`(‖y.1 2‖ / ‖1 + Θ‖)^d ≤ ((4/3) ‖y.1 2‖)^d`; `∏ ‖shifted‖^β ≤ Wsh^{|β|}`. Take
`Nb := matchDegree j hj α` (so `|β| ≤ Nb`, `(1 + d)^{|β|} ≤ (1 + d)^Nb`, `Wsh^{|β|} ≤ Wsh^Nb`)
and `Cb := ∑_β Cβ` over the finite matching set (`Finset.sum_le_sum`, `norm_sum_le`).
The presentations of charge `κ`, degree `d` and of `0, 0` have the same arguments, so their
`pointAt` and `shifted` agree (`rfl`). Source: `07-regular.tex:459–526`. -/
theorem stableExtract_weighted_bound (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {E : FlagChartExtension D} {A : PrimitiveFlagMap (.stable S C) D}
    (Y : StableChartData A E) (κ j : ℕ) (hl : (stableLeadNode A).val < j)
    (hσ : j ≤ stableInverseIndex A) (hj : j ≤ m) (α : Space j) {K₀ : ℝ}
    (hK₀ : ∀ w ∈ Y.ordinaryDomain, ‖Y.clock.value w‖ ≤ K₀) :
    ∃ (Cb : ℝ) (Nb : ℕ), 0 ≤ Cb ∧ ∀ (d : ℕ) (x : ComplexSpace (n + k)) (Wsh : ℝ), 1 ≤ Wsh →
      complexOrdinaryPart x ∈ Y.ordinaryDomain →
      stableBoundedPointAt Y (complexOrdinaryPart x) ∈
        stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
      ‖stableTheta Y ((stablePresentation X C word Y κ d).pointAt j x)‖ ≤ 1 / 4 →
      (∀ t, ‖(stablePresentation X C word Y 0 0).shifted j t x‖ ≤ Wsh) →
      ‖(stablePresentation X C word Y κ d).extract j hj α x‖ ≤
        Cb * Wsh ^ Nb * (1 + d : ℝ) ^ Nb *
          (exists_stableJetCoefficient_gevrey_wide X C word κ).choose ^ (d + 1) * (d.factorial : ℝ) *
            ((4 / 3) * ‖((stablePresentation X C word Y 0 0).pointAt j x).1 (2 : Fin (m + 3))‖) ^ d := by
  classical
  have hfin0 : {β | (stablePresentation X C word Y 0 0).Matches j hj α β}.Finite :=
    (stablePresentation X C word Y 0 0).matches_finite j hj α
  -- one Taylor constant per matching multi-index
  have key : ∀ β ∈ hfin0.toFinset, ∃ Cβ : ℝ, 0 ≤ Cβ ∧
      ∀ (d : ℕ) (y : (Fin (m + 3) → ℂ) × ComplexSpace n), y.2 ∈ Y.ordinaryDomain →
        stableBoundedPointAt Y y.2 ∈
          stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
        (∀ t, (stablePresentation X C word Y 0 0).Early j t → y.1 t = 0) →
        ‖stableTheta Y y‖ ≤ 3 / 8 →
        ‖smallTaylorCoeff (stableValue X C word Y κ d) y β‖ ≤
          Cβ * (1 + d : ℝ) ^ (∑ t, β t) *
            (exists_stableJetCoefficient_gevrey_wide X C word κ).choose ^ (d + 1) *
            (d.factorial : ℝ) * (‖y.1 (2 : Fin (m + 3))‖ / ‖1 + stableTheta Y y‖) ^ d := by
    intro β hβ
    have hM : (stablePresentation X C word Y 0 0).Matches j hj α β :=
      (Set.Finite.mem_toFinset hfin0).mp hβ
    have hsupp : ∀ t, β t ≠ 0 → (stablePresentation X C word Y 0 0).Early j t := by
      intro t ht
      by_contra hE
      exact ht (hM.1 t hE)
    obtain ⟨Cβ, hCβ0, hCβ⟩ :=
      stableValue_smallTaylorCoeff_bound_weighted X C word Y κ j hl hσ hK₀ β hsupp
    exact ⟨Cβ, hCβ0, hCβ⟩
  choose! Cf hCf0 hCf using key
  refine ⟨∑ β ∈ hfin0.toFinset, Cf β, hfin0.toFinset.sup (fun β => ∑ t, β t),
    Finset.sum_nonneg fun β hβ => hCf0 β hβ, ?_⟩
  have hdegAll : ∀ β ∈ hfin0.toFinset, ∑ t, β t ≤ hfin0.toFinset.sup (fun β => ∑ t, β t) :=
    fun β hβ => Finset.le_sup (f := fun β => ∑ t, β t) hβ
  generalize hfin0.toFinset.sup (fun β => ∑ t, β t) = Nb at hdegAll ⊢
  intro d x Wsh hWsh hx hbox hθ hsh
  have hGpos := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  generalize (exists_stableJetCoefficient_gevrey_wide X C word κ).choose = G at hGpos hCf ⊢
  have hpt : (stablePresentation X C word Y 0 0).pointAt j x =
      (stablePresentation X C word Y κ d).pointAt j x := rfl
  rw [hpt, FlagPresentation.extract_eq_sum (stablePresentation X C word Y κ d) j hj α hfin0 x]
  generalize hy : ((stablePresentation X C word Y κ d).pointAt j x :
      (Fin (m + 3) → ℂ) × ComplexSpace n) = y at hθ ⊢
  have hyear : ∀ t, (stablePresentation X C word Y 0 0).Early j t → y.1 t = 0 := by
    intro t ht
    have ht' : (stablePresentation X C word Y κ d).Early j t := ht
    rw [← hy]
    unfold FlagPresentation.pointAt
    simp [ht']
  have hy2 : y.2 ∈ Y.ordinaryDomain := by
    rw [← hy]
    exact hx
  have hbox' : stableBoundedPointAt Y y.2 ∈
      stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) := by
    rw [← hy]
    exact hbox
  have hθ' : ‖stableTheta Y y‖ ≤ 3 / 8 := by linarith
  have hb : 3 / 4 ≤ ‖1 + stableTheta Y y‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-stableTheta Y y)
    rw [norm_neg, sub_neg_eq_add, norm_one] at htri
    linarith
  have hratio : ‖y.1 (2 : Fin (m + 3))‖ / ‖1 + stableTheta Y y‖ ≤ 4 / 3 * ‖y.1 (2 : Fin (m + 3))‖ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (y.1 (2 : Fin (m + 3))), mul_le_mul_of_nonneg_left hb
      (by positivity : (0 : ℝ) ≤ 4 / 3 * ‖y.1 (2 : Fin (m + 3))‖)]
  have hrpow : (‖y.1 (2 : Fin (m + 3))‖ / ‖1 + stableTheta Y y‖) ^ d ≤
      (4 / 3 * ‖y.1 (2 : Fin (m + 3))‖) ^ d :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (norm_nonneg _)) hratio d
  have hd1 : (1 : ℝ) ≤ 1 + d := le_add_of_nonneg_right (Nat.cast_nonneg d)
  have hterm : ∀ β ∈ hfin0.toFinset,
      ‖smallTaylorCoeff (stablePresentation X C word Y κ d).value y β *
          ∏ t, (stablePresentation X C word Y κ d).shifted j t x ^ β t‖ ≤
        Cf β * (1 + d : ℝ) ^ Nb * G ^ (d + 1) * (d.factorial : ℝ) *
          (4 / 3 * ‖y.1 (2 : Fin (m + 3))‖) ^ d * Wsh ^ Nb := by
    intro β hβ
    have hprod : ‖∏ t, (stablePresentation X C word Y κ d).shifted j t x ^ β t‖ ≤
        Wsh ^ (∑ t, β t) := by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      simp only [norm_pow]
      exact Finset.prod_le_prod₀ (fun t _ => by positivity)
        (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hsh t) _)
    have hbound := hCf β hβ d y hy2 hbox' hyear hθ'
    rw [norm_mul]
    refine le_trans (mul_le_mul hbound hprod (norm_nonneg _) ((norm_nonneg _).trans hbound)) ?_
    exact weightedExtract_term_monotone (hCf0 β hβ) (pow_nonneg hGpos.le _) (Nat.cast_nonneg _)
      (pow_nonneg (by positivity) _) (pow_le_pow_right₀ hd1 (hdegAll β hβ))
      (pow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _) hrpow
      (pow_nonneg (by linarith) _) (pow_le_pow_right₀ hWsh (hdegAll β hβ))
  calc ‖∑ β ∈ hfin0.toFinset, smallTaylorCoeff (stablePresentation X C word Y κ d).value y β *
          ∏ t, (stablePresentation X C word Y κ d).shifted j t x ^ β t‖
      ≤ ∑ β ∈ hfin0.toFinset, ‖smallTaylorCoeff (stablePresentation X C word Y κ d).value y β *
          ∏ t, (stablePresentation X C word Y κ d).shifted j t x ^ β t‖ := norm_sum_le _ _
    _ ≤ ∑ β ∈ hfin0.toFinset, Cf β * (1 + d : ℝ) ^ Nb * G ^ (d + 1) * (d.factorial : ℝ) *
          (4 / 3 * ‖y.1 (2 : Fin (m + 3))‖) ^ d * Wsh ^ Nb := Finset.sum_le_sum hterm
    _ = (∑ β ∈ hfin0.toFinset, Cf β) * ((1 + d : ℝ) ^ Nb * G ^ (d + 1) * (d.factorial : ℝ) *
          (4 / 3 * ‖y.1 (2 : Fin (m + 3))‖) ^ d * Wsh ^ Nb) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun β _ => by ring
    _ = (∑ β ∈ hfin0.toFinset, Cf β) * Wsh ^ Nb * (1 + d : ℝ) ^ Nb * G ^ (d + 1) *
          (d.factorial : ℝ) * (4 / 3 * ‖y.1 (2 : Fin (m + 3))‖) ^ d := by ring

end Hilbert16.OneRateLayers

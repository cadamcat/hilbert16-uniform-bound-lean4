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
import Hilbert16.OneRateLayers.Pending.ShiftBound
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableJetGevreyWide
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedTaylorBound
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Gevrey bounds for extracted stable prefixes -/

noncomputable section

namespace Hilbert16.OneRateLayers.StableWeightedDefect

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

/-- The extracted coefficients have a common Gevrey majorant when the inverse-clock
argument and the retained real scales are bounded. -/
theorem extraction_bound (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.stable S C) D} (Y : StableChartData A E)
    (j : Fin m) (α : Space j.val) (hl : (stableLeadNode A).val < j.val)
    (hσ : j.val ≤ stableInverseIndex A) (K₀ K₁ : ℝ)
    (hK₀ : ∀ w ∈ Y.ordinaryDomain, ‖Y.clock.value w‖ ≤ K₀)
    (hK₁ : ∀ w ∈ Y.ordinaryDomain, ∀ t, ‖stableFactor Y t w‖ ≤ K₁) :
    ∃ (Nn : ℕ) (Ct0 c : ℝ), 0 ≤ Ct0 ∧ 0 ≤ c ∧
      ∀ (s Λ : ℝ), 0 ≤ s → 0 < Λ → ∀ x : ComplexSpace (n + k),
        complexOrdinaryPart x ∈ Y.ordinaryDomain →
        stableBoundedPointAt Y (complexOrdinaryPart x) ∈
          stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
        ‖stableTheta Y ((stablePresentation X C word Y 0 0).pointAt j.val x)‖ ≤ 3 / 8 →
        (∀ l : Fin m, j.val ≤ l.val → |(flagScales E x l).re| ≤ s) →
        ‖((stablePresentation X C word Y 0 0).pointAt j.val x).1 (2 : Fin (m + 3))‖ /
          ‖1 + stableTheta Y ((stablePresentation X C word Y 0 0).pointAt j.val x)‖ ≤ 2 / Λ →
        ∀ d : ℕ,
          ‖(stablePresentation X C word Y (stableCharge A α) d).extract j.val j.isLt.le α x‖ ≤
            (Ct0 * Real.exp (c * (s + 1))) *
              ((1 + (d : ℝ)) ^ Nn *
                (exists_stableJetCoefficient_gevrey_wide X C word (stableCharge A α)).choose ^ (d + 1) *
                (d.factorial : ℝ) * (2 / Λ) ^ d) := by
  classical
  let κ := stableCharge A α
  let Gg := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose
  have hGg : 0 < Gg := (exists_stableJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  have hj : j.val ≤ m := j.isLt.le
  have hfin := (stablePresentation X C word Y 0 0).matches_finite j.val hj α
  have hβearly : ∀ β ∈ hfin.toFinset, ∀ t, β t ≠ 0 →
      (stablePresentation X C word Y 0 0).Early j.val t :=
    fun β hβ t ht => by
      by_contra h
      exact ht ((hfin.mem_toFinset.mp hβ).1 t h)
  have hW4 : ∀ β : Fin (m + 3) → ℕ, ∃ Cb : ℝ, 0 ≤ Cb ∧ (β ∈ hfin.toFinset →
      ∀ (d : ℕ) (y : (Fin (m + 3) → ℂ) × ComplexSpace n), y.2 ∈ Y.ordinaryDomain →
        stableBoundedPointAt Y y.2 ∈
          stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
        (∀ t, (stablePresentation X C word Y 0 0).Early j.val t → y.1 t = 0) →
        ‖stableTheta Y y‖ ≤ 3 / 8 →
        ‖smallTaylorCoeff (stableValue X C word Y κ d) y β‖ ≤
          Cb * (1 + d : ℝ) ^ (∑ t, β t) * Gg ^ (d + 1) * (d.factorial : ℝ) *
            (‖y.1 2‖ / ‖1 + stableTheta Y y‖) ^ d) := by
    intro β
    by_cases hβ : β ∈ hfin.toFinset
    · obtain ⟨Cb, h0, h⟩ := stableValue_smallTaylorCoeff_bound_weighted X C word Y κ j.val hl hσ hK₀ β
        (hβearly β hβ)
      exact ⟨Cb, h0, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hβ⟩
  choose Cβ hCβ0 hCβ using hW4
  -- exponents and constants
  set nν : Fin (m + 3) → ℝ := fun t => ∑ l, |stableExponent A t l| with hnν
  have hnν0 : ∀ t, 0 ≤ nν t := fun t => Finset.sum_nonneg fun l _ => abs_nonneg _
  set cβ : (Fin (m + 3) → ℕ) → ℝ := fun β => ∑ t, (β t : ℝ) * nν t with hcβ
  have hcβ0 : ∀ β, 0 ≤ cβ β := fun β => Finset.sum_nonneg fun t _ =>
    mul_nonneg (by positivity) (hnν0 t)
  set c := ∑ β ∈ hfin.toFinset, cβ β with hcdef
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun β _ => hcβ0 β
  have hcβc : ∀ β ∈ hfin.toFinset, cβ β ≤ c := fun β hβ =>
    Finset.single_le_sum (f := fun β => cβ β) (fun β _ => hcβ0 β) hβ
  set Nn := ∑ β ∈ hfin.toFinset, ∑ t, β t with hNndef
  have hNβ : ∀ β ∈ hfin.toFinset, ∑ t, β t ≤ Nn := fun β hβ =>
    Finset.single_le_sum (f := fun β : Fin (m + 3) → ℕ => ∑ t, β t)
      (fun _ _ => Nat.zero_le _) hβ
  set K₁' := max 1 K₁ with hK₁'def
  have hK₁'1 : 1 ≤ K₁' := le_max_left _ _
  have hK₁'0 : 0 < K₁' := lt_of_lt_of_le zero_lt_one hK₁'1
  set Ct0 := ∑ β ∈ hfin.toFinset, Cβ β * K₁' ^ (∑ t, β t) with hCt0def
  have hCt00 : 0 ≤ Ct0 := Finset.sum_nonneg fun β _ =>
    mul_nonneg (hCβ0 β) (by positivity)
  refine ⟨Nn, Ct0, c, hCt00, hc0, ?_⟩
  intro s Λ hs hΛpos x hxY hbox hθ38 hre hρb d
  let T : ℕ → ℝ := fun d => (1 + (d : ℝ)) ^ Nn * Gg ^ (d + 1) *
    (d.factorial : ℝ) * (2 / Λ) ^ d
  have hT0 : ∀ d, 0 ≤ T d := fun d => by dsimp [T]; positivity
  let Ct : ℝ := ∑ β ∈ hfin.toFinset,
    Cβ β * Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t)
  have hCt_le : Ct ≤ Ct0 * Real.exp (c * (s + 1)) := by
    rw [hCt0def, Finset.sum_mul]
    refine Finset.sum_le_sum fun β hβ => ?_
    have hexp : Real.exp (cβ β * (s + 1)) ≤ Real.exp (c * (s + 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hcβc β hβ) (by linarith))
    have h0 : 0 ≤ Cβ β * K₁' ^ (∑ t, β t) := mul_nonneg (hCβ0 β) (by positivity)
    calc Cβ β * Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t)
        = (Cβ β * K₁' ^ (∑ t, β t)) * Real.exp (cβ β * (s + 1)) := by ring
      _ ≤ (Cβ β * K₁' ^ (∑ t, β t)) * Real.exp (c * (s + 1)) :=
        mul_le_mul_of_nonneg_left hexp h0
  have hext : ‖(stablePresentation X C word Y κ d).extract j.val hj α x‖ ≤ Ct * T d := by
    rw [(stablePresentation X C word Y κ d).extract_eq_sum j.val hj α hfin x]
    dsimp only [Ct]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ => ?_)
    have hearly : ∀ t, (stablePresentation X C word Y 0 0).Early j.val t →
        ((stablePresentation X C word Y 0 0).pointAt j.val x).1 t = 0 := fun t ht => by
      simp only [FlagPresentation.pointAt]
      exact if_pos ht
    have hcoef := hCβ β hβ d ((stablePresentation X C word Y 0 0).pointAt j.val x) hxY hbox
      hearly hθ38
    have hpt : (stablePresentation X C word Y κ d).pointAt j.val x =
        (stablePresentation X C word Y 0 0).pointAt j.val x := rfl
    have hsh : ∀ t, ‖(stablePresentation X C word Y κ d).shifted j.val t x‖ ≤
        Real.exp (nν t * (s + 1)) * K₁' := by
      intro t
      simp only [FlagPresentation.shifted, norm_mul]
      exact mul_le_mul (norm_flagShiftFrom_le
        E j.val (stableExponent A t) x
        (by linarith) (fun l hl => (hre l hl).trans (by linarith)))
        ((hK₁ _ hxY t).trans (le_max_right _ _)) (norm_nonneg _) (Real.exp_pos _).le
    have hprod : ‖∏ t, (stablePresentation X C word Y κ d).shifted j.val t x ^ β t‖ ≤
        Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
      rw [norm_prod]
      have hprodEq : ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t =
          Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
        rw [Finset.prod_congr rfl (fun t _ => mul_pow (Real.exp (nν t * (s + 1))) K₁' (β t)),
          Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_congr rfl (fun t _ => (Real.exp_nat_mul (nν t * (s + 1)) (β t)).symm),
            ← Real.exp_sum]
          congr 1
          show ∑ t, (β t : ℝ) * (nν t * (s + 1)) = (∑ t, (β t : ℝ) * nν t) * (s + 1)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
        · exact Finset.prod_pow_eq_pow_sum _ _ _
      calc ∏ t, ‖(stablePresentation X C word Y κ d).shifted j.val t x ^ β t‖
          ≤ ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t := by
            refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) (fun t _ => ?_)
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hsh t) _
        _ = Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := hprodEq
    have hpowN : (1 + d : ℝ) ^ (∑ t, β t) ≤ (1 + d : ℝ) ^ Nn :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (hNβ β hβ)
    have hρd : (‖((stablePresentation X C word Y 0 0).pointAt j.val x).1 (2 : Fin (m + 3))‖ /
        ‖1 + stableTheta Y ((stablePresentation X C word Y 0 0).pointAt j.val x)‖) ^ d ≤
          (2 / Λ) ^ d := pow_le_pow_left₀ (by positivity) hρb d
    have hcoefN : ‖smallTaylorCoeff (stablePresentation X C word Y κ d).value
        ((stablePresentation X C word Y 0 0).pointAt j.val x) β‖ ≤
        Cβ β * (1 + d : ℝ) ^ Nn * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d := by
      refine hcoef.trans ?_
      have hC := hCβ0 β
      have hG : (0 : ℝ) ≤ Gg ^ (d + 1) := pow_nonneg hGg.le _
      have hF : (0 : ℝ) ≤ (d.factorial : ℝ) := by positivity
      have hQ : (0 : ℝ) ≤ (1 + d : ℝ) ^ Nn := by positivity
      have hR : (0 : ℝ) ≤ (‖((stablePresentation X C word Y 0 0).pointAt j.val x).1 (2 : Fin (m + 3))‖ /
          ‖1 + stableTheta Y ((stablePresentation X C word Y 0 0).pointAt j.val x)‖) ^ d :=
        pow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) d
      have hS : (0 : ℝ) ≤ (2 / Λ) ^ d := pow_nonneg (div_nonneg (by norm_num) hΛpos.le) d
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpowN hC) hG) hF) hρd hR
        (mul_nonneg (mul_nonneg (mul_nonneg hC hQ) hG) hF)
    rw [norm_mul, hpt]
    calc ‖smallTaylorCoeff (stablePresentation X C word Y κ d).value
          ((stablePresentation X C word Y 0 0).pointAt j.val x) β‖ *
          ‖∏ t, (stablePresentation X C word Y κ d).shifted j.val t x ^ β t‖
        ≤ (Cβ β * (1 + d : ℝ) ^ Nn * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d) *
            (Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t)) :=
          mul_le_mul hcoefN hprod (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCβ0 β) (by positivity))
              (pow_nonneg hGg.le _)) (by positivity))
              (pow_nonneg (div_nonneg (by norm_num) hΛpos.le) d))
      _ = Cβ β * Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) * T d := by
          dsimp [T]; ring
  exact hext.trans (mul_le_mul_of_nonneg_right hCt_le (hT0 d))

end Hilbert16.OneRateLayers.StableWeightedDefect

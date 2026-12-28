import Hilbert16.AdditiveA.InfiniteConstruction
import Hilbert16.AdditiveA.Pending.InfiniteCrudeBound
import Hilbert16.AdditivePrimitives.RadialCompact
import Hilbert16.AdditivePrimitives.RadialComparison
import Hilbert16.AdditivePrimitives.RadialInner
import Hilbert16.AdditivePrimitives.RadialPackage
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.NormalizedRadialPrimitives
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.PrimitiveModels
/-! # Normalization factors and the bounded range of outer anchors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
  Hilbert16.AdditivePrimitives
open scoped Topology BigOperators

variable {S : SlowProfileList} {p length D : ℕ} {A : AdditiveSlowSeries S p length}
  {B : FormalSlowPrimitives A} {C : RadialSlowCoefficients A B D}

/- Proof sketch. (1) `norm_inv`, `norm_radialPower` (`RadialSlow.lean:579`):
`‖(radialPower d q)⁻¹‖ = q^(-d) ≤ R^|d| ≤ R^nB` with `nB = ⌈∑ e, |A.degree e|⌉₊`
(`slowWordDegree_le` and its negative, `RadialComparison.lean:32`, `neg_slowWordDegree_le`,
`RadialPackage.lean:21`), using `1 ≤ q ≤ R` (`Real.rpow_le_rpow_of_exponent_le`,
`Real.rpow_le_rpow`). (2) Triangle inequality. The first part: pull the constant into the jet
(`complexProfileJet_const_mul` on `C.box R`, `Y.analytic`) and apply `Y.inner_bound` at
`zeroPositiveArguments S z ∈ C.box R` (`zeroPos_mem_box`); `q^weight ≤ R₀^(D·∑|weights|)`. The second:
part (1) with `R ≤ R₀` and `infinite_crude_bound` at `w = q ≤ R₀`. -/
/-- Normalization factors grow polynomially in the outer anchor, and on a
bounded range of outer anchors the normalized finite and infinite inner jets
are uniformly bounded. Source: `06-additive.tex:995–1002`. -/
theorem infinite_bounded_range (T : InfiniteRadialCoefficientJets C) :
    (∃ nB : ℕ, ∀ i k : ℕ, ∀ q R : ℝ, 1 ≤ q → q ≤ R →
      ‖(radialPower (slowWordDegree A.degree i k) q)⁻¹‖ ≤ R ^ nB) ∧
    ∀ (Y : NormalizedRadialPrimitives C) (R₀ : ℝ), ∃ K : ℝ, 0 ≤ K ∧
      ∀ i k word q R z, i ≤ k → k ≤ length → word.length ≤ D →
      C.threshold < q → 4 * q < R → R ≤ R₀ → z ∈ C.zeroProfileBox →
      ‖(radialPower (slowWordDegree A.degree i k) q)⁻¹ *
        (complexProfileJet word (Y.value i k q R q) (zeroPositiveArguments S z) -
          infiniteValue T i k word q q z)‖ ≤ K := by
  have h1 : ∃ nB : ℕ, ∀ i k : ℕ, ∀ q R : ℝ, 1 ≤ q → q ≤ R →
      ‖(radialPower (slowWordDegree A.degree i k) q)⁻¹‖ ≤ R ^ nB := by
    refine ⟨⌈betaBar (A := A) (D := D)⌉₊, fun i k q R hq hqR => ?_⟩
    have hq0 : 0 < q := by linarith
    rw [norm_radialPower_inv _ hq0]
    have hdeg : -(slowWordDegree A.degree i k : ℝ) ≤ (⌈betaBar (A := A) (D := D)⌉₊ : ℝ) :=
      (neg_slowWordDegree_le i k).trans (Nat.le_ceil _)
    have hpow := rpow_le_of_bounded hq hqR hdeg (Nat.cast_nonneg _)
    rwa [Real.rpow_natCast] at hpow
  refine ⟨h1, fun Y R₀ => ?_⟩
  obtain ⟨K_inf, P_inf, hK_inf, h_inf⟩ := infinite_crude_bound (A := A) (B := B) (C := C) T
  set nB := h1.choose
  set nP := ⌈P_inf⌉₊
  set W := (D : ℝ) * ∑ a : Fin (S.count + 1), |(additiveSlowWeight S a : ℝ)|
  set nW := ⌈W⌉₊
  set M := max 1 R₀
  have h1M : 1 ≤ M := le_max_left 1 R₀
  have hM0 : 0 ≤ M := by linarith [h1M]
  have hYconst : 0 ≤ Y.constant := Y.constant_positive.le
  set K := Y.constant * M ^ nW + M ^ nB * (K_inf * M ^ nP)
  have hK0 : 0 ≤ K := by
    refine add_nonneg (mul_nonneg hYconst (pow_nonneg hM0 _)) ?_
    exact mul_nonneg (pow_nonneg hM0 _) (mul_nonneg hK_inf (pow_nonneg hM0 _))
  refine ⟨K, hK0, fun i k word q R z hik hk hword hq hR hR0 hz => ?_⟩
  have h1q : 1 ≤ q := by linarith [C.threshold_large]
  have hq0 : 0 < q := by linarith [C.threshold_large]
  have hqR : q ≤ R := by linarith [C.threshold_large]
  have hqM : q ≤ M := by
    have hqR0 : q ≤ R₀ := by linarith [C.threshold_large]
    exact hqR0.trans (le_max_right 1 R₀)
  set c := (radialPower (slowWordDegree A.degree i k) q)⁻¹
  set A_jet := complexProfileJet word (Y.value i k q R q) (zeroPositiveArguments S z)
  set B_jet := infiniteValue T i k word q q z
  rw [mul_sub]
  refine (norm_sub_le (c * A_jet) (c * B_jet)).trans ?_
  have hU := isOpen_coefBox C R
  have hY_an := Y.analytic i k q R q hik hk hq hR ⟨le_rfl, hqR⟩
  have hz_box := zeroPos_mem_box C hz R
  have hc_comm := complexProfileJet_const_mul hU hY_an c word (zeroPositiveArguments S z) hz_box
  have h_A_jet : ‖c * A_jet‖ ≤ Y.constant * M ^ nW := by
    rw [← hc_comm]
    have h_inner := Y.inner_bound i k q R word (zeroPositiveArguments S z) hik hk hq hR hword hz_box
    refine h_inner.trans ?_
    have h_card := radialJetWeight_le_card (S := S) (p := p) word
    have h_sum_nonneg : 0 ≤ ∑ a : Fin (S.count + 1), |(additiveSlowWeight S a : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h_W_le : (radialJetWeight S word : ℝ) ≤ W :=
      h_card.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hword) h_sum_nonneg)
    have h_exp : (radialJetWeight S word : ℝ) ≤ (nW : ℝ) := h_W_le.trans (Nat.le_ceil _)
    have h_pow := rpow_le_of_bounded h1q hqM h_exp (Nat.cast_nonneg _)
    rw [Real.rpow_natCast] at h_pow
    exact mul_le_mul_of_nonneg_left h_pow hYconst
  have h_B_jet : ‖c * B_jet‖ ≤ M ^ nB * (K_inf * M ^ nP) := by
    rw [norm_mul]
    have hc_le : ‖c‖ ≤ M ^ nB := h1.choose_spec i k q M h1q hqM
    have h_inf_le := h_inf i k word q q z hik hk hword hq le_rfl hz
    have hP_le := rpow_le_of_bounded h1q hqM (Nat.le_ceil P_inf) (Nat.cast_nonneg _)
    rw [Real.rpow_natCast] at hP_le
    have hB_le : ‖B_jet‖ ≤ K_inf * M ^ nP :=
      h_inf_le.trans (mul_le_mul_of_nonneg_left hP_le hK_inf)
    exact mul_le_mul hc_le hB_le (norm_nonneg _) (pow_nonneg hM0 _)
  exact add_le_add h_A_jet h_B_jet

end Hilbert16.AdditiveA

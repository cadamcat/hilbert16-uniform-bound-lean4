import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanAdd
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.AtomSpanMul
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Atoms
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.BoxMono
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.Terms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Basic closure, radius, room and prefactor lemmas for dummy-charge atoms

Public positivity of `dummyRadius`, monotonicity and openness of the bounded rooms, analyticity
of `additiveBComplexBounded` and `fastMonomial`, common-denominator rational exponent conversion
to `chargePower` / `chargePrefactor`, automatic `infinite_mem` from `inner_mem`, and finite sum /
product / exponential-congruence closure for `IsAtomic`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom additiveAChargeRadius InnerValid SlowChargeInner
  SlowChargeInnerLink SlowChargeOuter SlowChargeOuterLink chargeArguments chargePower
  chargePrefactor)
open scoped BigOperators

/-! ### 1. Positivity of `dummyRadius` -/

private def mixedMajorantConstPub {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  T.stateRadius +
    (∑ m ∈ dummyLeftIndices S K,
      (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i)) +
    (∑ n ∈ dummyRightIndices S K,
      (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i)) +
    (∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i))

private def dummyPowerBoundPub (S : AdditiveBSpec) : ℕ :=
  Nat.ceil (passageMargin (additiveBRoomData S))

private def dummyRadiusExpPub (S : AdditiveBSpec) (K : ℕ) : ℕ :=
  dummyPowerBoundPub S * (K + 1) + 1

private def driftMajorantConstPub {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  1 + ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
    T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i)

private def dummyRadiusConstPub {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  min (1 / 8)
    (min (T.stateRadius / (128 * mixedMajorantConstPub T K))
      (T.stateRadius / (576 * driftMajorantConstPub T K))) /
    (2 : ℝ) ^ (dummyRadiusExpPub S K)

private lemma dummyRadius_eq_pub {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) :
    dummyRadius T K Q = dummyRadiusConstPub T K / (1 + ‖Q‖) ^ (dummyRadiusExpPub S K) :=
  rfl

/-- The dummy-charge disk radius `dummyRadius T K Q` is strictly positive. -/
theorem dummyRadius_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) :
    0 < dummyRadius T K Q := by
  rw [dummyRadius_eq_pub]
  have hm : 0 < mixedMajorantConstPub T K := by
    unfold mixedMajorantConstPub
    have h1 : 0 ≤ ∑ m ∈ dummyLeftIndices S K,
        (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i) :=
      Finset.sum_nonneg fun m _ => mul_nonneg
        (tsum_nonneg fun n => mul_nonneg (pow_nonneg T.fastRadius_positive.le _)
          (T.majorant_nonnegative m n))
        (pow_nonneg T.fastRadius_positive.le _)
    have h2 : 0 ≤ ∑ n ∈ dummyRightIndices S K,
        (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i) :=
      Finset.sum_nonneg fun n _ => mul_nonneg
        (tsum_nonneg fun m => mul_nonneg (pow_nonneg T.fastRadius_positive.le _)
          (T.majorant_nonnegative m n))
        (pow_nonneg T.fastRadius_positive.le _)
    have h3 : 0 ≤ ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
        T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) :=
      Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
        mul_nonneg (mul_nonneg (T.majorant_nonnegative m n)
          (pow_nonneg T.fastRadius_positive.le _))
          (pow_nonneg T.fastRadius_positive.le _)
    linarith [T.stateRadius_positive]
  have hd : 0 < driftMajorantConstPub T K := by
    unfold driftMajorantConstPub
    have h : 0 ≤ ∑ m ∈ dummyLeftIndices S K, ∑ n ∈ dummyRightIndices S K,
        T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) :=
      Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
        mul_nonneg (mul_nonneg (T.majorant_nonnegative m n)
          (pow_nonneg T.fastRadius_positive.le _))
          (pow_nonneg T.fastRadius_positive.le _)
    linarith
  have hs := T.stateRadius_positive
  have hc : 0 < dummyRadiusConstPub T K := by
    unfold dummyRadiusConstPub
    refine div_pos (lt_min (by norm_num) (lt_min (div_pos hs (by positivity))
      (div_pos hs (by positivity)))) (pow_pos (by norm_num) _)
  exact div_pos hc (pow_pos (by linarith [norm_nonneg Q]) _)

/-! ### 2. Continuous linear map for `additiveBComplexBounded` and `fastMonomial` bounds -/

/-- Continuous `ℂ`-linear map realizing `additiveBComplexBounded C`. -/
def additiveBComplexBoundedCLM {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) :
    ComplexSpace a →L[ℂ] AdditiveBBoundedPoint S :=
  let B : ComplexSpace a →ₗ[ℂ] AdditiveBBoundedPoint S :=
    { toFun := additiveBComplexBounded C
      map_add' := additiveBComplexBounded_add C
      map_smul' := additiveBComplexBounded_smul C }
  ⟨B, B.continuous_of_finiteDimensional⟩

@[simp]
theorem additiveBComplexBoundedCLM_apply {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (w : ComplexSpace a) :
    additiveBComplexBoundedCLM C w = additiveBComplexBounded C w :=
  rfl

theorem additiveBComplexBounded_analyticOnNhd {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (s : Set (ComplexSpace a)) :
    AnalyticOnNhd ℂ (additiveBComplexBounded C) s :=
  (additiveBComplexBoundedCLM C).analyticOnNhd s

theorem fastMonomial_analyticOnNhd {k : ℕ} (m : Fin k → ℕ) (s : Set (ComplexSpace k)) :
    AnalyticOnNhd ℂ (fun E : ComplexSpace k => fastMonomial E m) s := by
  unfold fastMonomial
  have hprod : ∀ t : Finset (Fin k),
      AnalyticOnNhd ℂ (fun E : ComplexSpace k => ∏ i ∈ t, E i ^ m i) s := by
    intro t
    induction t using Finset.cons_induction with
    | empty =>
        simpa only [Finset.prod_empty] using analyticOnNhd_const
    | cons i t hi ih =>
        have hproj : AnalyticOnNhd ℂ (fun E : ComplexSpace k => E i) s :=
          (ContinuousLinearMap.proj (R := ℂ) i).analyticOnNhd s
        have hpow : AnalyticOnNhd ℂ (fun E : ComplexSpace k => E i ^ m i) s := hproj.pow (m i)
        simpa only [Finset.prod_cons] using hpow.mul ih
  exact hprod Finset.univ

theorem fastMonomial_norm_le {k : ℕ} {E : ComplexSpace k} {R : ℝ} (hR : 0 ≤ R)
    (hE : ‖E‖ ≤ R) (m : Fin k → ℕ) :
    ‖fastMonomial E m‖ ≤ R ^ (∑ i, m i) := by
  unfold fastMonomial
  rw [norm_prod]
  have hbound : ∀ s : Finset (Fin k), ∏ i ∈ s, ‖E i ^ m i‖ ≤ R ^ (∑ i ∈ s, m i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
        rw [Finset.prod_cons, Finset.sum_cons, pow_add, norm_pow]
        exact mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm E i).trans hE) (m i))
          ih (Finset.prod_nonneg fun j _ => norm_nonneg _) (pow_nonneg hR _)
  exact hbound Finset.univ

/-! ### 3. Common-denominator rational powers and `chargePrefactor` algebra -/

theorem additiveAChargeRadius_eq_additiveBChargeRadius (d : ℕ) :
    additiveAChargeRadius d = additiveBChargeRadius d :=
  rfl

theorem additiveBDenominator_dvd_slow (S : AdditiveBSpec) (j : Fin S.slow.count) :
    (S.slow.exponent j).den ∣ additiveBDenominator S := by
  unfold additiveBDenominator
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _) _

theorem additiveBDenominator_dvd_left (S : AdditiveBSpec) (j : Fin S.left.count) :
    (S.leftPower j).den ∣ additiveBDenominator S := by
  unfold additiveBDenominator
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _) _

theorem additiveBDenominator_dvd_right (S : AdditiveBSpec) (j : Fin S.right.count) :
    (S.rightPower j).den ∣ additiveBDenominator S := by
  unfold additiveBDenominator
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _

/-- Integer numerator of a rational `q` over a common denominator `d` divisible by `q.den`. -/
def ratDenomNum (q : ℚ) (d : ℕ) : ℤ :=
  q.num * ((d / q.den : ℕ) : ℤ)

theorem ratDenomNum_div_eq {q : ℚ} {d : ℕ} (hd : 0 < d) (hdvd : q.den ∣ d) :
    ((ratDenomNum q d : ℤ) : ℂ) / (d : ℂ) = ((q : ℚ) : ℂ) := by
  unfold ratDenomNum
  have hmul : q.den * (d / q.den) = d := Nat.mul_div_cancel' hdvd
  have hqden_ne : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd_eq : (d : ℂ) = (q.den : ℂ) * (((d / q.den : ℕ) : ℤ) : ℂ) := by
    rw [Int.cast_natCast]
    exact_mod_cast hmul.symm
  rw [Rat.cast_def, Int.cast_mul, div_eq_div_iff hd_ne hqden_ne, hd_eq]
  ring

theorem exp_rat_mul_log_eq_chargePower {q : ℚ} {d : ℕ} (hd : 0 < d) (hdvd : q.den ∣ d)
    {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (((q : ℚ) : ℂ) * Complex.log z) = chargePower d (ratDenomNum q d) z := by
  unfold chargePower
  rw [Complex.cpow_def_of_ne_zero hz, ratDenomNum_div_eq hd hdvd, mul_comm]

theorem chargePower_zero_exp (d : ℕ) (z : ℂ) :
    chargePower d 0 z = 1 := by
  unfold chargePower
  simp

theorem chargePower_add_exp (d : ℕ) (a b : ℤ) {z : ℂ} (hz : z ≠ 0) :
    chargePower d (a + b) z = chargePower d a z * chargePower d b z := by
  unfold chargePower
  rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hz,
    Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem chargePower_neg_exp (d : ℕ) (a : ℤ) {z : ℂ} (hz : z ≠ 0) :
    chargePower d (-a) z = (chargePower d a z)⁻¹ := by
  unfold chargePower
  rw [Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem chargePrefactor_zero_eq_one (d : ℕ) (q Q : ℂ) :
    chargePrefactor d (0, 0, 0, 0) q Q = 1 := by
  unfold chargePrefactor chargePower
  simp

theorem chargePrefactor_mul (d : ℕ) (π₁ π₂ : ℤ × ℤ × ℕ × ℕ) {q Q : ℂ}
    (hq : q ≠ 0) (hQ : Q ≠ 0) :
    chargePrefactor d π₁ q Q * chargePrefactor d π₂ q Q =
      chargePrefactor d (π₁.1 + π₂.1, π₁.2.1 + π₂.2.1, π₁.2.2.1 + π₂.2.2.1, π₁.2.2.2 + π₂.2.2.2)
        q Q := by
  unfold chargePrefactor
  rw [chargePower_add_exp d π₁.1 π₂.1 hq, chargePower_add_exp d π₁.2.1 π₂.2.1 hQ,
    pow_add, pow_add]
  ring

theorem additiveInnerRoom_ne_zero_pub {θ₀ α₀ : ℝ} {upper : Bool} {q : ℂ}
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) : q ≠ 0 := by
  intro hq0
  dsimp [additiveInnerRoom] at hq
  rw [hq0] at hq
  rcases upper with rfl | rfl <;>
    · simp only [Complex.zero_re, Complex.zero_im, mul_zero, neg_zero] at hq
      exact lt_irrefl 0 hq.2

theorem wideClockRoom_clocks_ne_zero {θ₀ s₀ α₀ : ℝ} (hθ₀ : 1 ≤ θ₀) {upper : Bool} {q Q : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper) :
    q ≠ 0 ∧ Q ≠ 0 ∧ q ∈ additiveInnerRoom θ₀ α₀ upper := by
  have hqre : 1 < q.re := lt_of_le_of_lt hθ₀ hqQ.1
  have hqn : 1 < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hQn : 3 < ‖Q‖ := by linarith [hqQ.2.1]
  exact ⟨norm_pos_iff.mp (by linarith), norm_pos_iff.mp (by linarith), ⟨hqQ.1, hqQ.2.2.2.1⟩⟩

/-! ### 4. Automatic `infinite_mem` from `inner_mem` -/

/-- If `I.inner R q z w` lies in the closed ball `closedBall c ρ` on the valid inner domain,
then `I.innerInfinite 0 q w` also lies in `closedBall c ρ` (taking `z = 0` and `R → +∞` in
`I.inner_infinite 1`). -/
theorem innerInfinite_zero_mem_of_inner_mem {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ α₀ : ℝ}
    (hr : 0 < r) {room : Set (ComplexSpace a)} {upper : Bool}
    (I : SlowChargeInner d r θ₀ α₀ room upper) (c : ℂ) (ρ : ℝ)
    (hmem : ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R < 128 * ‖q‖ → ‖I.inner R q z w - c‖ ≤ ρ)
    (q : ℂ) (w : ComplexSpace a) (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hw : w ∈ room) :
    ‖I.innerInfinite 0 q w - c‖ ≤ ρ := by
  obtain ⟨C, hC_pos, hinf⟩ := I.inner_infinite 1
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr (additiveInnerRoom_ne_zero_pub hq)
  by_contra hlt
  rw [not_le] at hlt
  set ε : ℝ := (‖I.innerInfinite 0 q w - c‖ - ρ) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  set R : ℝ := max ‖q‖ (C / ε + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le hq_pos (le_max_left _ _)
  have hqR : ‖q‖ < 2 * R := by
    have hle : ‖q‖ ≤ R := le_max_left _ _
    linarith
  have hz_r : ‖(0 : ℂ)‖ < r := by simpa only [norm_zero] using hr
  have hz_2r : ‖(0 : ℂ)‖ < 2 * r := by simpa only [norm_zero] using (by linarith : 0 < 2 * r)
  have hz_cap : ‖(0 : ℂ)‖ ^ d * R < 128 * ‖q‖ := by
    rw [norm_zero, zero_pow hd.ne', zero_mul]
    positivity
  have h1 := hmem R q 0 w hq hqR hz_2r hw hz_cap
  have h2 := hinf R q 0 w hq hqR hz_r hw hz_cap
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, norm_zero, pow_one,
    zero_add] at h2
  have hCR : C * R⁻¹ < ε := by
    have hR_gt : C / ε < R := by
      have : C / ε + 1 ≤ R := le_max_right _ _
      linarith
    have hmul : C < R * ε := (div_lt_iff₀ hε).mp hR_gt
    calc C * R⁻¹ = C / R := div_eq_mul_inv C R
      _ < ε := (div_lt_iff₀ hR_pos).mpr (by linarith)
  have htri : ‖I.innerInfinite 0 q w - c‖ ≤
      ‖I.inner R q 0 w - c‖ + ‖I.inner R q 0 w - I.innerInfinite 0 q w‖ := by
    calc ‖I.innerInfinite 0 q w - c‖
        = ‖(I.inner R q 0 w - c) - (I.inner R q 0 w - I.innerInfinite 0 q w)‖ := by ring_nf
      _ ≤ ‖I.inner R q 0 w - c‖ + ‖I.inner R q 0 w - I.innerInfinite 0 q w‖ := norm_sub_le _ _
  linarith [hε_def]

/-! ### 5. Algebraic closure of `IsAtomic` -/

/-- The zero function is atomic. -/
theorem isAtomic_zero {a : ℕ} (d : ℕ) (r θ₀ s₀ α₀ : ℝ) (room : Set (ComplexSpace a))
    (upper : Bool) :
    IsAtomic d r θ₀ s₀ α₀ room upper (fun _ _ _ _ => 0) := by
  refine ⟨0, Fin.elim0, 0, 1, 1, one_pos, one_pos, ?_⟩
  intro q Q _ _ w _ R _ _ _
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_self, norm_zero]
  positivity

/-- If `g` is atomic and `f` agrees with `g` up to `C' * exp(-c' * ‖Q‖)` on the wide clock room,
then `f` is atomic. -/
theorem isAtomic_congr_exp {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} {f g : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (hg : IsAtomic d r θ₀ s₀ α₀ room upper g)
    (herr : ∃ T' decay' constant' : ℝ, 0 < decay' ∧ 0 < constant' ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T' < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
          ‖f R q Q w - g R q Q w‖ ≤ constant' * Real.exp (-(decay' * ‖Q‖))) :
    IsAtomic d r θ₀ s₀ α₀ room upper f := by
  obtain ⟨count, At, T₁, dec₁, C₁, hdec₁, hC₁, hg_bd⟩ := hg
  obtain ⟨T₂, dec₂, C₂, hdec₂, hC₂, herr_bd⟩ := herr
  refine ⟨count, At, max 0 (max T₁ T₂), min dec₁ dec₂, C₁ + C₂,
    lt_min hdec₁ hdec₂, add_pos hC₁ hC₂, ?_⟩
  intro q Q hqQ hT w hw R hQR hRQ hqR
  have hQ_pos : 0 < ‖Q‖ := lt_of_le_of_lt (le_max_left 0 _) hT
  have hT12 : max T₁ T₂ < ‖Q‖ := lt_of_le_of_lt (le_max_right 0 _) hT
  have hT₁ : T₁ < ‖Q‖ := lt_of_le_of_lt (le_max_left T₁ T₂) hT12
  have hT₂ : T₂ < ‖Q‖ := lt_of_le_of_lt (le_max_right T₁ T₂) hT12
  have hb₁ := hg_bd q Q hqQ hT₁ w hw R hQR hRQ hqR
  have hb₂ := herr_bd q Q hqQ hT₂ w hw R hQR hRQ hqR
  have hexp₁ : Real.exp (-(dec₁ * ‖Q‖)) ≤ Real.exp (-(min dec₁ dec₂ * ‖Q‖)) := by
    apply Real.exp_le_exp.mpr
    have : min dec₁ dec₂ * ‖Q‖ ≤ dec₁ * ‖Q‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hQ_pos.le
    linarith
  have hexp₂ : Real.exp (-(dec₂ * ‖Q‖)) ≤ Real.exp (-(min dec₁ dec₂ * ‖Q‖)) := by
    apply Real.exp_le_exp.mpr
    have : min dec₁ dec₂ * ‖Q‖ ≤ dec₂ * ‖Q‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hQ_pos.le
    linarith
  calc ‖f R q Q w - ∑ k : Fin count, (At k).value R q Q w‖
      = ‖(f R q Q w - g R q Q w) + (g R q Q w - ∑ k : Fin count, (At k).value R q Q w)‖ := by
        ring_nf
    _ ≤ ‖f R q Q w - g R q Q w‖ + ‖g R q Q w - ∑ k : Fin count, (At k).value R q Q w‖ :=
        norm_add_le _ _
    _ ≤ C₂ * Real.exp (-(dec₂ * ‖Q‖)) + C₁ * Real.exp (-(dec₁ * ‖Q‖)) := add_le_add hb₂ hb₁
    _ ≤ C₂ * Real.exp (-(min dec₁ dec₂ * ‖Q‖)) + C₁ * Real.exp (-(min dec₁ dec₂ * ‖Q‖)) :=
        add_le_add (mul_le_mul_of_nonneg_left hexp₂ hC₂.le)
          (mul_le_mul_of_nonneg_left hexp₁ hC₁.le)
    _ = (C₁ + C₂) * Real.exp (-(min dec₁ dec₂ * ‖Q‖)) := by ring

/-- Pointwise equality on the valid wide-room domain preserves `IsAtomic`. -/
theorem isAtomic_congr {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ} {room : Set (ComplexSpace a)}
    {upper : Bool} {f g : ℝ → ℂ → ℂ → ComplexSpace a → ℂ}
    (hg : IsAtomic d r θ₀ s₀ α₀ room upper g) (T' : ℝ)
    (heq : ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T' < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        f R q Q w = g R q Q w) :
    IsAtomic d r θ₀ s₀ α₀ room upper f := by
  refine isAtomic_congr_exp hg ⟨T', 1, 1, one_pos, one_pos, ?_⟩
  intro q Q hqQ hT w hw R hQR hRQ hqR
  rw [heq q Q hqQ hT w hw R hQR hRQ hqR, sub_self, norm_zero]
  positivity

/-- A finite sum of atomic quantities is atomic. -/
theorem isAtomic_finset_sum {ι : Type*} {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (s : Finset ι)
    (F : ι → ℝ → ℂ → ℂ → ComplexSpace a → ℂ)
    (hF : ∀ i ∈ s, IsAtomic d r θ₀ s₀ α₀ room upper (F i)) :
    IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w => ∑ i ∈ s, F i R q Q w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using isAtomic_zero d r θ₀ s₀ α₀ room upper
  | @insert i₀ s hi₀ ih =>
      have h0 : IsAtomic d r θ₀ s₀ α₀ room upper (F i₀) :=
        hF i₀ (Finset.mem_insert_self i₀ s)
      have hs : IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w => ∑ i ∈ s, F i R q Q w) :=
        ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.sum_insert hi₀] using isAtomic_add h0 hs

/-- Any prefactor times a bounded analytic function of `w ∈ room` is atomic. -/
theorem isAtomic_prefactor_analytic {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool} (π : ℤ × ℤ × ℕ × ℕ)
    {g : ComplexSpace a → ℂ} (hg_an : AnalyticOnNhd ℂ g room)
    {B : ℝ} (hg_bd : ∀ w ∈ room, ‖g w‖ ≤ B) :
    IsAtomic d r θ₀ s₀ α₀ room upper (fun _ q Q w => chargePrefactor d π q Q * g w) := by
  let G : ℝ := max 1 B
  have hG1 : 1 ≤ G := le_max_left 1 B
  have hBG : B ≤ G := le_max_right 1 B
  let fr : ℝ := max 1 (4 * r + 1)
  have hfr : 4 * r < fr := lt_of_lt_of_le (by linarith) (le_max_right 1 (4 * r + 1))
  have hp_w : ∀ s : Set (ℂ × (Fin 5 → ℂ) × ComplexSpace a),
      AnalyticOnNhd ℂ (fun p => p.2.2) s := fun s =>
    (analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)).mono (Set.subset_univ s)
  have hp_wf : ∀ s : Set ((Fin 5 → ℂ) × ComplexSpace a),
      AnalyticOnNhd ℂ (fun p => p.2) s := fun s =>
    analyticOnNhd_snd.mono (Set.subset_univ s)
  let O : SlowChargeOuter r θ₀ α₀ room upper :=
    { outer := fun j _ _ w => if j = 0 then g w else 0
      outerFormal := fun j k _ w => if j = 0 ∧ k = 0 then g w else 0
      formalRadius := fr
      formalRadius_gt := hfr
      gevrey := G
      one_le_gevrey := hG1
      outer_analytic := by
        intro j
        by_cases hj : j = 0
        · subst hj
          have hfun : (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
              if (0 : ℕ) = 0 then g p.2.2 else 0) = (fun p => g p.2.2) := by
            ext p; rfl
          rw [hfun]
          exact hg_an.comp (hp_w _) fun _ hp => hp.2.2
        · have hfun : (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
              if j = 0 then g p.2.2 else 0) = fun _ => 0 := by
            ext p; simp [hj]
          rw [hfun]
          exact analyticOnNhd_const
      outer_bound := by
        intro j q ζ w _ _ hw
        by_cases hj : j = 0
        · subst hj
          simp only [ite_true, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one]
          exact (hg_bd w hw).trans hBG
        · simp only [hj, ite_false, norm_zero]
          positivity
      outerFormal_analytic := by
        intro j k
        by_cases hj : j = 0 ∧ k = 0
        · rcases hj with ⟨rfl, rfl⟩
          have hfun : (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
              if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then g p.2 else 0) = (fun p => g p.2) := by
            ext p; rfl
          rw [hfun]
          exact hg_an.comp (hp_wf _) fun _ hp => hp.2
        · have hfun : (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
              if j = 0 ∧ k = 0 then g p.2 else 0) = fun _ => 0 := by
            ext p; simp [hj]
          rw [hfun]
          exact analyticOnNhd_const
      outerFormal_bound := by
        intro j k ζ w _ hw
        by_cases hj : j = 0 ∧ k = 0
        · rcases hj with ⟨rfl, rfl⟩
          simp only [and_self, ite_true, add_zero, zero_add, pow_one, Nat.factorial_zero,
            Nat.cast_one, mul_one]
          exact (hg_bd w hw).trans hBG
        · simp only [hj, ite_false, norm_zero]
          positivity
      outer_formal := by
        refine ⟨1, one_pos, fun proportion hprop_pos _ => ⟨1, 1, one_pos, one_pos, ?_⟩⟩
        intro j q ζ w hq _ _ J hJ1 _
        have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr (additiveInnerRoom_ne_zero_pub hq)
        have hJ_pos : 0 < J := by
          by_contra h0
          have hJ0 : J = 0 := Nat.eq_zero_of_not_pos h0
          subst hJ0
          have : 0 < proportion * ‖q‖ := mul_pos hprop_pos hq_pos
          simp only [Nat.cast_zero, mul_zero] at hJ1
          linarith
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ_pos.ne'
        by_cases hj : j = 0
        · subst hj
          rw [Finset.sum_range_succ']
          have htail : ∑ i ∈ Finset.range m,
              (if (0 : ℕ) = 0 ∧ i + 1 = 0 then g w else 0) * q⁻¹ ^ (i + 1) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp
          rw [htail]
          simp only [and_self, ite_true, pow_zero, mul_one, zero_add, sub_self, norm_zero]
          positivity
        · have hsum : ∑ k ∈ Finset.range (m + 1),
              (if j = 0 ∧ k = 0 then g w else 0) * q⁻¹ ^ k = 0 :=
            Finset.sum_eq_zero fun k _ => by simp [hj]
          rw [hsum]
          simp only [hj, ite_false, sub_zero, norm_zero]
          positivity }
  have hlink : SlowChargeOuterLink d s₀ O (fun _ _ _ w => g w) := by
    refine ⟨1, one_pos, fun proportion hprop_pos _ => ⟨1, 1, 1, one_pos, one_pos, ?_⟩⟩
    intro q Q _ hQ w _ R _ _ _ J hJ1 _
    have hQ_pos : 0 < ‖Q‖ := by linarith
    have hJ_pos : 0 < J := by
      by_contra h0
      have hJ0 : J = 0 := Nat.eq_zero_of_not_pos h0
      subst hJ0
      have : 0 < proportion * ‖Q‖ := mul_pos hprop_pos hQ_pos
      simp only [Nat.cast_zero, mul_zero] at hJ1
      linarith
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ_pos.ne'
    change ‖g w - ∑ j ∈ Finset.range (m + 1),
        (if j = 0 then g w else 0) * Q⁻¹ ^ j‖ ≤ 1 * Real.exp (-(1 * ‖Q‖))
    rw [Finset.sum_range_succ']
    have htail : ∑ i ∈ Finset.range m, (if i + 1 = 0 then g w else 0) * Q⁻¹ ^ (i + 1) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp
    rw [htail]
    simp only [ite_true, pow_zero, mul_one, zero_add, sub_self, norm_zero]
    positivity
  exact isAtomic_ofOuter π O hlink

/-- Any bounded analytic function of `w ∈ room` (independent of `R, q, Q`) is atomic. -/
theorem isAtomic_analytic_w {a : ℕ} {d : ℕ} {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    {g : ComplexSpace a → ℂ} (hg_an : AnalyticOnNhd ℂ g room)
    {B : ℝ} (hg_bd : ∀ w ∈ room, ‖g w‖ ≤ B) :
    IsAtomic d r θ₀ s₀ α₀ room upper (fun _ _ _ w => g w) := by
  have h := isAtomic_prefactor_analytic (d := d) (r := r) (θ₀ := θ₀) (s₀ := s₀) (α₀ := α₀)
    (room := room) (upper := upper) (0, 0, 0, 0) hg_an hg_bd
  refine isAtomic_congr h 0 fun q Q _ _ w _ R _ _ _ => ?_
  rw [chargePrefactor_zero_eq_one, one_mul]

/-- Any complex constant is atomic. -/
theorem isAtomic_const {a : ℕ} (d : ℕ) (r θ₀ s₀ α₀ : ℝ) (room : Set (ComplexSpace a))
    (upper : Bool) (c : ℂ) :
    IsAtomic d r θ₀ s₀ α₀ room upper (fun _ _ _ _ => c) :=
  isAtomic_analytic_w analyticOnNhd_const (B := ‖c‖) (fun _ _ => le_rfl)

/-- The constant `1` is atomic. -/
theorem isAtomic_one {a : ℕ} (d : ℕ) (r θ₀ s₀ α₀ : ℝ) (room : Set (ComplexSpace a))
    (upper : Bool) :
    IsAtomic d r θ₀ s₀ α₀ room upper (fun _ _ _ _ => 1) :=
  isAtomic_const d r θ₀ s₀ α₀ room upper 1

/-- Any explicit `chargePrefactor d π q Q` is atomic. -/
theorem isAtomic_prefactor {a : ℕ} (d : ℕ) (r θ₀ s₀ α₀ : ℝ) (room : Set (ComplexSpace a))
    (upper : Bool) (π : ℤ × ℤ × ℕ × ℕ) :
    IsAtomic d r θ₀ s₀ α₀ room upper (fun _ q Q _ => chargePrefactor d π q Q) := by
  have h := isAtomic_prefactor_analytic (d := d) (r := r) (θ₀ := θ₀) (s₀ := s₀) (α₀ := α₀)
    (room := room) (upper := upper) π (g := fun _ => 1) analyticOnNhd_const
    (B := 1) (fun _ _ => by simp)
  exact isAtomic_congr h 0 fun q Q _ _ w _ R _ _ _ => (mul_one _).symm

/-- Scalar multiplication by a constant preserves `IsAtomic`. -/
theorem isAtomic_const_mul {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (hr : additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀) (c : ℂ)
    {f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ} (hf : IsAtomic d r θ₀ s₀ α₀ room upper f) :
    IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w => c * f R q Q w) :=
  isAtomic_mul hd hr hθ₀ (isAtomic_const d r θ₀ s₀ α₀ room upper c) hf

/-- Negation preserves `IsAtomic`. -/
theorem isAtomic_neg {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (hr : additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀)
    {f : ℝ → ℂ → ℂ → ComplexSpace a → ℂ} (hf : IsAtomic d r θ₀ s₀ α₀ room upper f) :
    IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w => -f R q Q w) := by
  have h := isAtomic_const_mul hd hr hθ₀ (-1 : ℂ) hf
  exact isAtomic_congr h 0 fun _ _ _ _ _ _ _ _ _ _ => by ring

/-- A finite product of atomic quantities is atomic. -/
theorem isAtomic_finset_prod {ι : Type*} {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (hr : additiveAChargeRadius d ≤ r) (hθ₀ : 1 ≤ θ₀) (s : Finset ι)
    (F : ι → ℝ → ℂ → ℂ → ComplexSpace a → ℂ)
    (hF : ∀ i ∈ s, IsAtomic d r θ₀ s₀ α₀ room upper (F i)) :
    IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w => ∏ i ∈ s, F i R q Q w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.prod_empty] using isAtomic_one d r θ₀ s₀ α₀ room upper
  | @insert i₀ s hi₀ ih =>
      have h0 : IsAtomic d r θ₀ s₀ α₀ room upper (F i₀) :=
        hF i₀ (Finset.mem_insert_self i₀ s)
      have hs : IsAtomic d r θ₀ s₀ α₀ room upper (fun R q Q w => ∏ i ∈ s, F i R q Q w) :=
        ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
      simpa only [Finset.prod_insert hi₀] using isAtomic_mul hd hr hθ₀ h0 hs

/-- Any bound `‖I.inner R q 0 w - c₀‖ ≤ ρ₀` valid for all `R` with `InnerValid` automatically
extends to `‖I.innerInfinite 0 q w - c₀‖ ≤ ρ₀` by letting `R → ∞` in `I.inner_infinite 1`. -/
theorem norm_innerInfinite_zero_sub_le {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ α₀ : ℝ}
    (hr : 0 < r) (hθ₀ : 0 ≤ θ₀) {room : Set (ComplexSpace a)} {upper : Bool}
    (I : SlowChargeInner d r θ₀ α₀ room upper) {c₀ : ℂ} {ρ₀ : ℝ}
    {q : ℂ} {w : ComplexSpace a} (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hw : w ∈ room)
    (hmem : ∀ R : ℝ, InnerValid θ₀ α₀ upper d r R q 0 → ‖I.inner R q 0 w - c₀‖ ≤ ρ₀) :
    ‖I.innerInfinite 0 q w - c₀‖ ≤ ρ₀ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨C, hC_pos, hinf⟩ := I.inner_infinite 1
  have hq_pos : 0 < ‖q‖ := lt_of_le_of_lt hθ₀ (hq.1.trans_le (Complex.re_le_norm q))
  let R : ℝ := max (‖q‖ + 1) (C / ε + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hqR : ‖q‖ < 2 * R := by
    have : ‖q‖ + 1 ≤ R := le_max_left _ _
    linarith
  have h0d : (0 : ℝ) ^ d = 0 := zero_pow hd.ne'
  have hval : InnerValid θ₀ α₀ upper d r R q 0 := by
    refine ⟨hq, hqR, ?_, ?_⟩
    · simpa only [norm_zero] using mul_pos (by norm_num : (0 : ℝ) < 2) hr
    · simp only [norm_zero, h0d, zero_mul]
      linarith
  have happrox := hinf R q 0 w hq hqR (by simpa only [norm_zero] using hr) hw
    (by simp only [norm_zero, h0d, zero_mul]; linarith)
  simp only [Finset.sum_range_one, pow_zero, mul_one, norm_zero, pow_one, zero_add] at happrox
  have hCR : C * R⁻¹ ≤ ε := by
    have hR_ge : C / ε + 1 ≤ R := le_max_right _ _
    have hCR_lt : C < ε * R := by
      have := mul_lt_mul_of_pos_left (lt_of_lt_of_le (lt_add_one (C / ε)) hR_ge) hε
      rwa [mul_div_cancel₀ C hε.ne'] at this
    rw [← div_eq_mul_inv, div_le_iff₀ hR_pos]
    exact hCR_lt.le
  calc ‖I.innerInfinite 0 q w - c₀‖
      = ‖(I.inner R q 0 w - c₀) - (I.inner R q 0 w - I.innerInfinite 0 q w)‖ := by
        congr 1; ring
    _ ≤ ‖I.inner R q 0 w - c₀‖ + ‖I.inner R q 0 w - I.innerInfinite 0 q w‖ := norm_sub_le _ _
    _ ≤ ρ₀ + C * R⁻¹ := add_le_add (hmem R hval) happrox
    _ ≤ ρ₀ + ε := by linarith

/-- Shrink the `formalRadius` of a `SlowChargeOuterSlots` record to `ρ' ∈ (4 * r, O.formalRadius]`. -/
def restrictOuterSlotsFormalRadius {a : ℕ} {m : ℕ} {r θ₀ α₀ : ℝ}
    {room : Set (ComplexSpace a)} {upper : Bool}
    (O : SlowChargeOuterSlots m r θ₀ α₀ room upper) (ρ' : ℝ)
    (hgt : 4 * r < ρ') (hle : ρ' ≤ O.formalRadius) :
    SlowChargeOuterSlots m r θ₀ α₀ room upper where
  center := O.center
  radius := O.radius
  radius_pos := O.radius_pos
  outer := O.outer
  outerFormal := O.outerFormal
  formalRadius := ρ'
  formalRadius_gt := hgt
  gevrey := O.gevrey
  one_le_gevrey := O.one_le_gevrey
  outer_analytic := O.outer_analytic
  outer_bound := O.outer_bound
  outerFormal_analytic := fun j k => (O.outerFormal_analytic j k).mono
    (Set.prod_mono (Metric.ball_subset_ball hle) Subset.rfl)
  outerFormal_bound := fun j k ζ w u hζ hw hu =>
    O.outerFormal_bound j k ζ w u (Metric.ball_subset_ball hle hζ) hw hu
  outer_formal := O.outer_formal

/-- Build a 1-slot `SlowChargeAtom` (hence `IsAtomic`) from a 1-slot `SlowChargeOuterSlots` record
and a `SlowChargeInner` factor staying in the half-radius ball. -/
theorem isAtomic_ofOneSlot {a : ℕ} {d : ℕ} (hd : 0 < d) {r θ₀ s₀ α₀ : ℝ}
    (hr : 0 < r) (hθ₀ : 0 ≤ θ₀) {room : Set (ComplexSpace a)} {upper : Bool}
    (π : ℤ × ℤ × ℕ × ℕ) (O : SlowChargeOuterSlots 1 r θ₀ α₀ room upper)
    (I : SlowChargeInner d r θ₀ α₀ room upper)
    (g : ℝ → ℂ → ℂ → ComplexSpace a → ℂ → ℂ)
    (h : ℝ → ℂ → ℂ → ComplexSpace a → ℂ)
    (hmem : ∀ R q z w, InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖I.inner R q z w - O.center 0‖ ≤ O.radius / 2)
    (hmem0 : ∀ z w, ‖z‖ < min O.formalRadius I.formalRadius → w ∈ room →
      ‖I.innerFormal 0 z w - O.center 0‖ ≤ O.radius / 2)
    (hlink_out : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ →
        ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
        ∀ v ∈ Metric.ball O.center O.radius,
        ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
          ‖g R q Q w (v 0) -
            ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w v * Q⁻¹ ^ j‖ ≤
            constant * Real.exp (-(decay * ‖Q‖)))
    (hlink_in : SlowChargeInnerLink s₀ I h) :
    IsAtomic d r θ₀ s₀ α₀ room upper
      (fun R q Q w => chargePrefactor d π q Q * g R q Q w (h R q Q w)) := by
  let ρ' := min O.formalRadius I.formalRadius
  have hgt : 4 * r < ρ' := lt_min O.formalRadius_gt I.formalRadius_gt
  let O' := restrictOuterSlotsFormalRadius O ρ' hgt (min_le_left _ _)
  let term : SlowChargeTerm d r θ₀ α₀ room upper :=
    { prefactor := π
      slots := 1
      outer := O'
      inner := fun _ => I
      formalRadius_le := fun _ => min_le_right _ _
      inner_mem := fun i R q z w hq hqR hz hw hzd => by
        fin_cases i
        exact hmem R q z w ⟨hq, hqR, hz, hzd⟩ hw
      formal_mem := fun i z w hz hw => by
        fin_cases i
        exact hmem0 z w hz hw
      infinite_mem := fun i q w hq hw => by
        fin_cases i
        exact norm_innerInfinite_zero_sub_le hd hr hθ₀ I hq hw
          (fun R hv => hmem R q 0 w hv hw) }
  let A_atom : SlowChargeAtom d r θ₀ s₀ α₀ room upper :=
    { term := term
      outerActual := fun R q Q w v => g R q Q w (v 0)
      innerActual := fun _ => h
      outer_link := hlink_out
      inner_link := fun _ => hlink_in }
  exact isAtomic_of_atom A_atom fun _ _ _ _ => rfl

end Hilbert16.AdditiveB

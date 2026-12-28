import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.PolygonObstacle
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.AdditiveB.ChargeBaseFlow
import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.DummyMirror
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerDefs
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.ResidualInnerWorking
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Actual
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalArray
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowState
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Smallness of the pure-left transformation at the inner endpoint -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveInnerRoom InnerValid chargeArguments)
open scoped BigOperators

private lemma pureLeft_fastMonomial_zero {k : ℕ} (n : Fin k → ℕ) :
    fastMonomial (0 : ComplexSpace k) n = if n = 0 then 1 else 0 := by
  unfold fastMonomial
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [hn, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)

private lemma pureLeft_fastMonomial_norm_le {k : ℕ} (v : ComplexSpace k) (μ : Fin k → ℕ) :
    ‖fastMonomial v μ‖ ≤ ‖v‖ ^ ∑ i, μ i := by
  simp only [fastMonomial, norm_prod, norm_pow]
  calc
    ∏ i, ‖v i‖ ^ μ i ≤ ∏ i, ‖v‖ ^ μ i :=
      Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _)
        (fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v _) _)
    _ = ‖v‖ ^ ∑ i, μ i := Finset.prod_pow_eq_pow_sum Finset.univ μ ‖v‖

private lemma pureLeft_zero_index (S : AdditiveBSpec) :
    Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ) = 0 := by
  funext i
  induction i using Fin.addCases with
  | left j => simp
  | right j => simp

private lemma pureLeft_imbalance_zero (S : AdditiveBSpec) :
    additiveImbalance S (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)) = 0 := by
  rw [pureLeft_zero_index]
  unfold additiveImbalance additiveLeftCharge additiveRightCharge
  simp

private lemma pureLeft_rightTail_zero {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R) :
    T.rightTail true 0 upper q R x 0 = 0 := by
  have hs := T.right_tail_sum true 0 upper q R x (0 : ComplexSpace S.left.count) hq hR hx
    (by simpa using T.fastRadius_positive)
  have hs' : HasSum (fun m : Fin S.left.count → ℕ =>
      T.transformCoefficient upper q R (Fin.append m (0 : Fin S.right.count → ℕ)) x *
        fastMonomial (0 : ComplexSpace S.left.count) m)
      (T.rightTail true 0 upper q R x 0) := by
    simpa using hs
  rw [← hs'.tsum_eq]
  have hfun : (fun m : Fin S.left.count → ℕ =>
      T.transformCoefficient upper q R (Fin.append m (0 : Fin S.right.count → ℕ)) x *
        fastMonomial (0 : ComplexSpace S.left.count) m) = 0 := by
    funext m
    by_cases hm : m = 0
    · subst hm
      rw [T.transform_balanced upper q R _ x (pureLeft_imbalance_zero S), zero_mul]
      simp
    · rw [pureLeft_fastMonomial_zero, if_neg hm, mul_zero]
      simp
  rw [hfun]
  exact tsum_zero

private lemma pureLeft_normExp {e : ℚ} {w : ℂ} (hw : w ≠ 0) :
    ‖Complex.exp (-((e : ℚ) : ℂ) * Complex.log w)‖ = ‖w‖ ^ (-(e : ℝ)) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.2 hw)]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.log_re]
  ring

private lemma pureLeft_expCancel (e : ℚ) (L : ℂ) :
    Complex.exp (-((e : ℚ) : ℂ) * L) * Complex.exp (((e : ℚ) : ℂ) * L) = 1 := by
  rw [← Complex.exp_add, show -((e : ℚ) : ℂ) * L + ((e : ℚ) : ℂ) * L = 0 by ring, Complex.exp_zero]

private lemma pureLeft_denom_dvd (S : AdditiveBSpec) (j : Fin S.slow.count) :
    (S.slow.exponent j).den ∣ additiveBDenominator S := by
  unfold additiveBDenominator
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _) _

private lemma pureLeft_power_cast (S : AdditiveBSpec) (j : Fin S.slow.count)
    (hj : 0 ≤ S.slow.exponent j) :
    ((residualPositivePower S j : ℕ) : ℝ) =
      (additiveBDenominator S : ℝ) * ((S.slow.exponent j : ℚ) : ℝ) := by
  obtain ⟨k, hk⟩ := pureLeft_denom_dvd S j
  have hkey : S.slow.exponent j * (additiveBDenominator S : ℚ) =
      ((((S.slow.exponent j).num * (k : ℤ)) : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hnn : 0 ≤ (S.slow.exponent j).num * (k : ℤ) :=
    mul_nonneg (Rat.num_nonneg.2 hj) (by positivity)
  have hN : ((residualPositivePower S j : ℕ) : ℤ) = (S.slow.exponent j).num * (k : ℤ) := by
    unfold residualPositivePower
    rw [hkey, Rat.num_intCast, Int.toNat_of_nonneg hnn]
  have hQ : ((residualPositivePower S j : ℕ) : ℚ) =
      S.slow.exponent j * (additiveBDenominator S : ℚ) := by
    rw [hkey]
    exact_mod_cast hN
  have hR := congrArg (fun q : ℚ => (q : ℝ)) hQ
  push_cast at hR
  linarith

private lemma pureLeft_slot {z q : ℂ} {N d : ℕ} {R M : ℝ} {e : ℚ} (hq : q ≠ 0) (hR : 0 < R)
    (he : 0 ≤ (e : ℝ)) (hN : (N : ℝ) = (d : ℝ) * (e : ℝ)) (hM : ‖z‖ ^ d * R ≤ M * ‖q‖) :
    ‖z ^ N * Complex.exp (-((e : ℚ) : ℂ) * Complex.log q)‖ * R ^ (e : ℝ) ≤ M ^ (e : ℝ) := by
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq
  have hzn : 0 ≤ ‖z‖ := norm_nonneg z
  have hX0 : 0 ≤ ‖z‖ ^ d * R / ‖q‖ := div_nonneg (by positivity) hqn.le
  have hXM : ‖z‖ ^ d * R / ‖q‖ ≤ M := (div_le_iff₀ hqn).2 hM
  have hkey : (‖z‖ ^ d * R / ‖q‖) ^ (e : ℝ) = ‖z‖ ^ N * ‖q‖ ^ (-(e : ℝ)) * R ^ (e : ℝ) := by
    rw [Real.div_rpow (by positivity) hqn.le, Real.mul_rpow (by positivity) hR.le,
      Real.rpow_neg hqn.le, ← Real.rpow_natCast ‖z‖ d, ← Real.rpow_mul hzn, ← hN,
      Real.rpow_natCast]
    ring
  rw [norm_mul, norm_pow, pureLeft_normExp hq, ← hkey]
  exact Real.rpow_le_rpow hX0 hXM he

private lemma pureLeft_expAbs (S : AdditiveBSpec) (j : Fin S.slow.count) :
    |((S.slow.exponent j : ℚ) : ℝ)| ≤
      (additiveBRoomExponentBound (additiveBRoomData S) : ℝ) := by
  have h1 : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤
      ∑ i : Fin S.slow.count, ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊ :=
    Finset.single_le_sum (f := fun i : Fin S.slow.count => ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h2 : (∑ i : Fin S.slow.count, ⌈|((S.slow.exponent i : ℚ) : ℝ)|⌉₊) ≤
      additiveBRoomExponentBound (additiveBRoomData S) := by
    unfold additiveBRoomExponentBound additiveBRoomData
    exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  exact (Nat.le_ceil _).trans (by exact_mod_cast h1.trans h2)

private lemma pureLeft_decode (S : AdditiveBSpec) (q z : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ) :
    additiveBSlowPoint S (q / 2) q (residualInnerSlowArguments S q z y u) =
      residualInnerPoint S q z y u := by
  unfold additiveBSlowPoint residualInnerSlowArguments residualInnerPoint
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext i
        dsimp
        induction i using Fin.addCases with
        | left j =>
          rw [Fin.append_left, Fin.append_left]
        | right k =>
          unfold residualInnerAmplitudes
          rw [Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right]
  · dsimp
    rw [Fin.append_right, Fin.append_left]

private lemma pureLeft_exp_one_le : Real.exp 1 ≤ 3 := by
  have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  exact h.trans (by norm_num)

private lemma pureLeft_ratio_le (n : ℕ) :
    (1 + 1 / ((n : ℝ) + 1)) ^ n ≤ 3 := by
  have hx : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have h1 : 1 + 1 / ((n : ℝ) + 1) ≤ Real.exp (1 / ((n : ℝ) + 1)) := by
    simpa [add_comm] using Real.add_one_le_exp (1 / ((n : ℝ) + 1))
  have hpow : (1 + 1 / ((n : ℝ) + 1)) ^ n ≤
      (Real.exp (1 / ((n : ℝ) + 1))) ^ n :=
    pow_le_pow_left₀ (by positivity) h1 n
  have hrewrite : (Real.exp (1 / ((n : ℝ) + 1))) ^ n =
      Real.exp (n * (1 / ((n : ℝ) + 1))) :=
    (Real.exp_nat_mul (1 / ((n : ℝ) + 1)) n).symm
  have hfrac : (n : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_one (by positivity)).2 (le_of_lt (lt_add_one _))
  have hexp : Real.exp (n * (1 / ((n : ℝ) + 1))) ≤ Real.exp 1 :=
    (Real.exp_le_exp).2 (by push_cast; exact hfrac)
  exact hpow.trans (by rw [hrewrite]; exact hexp.trans pureLeft_exp_one_le)

private lemma pureLeft_core_pack {S : AdditiveBSpec} {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S)) :
    (32 : ℝ) ≤ additiveBChargeRadius (additiveBDenominator S) ∧
      (256 : ℝ) ≤
        (8 * additiveBChargeRadius (additiveBDenominator S)) ^ additiveBDenominator S ∧
      1 ≤ ((8 * additiveBChargeRadius (additiveBDenominator S)) ^ additiveBDenominator S) ^
            additiveBRoomExponentBound (additiveBRoomData S) ∧
      c' * ((8 * additiveBChargeRadius (additiveBDenominator S)) ^ additiveBDenominator S) ^
            additiveBRoomExponentBound (additiveBRoomData S) ≤ (1 : ℝ) / 4096 ∧
      c' ≤ 1 / 4096 ∧
      ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤
        (additiveBRoomExponentBound (additiveBRoomData S) : ℝ) := by
  set d : ℕ := additiveBDenominator S
  set r : ℝ := additiveBChargeRadius d
  set E : ℕ := additiveBRoomExponentBound (additiveBRoomData S)
  set M : ℝ := (8 * r) ^ d
  set Kpow : ℝ := M ^ E
  have hr_def : r = 16 * (d : ℝ) + 32 := rfl
  have hr32 : (32 : ℝ) ≤ r := by
    rw [hr_def]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith only [hd0]
  have hM1 : 1 ≤ M := by
    exact one_le_pow₀ (by
      calc (1 : ℝ) ≤ 32 := by norm_num
        _ ≤ r := hr32
        _ ≤ 8 * r := le_mul_of_one_le_left (le_trans (by norm_num) hr32) (by norm_num))
  have hd1 : 1 ≤ d := additiveBDenominator_pos S
  have hM256 : 256 ≤ M := by
    have hbase : (1 : ℝ) ≤ 8 * r := by linarith only [hr32]
    have h := le_self_pow₀ hbase (show d ≠ 0 by omega)
    linarith only [h, hr32]
  have hK1 : 1 ≤ Kpow := one_le_pow₀ hM1
  have hK0 : 0 ≤ Kpow := by linarith only [hK1]
  have hcc' : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S) /
      (8 * r) ^ (d * (1 + E)) := by
    have hcore := hcc
    rw [additiveBChargeCoreFraction] at hcore
    have hden : additiveBRoomDenominator (additiveBRoomData S) = d := by
      unfold d
      unfold additiveBRoomDenominator additiveBDenominator additiveBRoomData
      rfl
    have hExp : additiveBRoomExponentBound (additiveBRoomData S) = E := rfl
    have hrEq : additiveBChargeRadius d = r := rfl
    rw [hden, hExp, hrEq] at hcore
    exact hcore
  have hpF : additiveBChargeRoomFraction (additiveBRoomData S) ≤ 1 / 4096 := by
    unfold additiveBChargeRoomFraction
    exact min_le_left _ _
  have hQpos : 0 < (8 * r) ^ (d * (1 + E)) := by positivity
  have hcQ := (le_div_iff₀ hQpos).1 hcc'
  have hQ : (8 * r) ^ (d * (1 + E)) = Kpow * M := by
    rw [pow_mul, add_comm, pow_succ]
  have hcK : c' * Kpow ≤ 1 / 4096 := by
    have h1 : c' * Kpow ≤ c' * (Kpow * M) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hK0 hM1) hc'.le
    exact h1.trans (by rw [← hQ]; exact hcQ.trans hpF)
  have hcsmall : c' ≤ 1 / 4096 :=
    (le_mul_of_one_le_right hc'.le hK1).trans hcK
  exact ⟨hr32, hM256, hK1, hcK, hcsmall, fun j => pureLeft_expAbs S j⟩

private lemma pureLeft_schwarz {n : ℕ} {R M : ℝ} (hR : 0 < R)
    (f : ComplexSpace n → ℂ)
    (hd : DifferentiableOn ℂ f (ball (0 : ComplexSpace n) R))
    (h0 : f 0 = 0)
    (hb : ∀ v, ‖v‖ < R → ‖f v‖ ≤ M)
    {v : ComplexSpace n} (hv : ‖v‖ < R) :
    ‖f v‖ ≤ M / R * ‖v‖ := by
  by_cases hv0 : v = 0
  · simp [hv0, h0]
  · have hEnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let dir : ComplexSpace n := (‖v‖ : ℂ)⁻¹ • v
    let g : ℂ → ℂ := fun t => f (t • dir)
    have hnormu : ‖dir‖ = 1 := by
      simp [dir, norm_smul, norm_inv, Complex.norm_real]
      exact inv_mul_cancel₀ hEnorm.ne'
    have hslice : DifferentiableOn ℂ (fun t : ℂ => t • dir) (ball (0 : ℂ) R) :=
      (differentiable_id.smul_const dir).differentiableOn
    have hmaps_line : MapsTo (fun t : ℂ => t • dir) (ball (0 : ℂ) R) (ball (0 : ComplexSpace n) R) := by
      intro t ht
      have ht' : ‖t‖ < R := by simpa [mem_ball, dist_zero_right] using ht
      rw [mem_ball, dist_zero_right, norm_smul, hnormu, mul_one]
      exact ht'
    have hdiff : DifferentiableOn ℂ g (ball (0 : ℂ) R) :=
      hd.comp hslice hmaps_line
    have hg0 : g 0 = 0 := by simp [g, h0]
    have hto : MapsTo g (ball (0 : ℂ) R) (closedBall (g 0) M) := by
      intro t ht
      rw [mem_closedBall, hg0, dist_zero_right]
      have ht' : ‖t‖ < R := by simpa [mem_ball, dist_zero_right] using ht
      have harg : ‖t • dir‖ < R := by rw [norm_smul, hnormu, mul_one]; exact ht'
      simpa [g] using hb (t • dir) harg
    have hzt : (‖v‖ : ℂ) ∈ ball (0 : ℂ) R := by
      simpa [mem_ball, dist_zero_right] using hv
    have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hto hzt
    have hpoint : (‖v‖ : ℂ) • dir = v := by
      simp [dir, smul_smul, hEnorm.ne']
    simpa [g, hg0, hpoint, dist_zero_right] using hschwarz

private lemma pureLeft_tail_diff {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R) :
    DifferentiableOn ℂ (fun E : ComplexSpace S.left.count => T.rightTail true 0 upper q R x E)
      (ball (0 : ComplexSpace S.left.count) T.fastRadius) := by
  intro E hE
  have hEn : ‖E‖ < T.fastRadius := by simpa [mem_ball, dist_zero_right] using hE
  have hjoint := T.right_tail_analytic true 0 upper q R hq hR (x, E) ⟨hx, hEn⟩
  have hpair : AnalyticAt ℂ (fun E' : ComplexSpace S.left.count => (x, E')) E :=
    analyticAt_const.prod analyticAt_id
  exact (hjoint.comp hpair).differentiableAt.differentiableWithinAt

private lemma pureLeft_fast_le {c' e Ts Tf Af Po Ao tail : ℝ}
    (hc' : 0 < c') (hcs : c' ≤ 1 / 4096) (hAf : 0 < Af) (hTf : 2 * Af < Tf)
    (hTs : 0 < Ts) (hPo : 0 < Po) (hAo : 0 < Ao) (h8 : 8 * Po < Ao)
    (he : 0 ≤ e) (helt : e < 7 / 4 * c' * (Po / Ts * Af))
    (ht : tail ≤ (Ts / 8) / Tf * e) :
    tail ≤ Ao / 16 := by
  set B : ℝ := 7 / 4 * c' * (Po / Ts * Af)
  have hhalf : Po / 2 < Ao / 16 := by linarith
  have hnum : (7 : ℝ) / 64 * (1 / 4096) < 1 / 2 := by norm_num
  rcases eq_or_lt_of_le he with rfl | hepos
  · have ht0 : tail ≤ 0 := by simpa using ht
    exact ht0.trans (by positivity)
  · have hB : 0 < B := lt_trans hepos helt
    have hTf0 : 0 < Tf := by linarith
    have hcoe : 0 < (Ts / 8) / Tf := div_pos (div_pos hTs (by norm_num)) hTf0
    have hlt1 : (Ts / 8) / Tf * e < (Ts / 8) / Tf * B :=
      mul_lt_mul_of_pos_left helt hcoe
    have hdiv : (Ts / 8) / Tf < (Ts / 8) / (2 * Af) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) hTf
    have hlt2 : (Ts / 8) / Tf * B < (Ts / 8) / (2 * Af) * B :=
      mul_lt_mul_of_pos_right hdiv hB
    have hkey : (Ts / 8) / (2 * Af) * B = (7 / 64) * c' * Po := by
      unfold B
      field_simp
      ring
    have hck : (7 / 64) * c' * Po ≤ (7 / 64) * (1 / 4096) * Po := by
      have h1 : (7 / 64) * c' ≤ (7 / 64) * (1 / 4096) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
      calc (7 / 64) * c' * Po = ((7 / 64) * c') * Po := by ring
        _ ≤ ((7 / 64) * (1 / 4096)) * Po := mul_le_mul_of_nonneg_right h1 hPo.le
        _ = (7 / 64) * (1 / 4096) * Po := by ring
    have hsmall : (7 / 64) * (1 / 4096) * Po < Po / 2 := by
      calc (7 / 64) * (1 / 4096) * Po < (1 / 2) * Po :=
            mul_lt_mul_of_pos_right hnum hPo
        _ = Po / 2 := by ring
    have hstrict : (Ts / 8) / Tf * e < Ao / 16 := by
      calc (Ts / 8) / Tf * e < (Ts / 8) / (2 * Af) * B := hlt1.trans hlt2
        _ = (7 / 64) * c' * Po := hkey
        _ ≤ (7 / 64) * (1 / 4096) * Po := hck
        _ < Po / 2 := hsmall
        _ < Ao / 16 := hhalf
    exact le_of_lt (ht.trans_lt hstrict)

private lemma pureLeft_formal_le {c' e Ts Af Po Ao tail : ℝ}
    (hc' : 0 < c') (hcs : c' ≤ 1 / 4096) (hAf : 0 < Af)
    (hTs : 0 < Ts) (hPo : 0 < Po) (hAo : 0 < Ao) (h8 : 8 * Po < Ao)
    (he : 0 ≤ e) (helt : e < 7 / 4 * c' * (Po / Ts * Af))
    (ht : tail ≤ (Ts / 8) / Af * e) :
    tail ≤ Ao / 16 := by
  set B : ℝ := 7 / 4 * c' * (Po / Ts * Af)
  have hhalf : Po / 2 < Ao / 16 := by linarith
  have hnum : (7 : ℝ) / 32 * (1 / 4096) < 1 / 2 := by norm_num
  rcases eq_or_lt_of_le he with rfl | hepos
  · have ht0 : tail ≤ 0 := by simpa using ht
    exact ht0.trans (by positivity)
  · have hB : 0 < B := lt_trans hepos helt
    have hcoe : 0 < (Ts / 8) / Af := by positivity
    have hlt1 : (Ts / 8) / Af * e < (Ts / 8) / Af * B :=
      mul_lt_mul_of_pos_left helt hcoe
    have hkey : (Ts / 8) / Af * B = (7 / 32) * c' * Po := by
      unfold B
      field_simp
      ring
    have hck : (7 / 32) * c' * Po ≤ (7 / 32) * (1 / 4096) * Po := by
      have h1 : (7 / 32) * c' ≤ (7 / 32) * (1 / 4096) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
      calc (7 / 32) * c' * Po = ((7 / 32) * c') * Po := by ring
        _ ≤ ((7 / 32) * (1 / 4096)) * Po := mul_le_mul_of_nonneg_right h1 hPo.le
        _ = (7 / 32) * (1 / 4096) * Po := by ring
    have hsmall : (7 / 32) * (1 / 4096) * Po < Po / 2 := by
      calc (7 / 32) * (1 / 4096) * Po < (1 / 2) * Po :=
            mul_lt_mul_of_pos_right hnum hPo
        _ = Po / 2 := by ring
    have hstrict : (Ts / 8) / Af * e < Ao / 16 := by
      calc (Ts / 8) / Af * e < (Ts / 8) / Af * B := hlt1
        _ = (7 / 32) * c' * Po := hkey
        _ ≤ (7 / 32) * (1 / 4096) * Po := hck
        _ < Po / 2 := hsmall
        _ < Ao / 16 := hhalf
    exact le_of_lt (ht.trans_lt hstrict)

private lemma pureLeft_passage_le {c' e Ts Tf Af Po Ao tail : ℝ}
    (hc' : 0 < c') (hcs : c' ≤ 1 / 4096) (hAf : 0 < Af) (hTf : 2 * Af < Tf)
    (hTs : 0 < Ts) (hPo : 0 < Po) (hAo : 0 < Ao) (h8 : 8 * Po < Ao)
    (he : 0 ≤ e) (helt : e < 7 / 4 * c' * (Po / Ts * Af))
    (ht : tail ≤ (Ts / 8) / Tf * e) :
    tail ≤ Ao / 32 := by
  set B : ℝ := 7 / 4 * c' * (Po / Ts * Af)
  have hquarter : Po / 4 < Ao / 32 := by linarith
  have hnum : (7 : ℝ) / 64 * (1 / 4096) < 1 / 4 := by norm_num
  rcases eq_or_lt_of_le he with rfl | hepos
  · have ht0 : tail ≤ 0 := by simpa using ht
    exact ht0.trans (by positivity)
  · have hB : 0 < B := lt_trans hepos helt
    have hTf0 : 0 < Tf := by linarith
    have hcoe : 0 < (Ts / 8) / Tf := div_pos (div_pos hTs (by norm_num)) hTf0
    have hlt1 : (Ts / 8) / Tf * e < (Ts / 8) / Tf * B :=
      mul_lt_mul_of_pos_left helt hcoe
    have hdiv : (Ts / 8) / Tf < (Ts / 8) / (2 * Af) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) hTf
    have hlt2 : (Ts / 8) / Tf * B < (Ts / 8) / (2 * Af) * B :=
      mul_lt_mul_of_pos_right hdiv hB
    have hkey : (Ts / 8) / (2 * Af) * B = (7 / 64) * c' * Po := by
      unfold B
      field_simp
      ring
    have hck : (7 / 64) * c' * Po ≤ (7 / 64) * (1 / 4096) * Po := by
      have h1 : (7 / 64) * c' ≤ (7 / 64) * (1 / 4096) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
      calc (7 / 64) * c' * Po = ((7 / 64) * c') * Po := by ring
        _ ≤ ((7 / 64) * (1 / 4096)) * Po := mul_le_mul_of_nonneg_right h1 hPo.le
        _ = (7 / 64) * (1 / 4096) * Po := by ring
    have hsmall : (7 / 64) * (1 / 4096) * Po < Po / 4 := by
      calc (7 / 64) * (1 / 4096) * Po < (1 / 4) * Po :=
            mul_lt_mul_of_pos_right hnum hPo
        _ = Po / 4 := by ring
    have hstrict : (Ts / 8) / Tf * e < Ao / 32 := by
      calc (Ts / 8) / Tf * e < (Ts / 8) / (2 * Af) * B := hlt1.trans hlt2
        _ = (7 / 64) * c' * Po := hkey
        _ ≤ (7 / 64) * (1 / 4096) * Po := hck
        _ < Po / 4 := hsmall
        _ < Ao / 32 := hquarter
    exact le_of_lt (ht.trans_lt hstrict)

private lemma pureLeft_state_le {c' zin Po Ao : ℝ}
    (hcs : c' ≤ 1 / 4096) (hPo : 0 < Po) (hAo : 0 < Ao) (h8 : 8 * Po < Ao)
    (hz : zin < 7 / 4 * c' * Po) :
    zin ≤ Ao / 32 := by
  have hnum : (7 : ℝ) / 4 * (1 / 4096) < 1 / 4 := by norm_num
  have hquarter : Po / 4 < Ao / 32 := by linarith
  have hck : 7 / 4 * c' * Po ≤ (7 / 4 * (1 / 4096)) * Po := by
    have h1 : 7 / 4 * c' ≤ 7 / 4 * (1 / 4096) :=
      mul_le_mul_of_nonneg_left hcs (by norm_num)
    calc 7 / 4 * c' * Po = (7 / 4 * c') * Po := by ring
      _ ≤ (7 / 4 * (1 / 4096)) * Po := mul_le_mul_of_nonneg_right h1 hPo.le
  have hsmall : (7 / 4 * (1 / 4096)) * Po < Po / 4 := by
    calc (7 / 4 * (1 / 4096)) * Po < (1 / 4) * Po := mul_lt_mul_of_pos_right hnum hPo
      _ = Po / 4 := by ring
  exact le_of_lt ((hz.trans_le hck).trans (hsmall.trans hquarter))

private lemma pureLeft_innerClock (G : AdditiveLateralGeometry) (upper : Bool)
    {θ₀ α₀ R : ℝ} {q : ℂ} (hθG : G.threshold < θ₀) (hθ3 : 3 ≤ θ₀)
    (hα_tilt : α₀ ≤ G.tilt / 64) (hα_small : α₀ ≤ 1 / 512)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hqR : ‖q‖ < 4 * R) :
    G.threshold < ‖q‖ ∧ 4 * ‖q‖ < 16 * R ∧ q ∈ G.innerRoom upper ‖q‖ (16 * R) ∧
      G.logarithm upper ‖q‖ (16 * R) q = Complex.log q := by
  rcases hq with ⟨hq_re_θ, hq_side⟩
  have hq_re_pos : 0 < q.re := by linarith
  have hq_re_le : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hq_norm_3 : 3 < ‖q‖ := by linarith
  have hq_thresh : G.threshold < ‖q‖ := by linarith
  have h4qR : 4 * ‖q‖ < 16 * R := by linarith
  have h16R_pos : 0 < 16 * R := by linarith
  let u : ℝ := if upper then q.im else -q.im
  have hu_side : -(α₀ * q.re) < u := hq_side
  have hnorm_le_sum : ‖q‖ ≤ q.re + |u| := by
    have hsq : ‖q‖ ^ 2 ≤ (q.re + |u|) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have him_sq : q.im * q.im = |u| ^ 2 := by
        cases upper <;> simp [u, sq_abs] <;> ring
      have hpos_prod : 0 ≤ 2 * q.re * |u| := by positivity
      linarith
    exact (sq_le_sq₀ (norm_nonneg q) (by positivity)).mp hsq
  have hobs : G.obstacle * ‖q‖ - G.tilt * |q.re| < (if upper then q.im else -q.im) := by
    rw [abs_of_pos hq_re_pos]
    change G.obstacle * ‖q‖ - G.tilt * q.re < u
    have hobs_lt : G.obstacle * ‖q‖ < (G.tilt / 4) * ‖q‖ :=
      mul_lt_mul_of_pos_right G.obstacle_small (by positivity)
    have ht_pos : 0 < G.tilt := G.tilt_positive
    have ht_sm : G.tilt < 1 / 8 := G.tilt_small
    by_cases hu0 : 0 ≤ u
    · have hnorm_u : ‖q‖ ≤ q.re + u := by rwa [abs_of_nonneg hu0] at hnorm_le_sum
      nlinarith
    · replace hu0 : u < 0 := lt_of_not_ge hu0
      have habs_u : |u| = -u := abs_of_neg hu0
      have hu_bound : -u < (1 / 512) * q.re := by nlinarith
      have hq_lt_2re : ‖q‖ < 2 * q.re := by linarith
      nlinarith
  have hpoly : q ∈ additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (16 * R) upper :=
    Hilbert16.AdditiveA.mem_additivePolygon_of_obstacle G.factor_large G.slope_large
      h16R_pos (by linarith) hobs
  have hinner : q ∈ G.innerRoom upper ‖q‖ (16 * R) :=
    ⟨hpoly, by linarith, by linarith⟩
  have hlog : G.logarithm upper ‖q‖ (16 * R) q = Complex.log q :=
    Hilbert16.AdditiveA.lateral_logarithm_eq_log G upper hq_thresh h4qR hpoly (Or.inl hq_re_pos)
  exact ⟨hq_thresh, h4qR, hinner, hlog⟩

private lemma pureLeft_in_box
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) {z : ℂ} {w : ComplexSpace a} {u : ℂ}
    (hz : ‖z‖ < 8 * additiveBChargeRadius (additiveBDenominator S))
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hu : u ∈ ball (S.stateCenter : ℂ) (residualStateRadius A)) :
    residualInnerFormalArguments S z (additiveBComplexBounded C w) u ∈
      additiveBFormalBox S (4 * A.formal.profileRadius) (4 * A.formal.ordinaryRadius) := by
  let d := additiveBDenominator S
  let r := additiveBChargeRadius d
  let θ₀ := additiveBChargeTheta0 Pc
  let α₀ := additiveBChargeAngle0 Pc
  let room := additiveBChargeRoom C
    (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
    (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
  have hw' : w ∈ room := hw
  let q : ℂ := (θ₀ + 1 : ℝ)
  let R : ℝ := ‖q‖
  have hθ1 : (1 : ℝ) ≤ θ₀ := one_le_additiveBChargeTheta0 Pc
  have hα : 0 < α₀ := additiveBChargeAngle0_pos Pc
  have hqre : θ₀ < q.re := by
    simp only [q, Complex.ofReal_re]
    linarith
  have hqim : q.im = 0 := by simp [q]
  have hside : -(α₀ * q.re) < (if upper then q.im else -q.im) := by
    rw [hqim]
    have hre : 0 < q.re := by linarith
    have : -(α₀ * q.re) < 0 := by nlinarith
    simpa using this
  have hqpos : 0 < ‖q‖ := by linarith [hqre, hθ1, Complex.re_le_norm q]
  have hV : InnerValid θ₀ α₀ upper d r R q 0 := by
    refine ⟨⟨hqre, hside⟩, ?_, ?_, ?_⟩
    · simpa [R, one_mul] using (mul_lt_mul_of_pos_right one_lt_two hqpos)
    · have hr0 : (0 : ℝ) < r := by
        have hrdef : r = 16 * (d : ℝ) + 32 := rfl
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith
      have hzero : ‖(0 : ℂ)‖ = (0 : ℝ) := norm_zero
      rw [hzero]
      exact mul_pos (by norm_num : (0 : ℝ) < 2) hr0
    · have hd0 : d ≠ 0 := by
        have : 1 ≤ d := additiveBDenominator_pos S
        omega
      unfold R
      rw [norm_zero, zero_pow hd0, zero_mul]
      exact mul_pos (by norm_num : (0 : ℝ) < 128) hqpos
  have hθG : T.geometry.threshold < θ₀ :=
    lt_of_le_of_lt (le_max_right (1 : ℝ) T.geometry.threshold)
      (lt_of_lt_of_le Pc.threshold_large (threshold_le_additiveBChargeTheta0 Pc))
  set R₀ : ℝ := residualOuterModulus θ₀ R
  have hR₀ : R₀ = max (2 * R) (4 * θ₀) := rfl
  have h2le : 2 * R ≤ R₀ := by rw [hR₀]; exact le_max_left _ _
  have h4θle : 4 * θ₀ ≤ R₀ := by rw [hR₀]; exact le_max_right _ _
  have hq2R : ‖q‖ < 2 * R := by simp [R, hqpos]
  have hqR₀ : ‖q‖ < R₀ := by linarith [hq2R, h2le]
  have hqθ : θ₀ < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hthr_q : T.geometry.threshold < ‖q‖ := by linarith [hθG, hqθ]
  have hthr_R : T.geometry.threshold < R₀ / 4 := by linarith [hθG, h4θle]
  have hq4q : ‖q‖ / 4 < ‖q‖ := by linarith [hqpos]
  have hq4R : ‖q‖ / 4 < R₀ / 4 := by linarith [hqR₀]
  have hab : max T.geometry.threshold (‖q‖ / 4) < min ‖q‖ (R₀ / 4) :=
    max_lt (lt_min hthr_q hthr_R) (lt_min hq4q hq4R)
  set q₀ : ℝ := residualInnerModulus T θ₀ q R
  have hq₀eq : q₀ = (max T.geometry.threshold (‖q‖ / 4) + min ‖q‖ (R₀ / 4)) / 2 := rfl
  have h₁ : T.geometry.threshold < q₀ := by
    rw [hq₀eq]; linarith [hab, le_max_left T.geometry.threshold (‖q‖ / 4)]
  have h₂ : ‖q‖ / 4 < q₀ := by
    rw [hq₀eq]; linarith [hab, le_max_right T.geometry.threshold (‖q‖ / 4)]
  have h₃ : q₀ < ‖q‖ := by
    rw [hq₀eq]; linarith [hab, min_le_left ‖q‖ (R₀ / 4)]
  have h₄ : 4 * q₀ < R₀ := by
    rw [hq₀eq]; linarith [hab, min_le_right ‖q‖ (R₀ / 4)]
  have hcase : R₀ ≤ 2 * R ∨ R₀ ≤ 4 * ‖q‖ := by
    rcases le_total (4 * θ₀) (2 * R) with h | h
    · left
      rw [hR₀]
      exact max_le le_rfl h
    · right
      rw [hR₀]
      exact max_le (by linarith [h, hqθ]) (by linarith [hqθ])
  have hadm : ResidualInnerAdmissible T q q₀ R₀ := ⟨h₁, h₂, h₃, h₄⟩
  have hpack := residualInnerPoint_working P hc' hcc Pc C upper R q₀ R₀ q (0 : ℂ) w u hV hw' hadm hcase hu
  exact hpack.2.2.2 z hz

set_option maxHeartbeats 8000000 in
private lemma pureLeft_large
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool)
    {z : ℂ} {y : AdditiveBBoundedPoint S} {u : ℂ} {t : ℝ}
    (hz : ‖z‖ < 8 * additiveBChargeRadius (additiveBDenominator S))
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hu : u ∈ ball (S.stateCenter : ℂ) (residualStateRadius A))
    (ht : 4 * T.geometry.threshold < t) :
    let E := additiveBRoomExponentBound (additiveBRoomData S)
    let ρ := 1 / ((E : ℝ) + 1)
    let q₀ := t * (1 / 4 + ρ / 8)
    let R₀ := (1 + ρ) * t
    T.geometry.threshold < q₀ ∧ 4 * q₀ < R₀ ∧
      additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius upper q₀ R₀
        ((t : ℂ) / 2) (t : ℂ) (residualInnerSlowArguments S (t : ℂ) z y u) ∧
      additiveBFormalArguments T.geometry S upper q₀ R₀
        (residualInnerPoint S (t : ℂ) z y u) =
        residualInnerFormalArguments S z y u := by
  intro E ρ q₀ R₀
  obtain ⟨_hr32, hM256, hK1, hcK, hcsmall, hEb⟩ := pureLeft_core_pack (S := S) hc' hcc
  have hd1 : 1 ≤ additiveBDenominator S := additiveBDenominator_pos S
  set d : ℕ := additiveBDenominator S
  set r : ℝ := additiveBChargeRadius d
  set M : ℝ := (8 * r) ^ d
  have hM1 : (1 : ℝ) ≤ M := by
    have h256 : (256 : ℝ) ≤ M := hM256
    linarith
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    unfold ρ
    have hden : (0 : ℝ) < (E : ℝ) + 1 :=
      add_pos_of_nonneg_of_pos (show (0 : ℝ) ≤ E from Nat.cast_nonneg E) zero_lt_one
    rw [div_le_one hden]
    exact le_add_of_nonneg_left (show (0 : ℝ) ≤ (E : ℝ) from Nat.cast_nonneg E)
  have ht0 : 0 < t := by linarith [T.geometry.threshold_large, ht]
  have hq_half : q₀ < t / 2 := by
    have hcoe : 1 / 4 + ρ / 8 ≤ 3 / 8 := by nlinarith [hρ1]
    have h38 : (3 : ℝ) / 8 < 1 / 2 := by norm_num
    have h1 : q₀ ≤ t * (3 / 8) := by
      unfold q₀
      exact mul_le_mul_of_nonneg_left hcoe ht0.le
    have h2 : t * (3 / 8) < t / 2 := by
      have : t * (3 / 8) < t * (1 / 2) := mul_lt_mul_of_pos_left h38 ht0
      linarith
    linarith
  have h4 : 4 * q₀ < R₀ := by
    have hL : 4 * q₀ = t * (1 + ρ / 2) := by unfold q₀; ring
    have hR : R₀ = t * (1 + ρ) := by unfold R₀; ring
    have hlt : 1 + ρ / 2 < 1 + ρ := by linarith [hρ0]
    rw [hL, hR]
    exact mul_lt_mul_of_pos_left hlt ht0
  have hhalf_two : t / 2 < 2 * q₀ := by
    have hR : 2 * q₀ = t * (1 / 2 + ρ / 4) := by unfold q₀; ring
    have hlt : (1 : ℝ) / 2 < 1 / 2 + ρ / 4 := by linarith [hρ0]
    rw [hR]
    have : t / 2 = t * (1 / 2) := by ring
    rw [this]
    exact mul_lt_mul_of_pos_left hlt ht0
  have htR : t ≤ R₀ := by
    unfold R₀
    nlinarith [hρ0, ht0]
  have hhalfR : t / 2 ≤ R₀ := by linarith [htR, ht0]
  have hthr : T.geometry.threshold < q₀ := by
    have hqt : T.geometry.threshold < t / 4 := by linarith [ht]
    have hqgt : t / 4 < q₀ := by
      unfold q₀
      have : t / 4 = t * (1 / 4) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_left (by linarith [hρ0]) ht0
    linarith
  have hq0 : 0 < q₀ := by linarith [hthr, T.geometry.threshold_large]
  have hR0 : 0 < R₀ := by linarith [h4, hq0]
  let qC : ℂ := t
  have hqC : ‖qC‖ = t := by simp [qC, Complex.norm_real, abs_of_nonneg ht0.le]
  have hqne : qC ≠ 0 := by
    refine norm_pos_iff.1 ?_
    simp [hqC, ht0]
  have htI : t ∈ Icc q₀ R₀ := ⟨le_of_lt (by linarith [hq_half, ht0]), htR⟩
  have hhalfI : t / 2 ∈ Icc q₀ R₀ := ⟨le_of_lt hq_half, hhalfR⟩
  have hrad_t := T.geometry.radial_room upper q₀ R₀ t hthr h4 htI
  have hrad_h := T.geometry.radial_room upper q₀ R₀ (t / 2) hthr h4 hhalfI
  have hclock : ((t / 2 : ℝ) : ℂ) = qC / 2 := by simp [qC, Complex.ofReal_div]
  have hinner : qC / 2 ∈ T.geometry.innerRoom upper q₀ R₀ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hclock]
      exact hrad_h.1
    · rw [norm_div, hqC]
      norm_num
      linarith [hq_half]
    · rw [norm_div, hqC]
      norm_num
      exact hhalf_two
  have hdom : qC ∈ T.geometry.domain upper q₀ R₀ := by
    unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
    exact Or.inl (Or.inl (by simpa [qC] using hrad_t.1))
  set m : ℝ := min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) with hmdef
  have hm_pos : 0 < m := by
    rw [hmdef]
    exact lt_min
      (lt_min (lt_min P.profileRadius_positive A.formal.fastRadius_positive) T.geometry.tilt_positive)
      (mul_pos (div_pos P.ordinaryRadius_positive T.stateRadius_positive) A.formal.fastRadius_positive)
  have hm_P : m ≤ P.profileRadius := by
    rw [hmdef]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hPρ : P.profileRadius < A.formal.profileRadius := by
    linarith only [P.profile_inside, P.profileRadius_positive]
  have hρT : A.formal.profileRadius < T.profileRadius := by
    linarith only [A.formal.profileRoom, A.formal.profileRadius_positive]
  have hPord : P.ordinaryRadius < A.formal.ordinaryRadius := by
    linarith only [P.ordinary_inside, P.ordinaryRadius_positive]
  have hordT : 8 * A.formal.ordinaryRadius < T.parameterRadius :=
    A.formal.ordinaryRoom.trans_le (min_le_left _ _)
  have hstateT : 8 * A.formal.ordinaryRadius < T.stateRadius :=
    A.formal.ordinaryRoom.trans_le (min_le_right _ _)
  have hPT : P.ordinaryRadius < T.parameterRadius := by
    linarith only [P.ordinary_inside, hordT, P.ordinaryRadius_positive]
  rcases hy with ⟨hδ, hχ, -, -, -, hη⟩
  have hχj : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ < 7 / 4 * (c' * m) := fun j =>
    (norm_le_pi_norm y.2.1 j).trans_lt hχ
  have hρ0' : 0 ≤ 7 / 4 * (c' * m) := by
    have hcm : 0 ≤ c' * m := mul_nonneg hc'.le hm_pos.le
    linarith only [hcm]
  have h3 : (1 + ρ) ^ E ≤ 3 := by
    simpa [ρ] using pureLeft_ratio_le E
  have hcore3 : 7 / 4 * (c' * m) * (3 * ((8 * r) ^ d) ^ E) < m := by
    have hmul : 7 / 4 * (c' * m) * (3 * M ^ E) = m * (21 / 4 * (c' * (M ^ E))) := by
      rw [show M = (8 * r) ^ d from rfl]
      ring
    have hck : 21 / 4 * (c' * (M ^ E)) ≤ 21 / 4 * (1 / 4096) := by
      have hcM : c' * (M ^ E) ≤ 1 / 4096 := by
        simpa [d, r, M] using hcK
      exact mul_le_mul_of_nonneg_left hcM (by norm_num)
    have hlt : (21 : ℝ) / 4 * (1 / 4096) < 1 := by norm_num
    calc 7 / 4 * (c' * m) * (3 * M ^ E) = m * (21 / 4 * (c' * (M ^ E))) := hmul
      _ ≤ m * (21 / 4 * (1 / 4096)) := mul_le_mul_of_nonneg_left hck hm_pos.le
      _ < m * 1 := mul_lt_mul_of_pos_left hlt hm_pos
      _ = m := mul_one _
  have hprof_lt : 7 / 4 * (c' * m) * (3 * M ^ E) < A.formal.profileRadius :=
    (hcore3.trans_le hm_P).trans hPρ
  have hzM : ‖z‖ ^ d * R₀ ≤ (M * (1 + ρ)) * ‖qC‖ := by
    have hd0 : d ≠ 0 := by omega
    have hpow : ‖z‖ ^ d < (8 * r) ^ d :=
      pow_lt_pow_left₀ hz (norm_nonneg _) hd0
    have hmul : ‖z‖ ^ d * R₀ < M * R₀ := by
      rw [show M = (8 * r) ^ d from rfl]
      exact mul_lt_mul_of_pos_right hpow hR0
    have hR : M * R₀ = (M * (1 + ρ)) * t := by
      unfold R₀
      ring
    rw [hqC]
    exact hmul.le.trans_eq hR
  have hscale : ∀ i : Fin (S.slow.count + 1),
      ‖residualInnerAmplitudes S qC z y (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1)‖ <
        A.formal.profileRadius := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      have hwj : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        unfold additiveSlowWeight
        rw [Fin.append_left]
      have hamp : residualInnerAmplitudes S qC z y
          (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
          y.2.1 j * (if S.slow.exponent j < 0 then
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
          else z ^ residualPositivePower S j *
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log qC)) := by
        unfold residualInnerAmplitudes
        rw [Fin.append_left, Fin.append_left]
      rw [hamp, hwj]
      rcases lt_or_ge (S.slow.exponent j) 0 with he | he
      · have hF : ¬ (0 < S.slow.exponent j) := not_lt.2 he.le
        rw [if_pos he, if_neg hF, mul_one, norm_mul, pureLeft_normExp (w := (2 : ℂ)) (by norm_num)]
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2]
        have hE2 : (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ M ^ E := by
          have h1 : (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤ (2 : ℝ) ^ (E : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith only [neg_le_abs ((S.slow.exponent j : ℚ) : ℝ), hEb j])
          rw [Real.rpow_natCast] at h1
          have h2' : (2 : ℝ) ^ E ≤ M ^ E :=
            pow_le_pow_left₀ (by norm_num) (by linarith only [hM256]) E
          exact h1.trans h2'
        have hχK : ‖y.2.1 j‖ * (2 : ℝ) ^ (-((S.slow.exponent j : ℚ) : ℝ)) ≤
            7 / 4 * (c' * m) * (M ^ E) :=
          mul_le_mul (hχj j).le hE2 (by positivity) hρ0'
        have h3K : 7 / 4 * (c' * m) * (M ^ E) ≤ 7 / 4 * (c' * m) * (3 * M ^ E) := by
          refine mul_le_mul_of_nonneg_left ?_ hρ0'
          have hM0 : 0 ≤ M ^ E := by positivity
          nlinarith
        exact lt_of_le_of_lt (hχK.trans h3K) hprof_lt
      · have hnn : ¬ (S.slow.exponent j < 0) := not_lt.2 he
        have he' : (0 : ℝ) ≤ ((S.slow.exponent j : ℚ) : ℝ) := Rat.cast_nonneg.2 he
        have hF : (if 0 < S.slow.exponent j then
              ((Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) : ℝ) : ℂ) else 1) =
            ((Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) : ℝ) : ℂ) := by
          rcases he.eq_or_lt with h0 | hpos
          · rw [← h0]
            simp
          · rw [if_pos hpos]
        set Aq := z ^ residualPositivePower S j *
          Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log qC) with hAq
        have hFnn : (0 : ℝ) ≤ Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) :=
          Real.rpow_nonneg hR0.le _
        rw [if_neg hnn, hF, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hFnn]
        have hslot := pureLeft_slot (z := z) (q := qC) (N := residualPositivePower S j) (d := d)
          (R := R₀) (M := M * (1 + ρ)) (e := S.slow.exponent j) hqne hR0 he'
          (by simpa [d] using pureLeft_power_cast S j he) hzM
        have hMe : (M * (1 + ρ)) ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ 3 * M ^ E := by
          have hsplit : (M * (1 + ρ)) ^ ((S.slow.exponent j : ℚ) : ℝ) =
              M ^ ((S.slow.exponent j : ℚ) : ℝ) * (1 + ρ) ^ ((S.slow.exponent j : ℚ) : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
          have hEj : ((S.slow.exponent j : ℚ) : ℝ) ≤ (E : ℝ) := (le_abs_self _).trans (hEb j)
          have hMle : M ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ M ^ (E : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hM1 hEj
          have hρle : (1 + ρ) ^ ((S.slow.exponent j : ℚ) : ℝ) ≤ (1 + ρ) ^ (E : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hρ0]) hEj
          have hρE : (1 + ρ) ^ (E : ℝ) ≤ 3 := by
            rw [Real.rpow_natCast]
            exact h3
          have hMnat : M ^ (E : ℝ) = M ^ E := Real.rpow_natCast _ _
          rw [hsplit]
          calc M ^ ((S.slow.exponent j : ℚ) : ℝ) * (1 + ρ) ^ ((S.slow.exponent j : ℚ) : ℝ)
              ≤ M ^ (E : ℝ) * (1 + ρ) ^ (E : ℝ) :=
                mul_le_mul hMle hρle (by positivity) (by positivity)
            _ ≤ M ^ E * 3 := by
                rw [hMnat]
                exact mul_le_mul_of_nonneg_left hρE (by positivity)
            _ = 3 * M ^ E := by ring
        have hprod : ‖Aq‖ * Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ) ≤ 3 * M ^ E :=
          hslot.trans hMe
        have hmul : ‖y.2.1 j‖ * (‖Aq‖ * Real.rpow R₀ ((S.slow.exponent j : ℚ) : ℝ)) ≤
            7 / 4 * (c' * m) * (3 * M ^ E) :=
          mul_le_mul (hχj j).le hprod (by positivity) hρ0'
        rw [mul_assoc]
        exact lt_of_le_of_lt hmul hprof_lt
    | right k =>
      obtain rfl : k = 0 := Subsingleton.elim _ _
      have hw_last : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
        unfold additiveSlowWeight
        rw [Fin.append_right]
      have hamp : residualInnerAmplitudes S qC z y
          (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count 0)) = 2 * y.1 := by
        unfold residualInnerAmplitudes
        rw [Fin.append_left, Fin.append_right]
      rw [hamp, hw_last, if_neg (by norm_num), mul_one, norm_mul]
      have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2n]
      have h1 : 2 * ‖y.1‖ < 2 * (7 / 4 * (c' * m)) :=
        mul_lt_mul_of_pos_left hδ (by norm_num)
      have h2eq : 2 * (7 / 4 * (c' * m)) = (7 / 2) * c' * m := by ring
      have h3b : (7 / 2) * c' * m ≤ (7 / 2) * (1 / 4096) * m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcsmall (by norm_num)) hm_pos.le
      have h4lt : (7 / 2) * (1 / 4096) * m < m := by
        have hnum : (7 : ℝ) / 2 * (1 / 4096) < 1 := by norm_num
        calc (7 / 2) * (1 / 4096) * m < 1 * m := mul_lt_mul_of_pos_right hnum hm_pos
          _ = m := one_mul _
      have hδm : 2 * ‖y.1‖ < m := by linarith only [h1, h2eq, h3b, h4lt]
      exact hδm.trans_le (hm_P.trans hPρ.le)
  have hprof : ‖(fun i : Fin (S.slow.count + 1) =>
      residualInnerAmplitudes S qC z y (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1))‖ <
        A.formal.profileRadius :=
    (pi_norm_lt_iff A.formal.profileRadius_positive).2 hscale
  have hprofT : ‖(fun i : Fin (S.slow.count + 1) =>
      residualInnerAmplitudes S qC z y (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1))‖ <
        T.profileRadius := hprof.trans hρT
  have hpar_eq : (fun i : Fin S.ordinaryDimension =>
      residualInnerAmplitudes S qC z y (Fin.natAdd (S.slow.count + 1) i)) = y.2.2.2.2.2 := by
    funext i
    unfold residualInnerAmplitudes
    rw [Fin.append_right]
  have h74 : 7 / 4 * c' ≤ 1 := by linarith only [hcsmall]
  have hηle : 7 / 4 * (c' * P.ordinaryRadius) ≤ P.ordinaryRadius := by
    calc 7 / 4 * (c' * P.ordinaryRadius) = (7 / 4 * c') * P.ordinaryRadius := by ring
      _ ≤ 1 * P.ordinaryRadius := mul_le_mul_of_nonneg_right h74 P.ordinaryRadius_positive.le
      _ = P.ordinaryRadius := one_mul _
  have hηT : ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ < T.parameterRadius :=
    (hη.trans_le hηle).trans hPT
  have hηF : ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ < A.formal.ordinaryRadius :=
    (hη.trans_le hηle).trans hPord
  have hbox_amp : residualInnerAmplitudes S qC z y ∈ radialProfileBox S.slow
      (complexify S.parameterCenter) T.profileRadius T.parameterRadius R₀ := by
    unfold radialProfileBox
    rw [mem_setOf_eq]
    refine ⟨hprofT, ?_⟩
    rw [hpar_eq]
    exact hηT
  have hu_norm : ‖u - (S.stateCenter : ℂ)‖ < A.formal.ordinaryRadius / 2 := by
    rw [mem_ball, dist_eq_norm, residualStateRadius] at hu
    exact hu
  have huT : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
    linarith only [hu_norm, hstateT, A.formal.ordinaryRadius_positive]
  have hmem : residualInnerPoint S qC z y u ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper q₀ R₀ := by
    unfold additiveBParameterDomain residualInnerPoint
    rw [mem_setOf_eq]
    exact ⟨hinner, hdom, hbox_amp, huT⟩
  have hdec : additiveBSlowPoint S (qC / 2) qC (residualInnerSlowArguments S qC z y u) =
      residualInnerPoint S qC z y u :=
    pureLeft_decode S qC z y u
  have hscale_args : (fun i : Fin (S.slow.count + 1) =>
      residualInnerSlowArguments S qC z y u (Fin.castAdd (1 + S.ordinaryDimension) i) *
        (if 0 < additiveSlowWeight S.slow i then
          (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1)) =
      (fun i : Fin (S.slow.count + 1) =>
        residualInnerAmplitudes S qC z y (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ)) : ℝ) : ℂ) else 1)) := by
    funext i
    congr 1
    unfold residualInnerSlowArguments
    rw [Fin.append_left]
  have hord_comp : ∀ i : Fin (1 + S.ordinaryDimension),
      ‖(Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2) i - (additiveBSlowCenter S) i‖ <
        A.formal.ordinaryRadius := by
    intro i
    induction i using Fin.addCases with
    | left k =>
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rw [Fin.append_left, additiveBSlowCenter, Fin.append_left]
      exact hu_norm.trans (half_lt_self A.formal.ordinaryRadius_positive)
    | right j =>
      rw [Fin.append_right, additiveBSlowCenter, Fin.append_right]
      exact (norm_le_pi_norm (y.2.2.2.2.2 - complexify S.parameterCenter) j).trans_lt hηF
  have hord_norm : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      residualInnerSlowArguments S qC z y u (Fin.natAdd (S.slow.count + 1) i) -
        additiveBSlowCenter S i)‖ < A.formal.ordinaryRadius := by
    have hfun : (fun i : Fin (1 + S.ordinaryDimension) =>
        residualInnerSlowArguments S qC z y u (Fin.natAdd (S.slow.count + 1) i) -
          additiveBSlowCenter S i) =
        (fun i => (Fin.append (fun _ : Fin 1 => u) y.2.2.2.2.2) i - additiveBSlowCenter S i) := by
      funext i
      unfold residualInnerSlowArguments
      rw [Fin.append_right]
    rw [hfun]
    exact (pi_norm_lt_iff A.formal.ordinaryRadius_positive).2 hord_comp
  have hbox_args : residualInnerSlowArguments S qC z y u ∈ radialProfileBox S.slow
      (additiveBSlowCenter S) A.formal.profileRadius A.formal.ordinaryRadius R₀ := by
    unfold radialProfileBox
    rw [mem_setOf_eq, hscale_args]
    exact ⟨hprof, hord_norm⟩
  have hpad : Metric.ball qC (T.geometry.padding / 2 * ‖qC‖) ⊆
      additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle T.geometry.tilt
        q₀ R₀ upper := by
    have hp : 0 ≤ T.geometry.padding := T.geometry.padding_positive.le
    have hsub : ball qC (T.geometry.padding / 2 * ‖qC‖) ⊆
        ball qC (T.geometry.padding * ‖qC‖) :=
      ball_subset_ball (by nlinarith [half_le_self hp, norm_nonneg qC])
    have hball : ball qC (T.geometry.padding * ‖qC‖) ⊆
        additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle T.geometry.tilt
          q₀ R₀ upper := by
      simpa [qC, hqC, abs_of_nonneg ht0.le] using hrad_t.2
    exact hsub.trans hball
  have hwork : additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius upper
      q₀ R₀ (qC / 2) qC (residualInnerSlowArguments S qC z y u) := by
    unfold additiveBSlowWorkingPoint
    refine ⟨?_, hbox_args, hpad⟩
    rw [hdec]
    exact hmem
  have hL : T.geometry.logarithm upper q₀ R₀ qC = Complex.log qC := by
    have hrad := T.geometry.radial_logarithm upper q₀ R₀ t hthr h4 htI
    simpa [qC] using hrad.trans (Complex.ofReal_log (x := t) ht0.le)
  have hLh : T.geometry.logarithm upper q₀ R₀ (qC / 2) = Complex.log (qC / 2) := by
    have hrad := T.geometry.radial_logarithm upper q₀ R₀ (t / 2) hthr h4 hhalfI
    have ht2 : 0 ≤ t / 2 := by linarith
    rw [← hclock]
    exact hrad.trans (Complex.ofReal_log (x := t / 2) ht2)
  have hl2 : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    have h := Complex.ofReal_log (x := 2) (by norm_num)
    rw [Complex.ofReal_ofNat] at h
    exact h.symm
  have hlog2 : Complex.log (qC / 2) = Complex.log qC - Complex.log 2 := by
    have h : qC / 2 = (((2 : ℝ)⁻¹ : ℝ) : ℂ) * qC := by
      push_cast
      ring
    rw [h, Complex.log_ofReal_mul (by norm_num) hqne, Real.log_inv, Complex.ofReal_neg, hl2]
    ring
  have hformal : additiveBFormalArguments T.geometry S upper q₀ R₀ (residualInnerPoint S qC z y u) =
      residualInnerFormalArguments S z y u := by
    have hprof_eq : lateralSlowProfiles T.geometry S.slow upper q₀ R₀
        (qC / 2, qC, residualInnerAmplitudes S qC z y) =
        Fin.append (fun j : Fin S.slow.count => y.2.1 j *
          (if S.slow.exponent j < 0 then 1 else z ^ residualPositivePower S j))
          (fun _ : Fin 1 => y.1) := by
      funext i
      induction i using Fin.addCases with
      | left j =>
        have hamp : residualInnerAmplitudes S qC z y
            (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
            y.2.1 j * (if S.slow.exponent j < 0 then
              Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
            else z ^ residualPositivePower S j *
              Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log qC)) := by
          unfold residualInnerAmplitudes
          rw [Fin.append_left, Fin.append_left]
        have hwj : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
          unfold additiveSlowWeight
          rw [Fin.append_left]
        simp only [lateralSlowProfiles, Fin.append_left]
        rw [hamp, hwj, hL, hLh, hlog2]
        by_cases he : S.slow.exponent j < 0
        · have hn : ¬ (0 < S.slow.exponent j) := not_lt.2 he.le
          simp only [he, hn, ↓reduceIte]
          have h2 : Complex.log qC - (Complex.log qC - Complex.log 2) = Complex.log 2 := by ring
          rw [h2, mul_assoc, pureLeft_expCancel, mul_one]
        · have hn0 : 0 ≤ S.slow.exponent j := not_lt.1 he
          simp only [he, ↓reduceIte]
          rcases hn0.lt_or_eq with hpos | h0
          · simp only [hpos, ↓reduceIte]
            linear_combination (y.2.1 j * z ^ residualPositivePower S j) *
              pureLeft_expCancel (S.slow.exponent j) (Complex.log qC)
          · rw [← h0]
            simp
      | right k =>
        obtain rfl : k = 0 := Subsingleton.elim _ _
        have hamp : residualInnerAmplitudes S qC z y
            (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count 0)) = 2 * y.1 := by
          unfold residualInnerAmplitudes
          rw [Fin.append_left, Fin.append_right]
        have hw_last : additiveSlowWeight S.slow (Fin.natAdd S.slow.count 0) = -1 := by
          unfold additiveSlowWeight
          rw [Fin.append_right]
        simp only [lateralSlowProfiles, Fin.append_right]
        rw [hamp, hw_last, hL, hLh, hlog2]
        have hn : ¬ (0 < (-1 : ℚ)) := by norm_num
        simp only [hn, ↓reduceIte]
        have h2 : Complex.log qC - (Complex.log qC - Complex.log 2) = Complex.log 2 := by ring
        rw [h2]
        push_cast
        rw [neg_one_mul, Complex.exp_neg, Complex.exp_log (show (2 : ℂ) ≠ 0 by norm_num)]
        ring
    simp only [additiveBFormalArguments, residualInnerFormalArguments, residualInnerPoint]
    rw [hprof_eq, hpar_eq]
  exact ⟨hthr, h4, hwork, hformal⟩

private lemma pureLeft_fast_bounds
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' : ℝ}
    (hc' : 0 < c') (hcsmall : c' ≤ 1 / 4096)
    {y : AdditiveBBoundedPoint S}
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) :
    ‖y.2.2.1‖ < 7 / 4 * c' * (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ∧
      ‖y.2.2.1‖ < A.formal.fastRadius ∧ ‖y.2.2.1‖ < T.fastRadius := by
  obtain ⟨-, -, he, -, -, -⟩ := hy
  set m : ℝ := min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
    (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)
  have hm4 : m ≤ P.ordinaryRadius / T.stateRadius * A.formal.fastRadius := min_le_right _ _
  have hmAf : m ≤ A.formal.fastRadius :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have he1 : ‖y.2.2.1‖ < 7 / 4 * (c' * m) := by simpa [m] using he
  have hcoe : 7 / 4 * c' < 1 := by
    have hle : 7 / 4 * c' ≤ 7 / 4 * (1 / 4096) :=
      mul_le_mul_of_nonneg_left hcsmall (by norm_num)
    have hlt : (7 : ℝ) / 4 * ((1 : ℝ) / 4096) < 1 := by norm_num
    exact hle.trans_lt hlt
  have he4 : ‖y.2.2.1‖ < 7 / 4 * c' *
      (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) := by
    have hle : 7 / 4 * (c' * m) ≤
        7 / 4 * c' * (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) := by
      calc 7 / 4 * (c' * m) = (7 / 4 * c') * m := by ring
        _ ≤ (7 / 4 * c') * (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) :=
          mul_le_mul_of_nonneg_left hm4 (by linarith [hcoe])
        _ = 7 / 4 * c' * (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) := by ring
    exact he1.trans_le hle
  have heAf : ‖y.2.2.1‖ < A.formal.fastRadius := by
    have hle : 7 / 4 * (c' * m) ≤ (7 / 4 * c') * A.formal.fastRadius := by
      calc 7 / 4 * (c' * m) = (7 / 4 * c') * m := by ring
        _ ≤ (7 / 4 * c') * A.formal.fastRadius :=
          mul_le_mul_of_nonneg_left hmAf (by linarith [hcoe])
    have hlt : (7 / 4 * c') * A.formal.fastRadius < A.formal.fastRadius := by
      calc (7 / 4 * c') * A.formal.fastRadius < 1 * A.formal.fastRadius :=
          mul_lt_mul_of_pos_right hcoe A.formal.fastRadius_positive
        _ = A.formal.fastRadius := one_mul _
    exact (he1.trans_le hle).trans hlt
  have heT : ‖y.2.2.1‖ < T.fastRadius := by
    have hAfT : A.formal.fastRadius < T.fastRadius := by
      linarith [A.formal.fastRoom, A.formal.fastRadius_positive]
    exact heAf.trans hAfT
  exact ⟨he4, heAf, heT⟩

private lemma pureLeft_partial_one
    {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (c : AdditiveBFormalArray S) (e : AdditiveBSlowEntry S)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S) :
    additiveBSlowPartial T c e 1 upper q R x =
      additiveBFormalEntry c e 0 (additiveBFormalArguments T.geometry S upper q R x) := by
  unfold additiveBSlowPartial
  rw [Finset.sum_range_one]
  simp [pow_zero]

private lemma pureLeft_formal_zero
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    (A : AdditiveBSlowCoefficientLibrary T) {X : AdditiveBSlowArguments S}
    (hX : X ∈ additiveBFormalBox S (4 * A.formal.profileRadius) (4 * A.formal.ordinaryRadius)) :
    A.formal.formalTail true (.right (0 : Fin S.right.count → ℕ)) 0 0 (X, 0) = 0 := by
  let z0 : ComplexSpace S.left.count := 0
  have hz0 : ‖z0‖ < A.formal.fastRadius := by
    unfold z0
    rw [norm_zero]
    exact A.formal.fastRadius_positive
  have hsum := A.formal.formal_tail_sum true (.right (0 : Fin S.right.count → ℕ)) 0 0 X z0 hX hz0
  have hfun : (fun ν : Fin S.left.count → ℕ =>
      additiveBFormalEntry A.formal.coefficient
        ⟨true, AdditiveBTailRequest.index (.right (0 : Fin S.right.count → ℕ)) ν, 0⟩ 0 X *
          fastMonomial z0 ν) = 0 := by
    funext ν
    by_cases hν : ν = 0
    · subst hν
      rw [additiveBFormalEntry, iteratedDeriv_zero]
      have him : additiveImbalance S (AdditiveBTailRequest.index
          (.right (0 : Fin S.right.count → ℕ)) (0 : Fin S.left.count → ℕ)) = 0 := by
        simpa [AdditiveBTailRequest.index] using pureLeft_imbalance_zero S
      rw [A.formal.transform_support _ 0 _ him, zero_mul]
      simp
    · rw [pureLeft_fastMonomial_zero, if_neg hν, mul_zero]
      simp
  have hzero : HasSum (fun ν : Fin S.left.count → ℕ =>
      additiveBFormalEntry A.formal.coefficient
        ⟨true, AdditiveBTailRequest.index (.right (0 : Fin S.right.count → ℕ)) ν, 0⟩ 0 X *
          fastMonomial z0 ν) (0 : ℂ) := by
    rw [hfun]
    exact hasSum_zero
  exact hsum.unique hzero

private lemma pureLeft_formal_diff
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    (A : AdditiveBSlowCoefficientLibrary T) {X : AdditiveBSlowArguments S}
    (hX : X ∈ additiveBFormalBox S (4 * A.formal.profileRadius) (4 * A.formal.ordinaryRadius)) :
    DifferentiableOn ℂ (fun E : ComplexSpace S.left.count =>
      A.formal.formalTail true (.right (0 : Fin S.right.count → ℕ)) 0 0 (X, E))
      (ball (0 : ComplexSpace S.left.count) A.formal.fastRadius) := by
  intro E hE
  have hEn : ‖E‖ < A.formal.fastRadius := by simpa [mem_ball, dist_zero_right] using hE
  have hjoint := A.formal.formal_tail_analytic true (.right (0 : Fin S.right.count → ℕ)) 0 0
    (X, E) ⟨hX, hEn⟩
  have hpair : AnalyticAt ℂ (fun E' : ComplexSpace S.left.count => (X, E')) E :=
    analyticAt_const.prod analyticAt_id
  exact (hjoint.comp hpair).differentiableAt.differentiableWithinAt

set_option maxHeartbeats 8000000 in
private lemma pureLeft_actual
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ)
    (hV : InnerValid (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper
      (additiveBDenominator S) (additiveBChargeRadius (additiveBDenominator S)) R q z)
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hu : u ∈ ball (S.stateCenter : ℂ) (residualStateRadius A)) :
    ‖residualInnerEntry T (additiveBChargeTheta0 Pc) true 0 upper R q z
      (additiveBComplexBounded C w) u‖ ≤ residualStateRadius A / 8 := by
  set θ₀ : ℝ := additiveBChargeTheta0 Pc
  have hqin := hV.1
  have hq2R := hV.2.1
  obtain ⟨hqre, -⟩ := hqin
  have hθ1 : (1 : ℝ) ≤ θ₀ := one_le_additiveBChargeTheta0 Pc
  have hqpos : 0 < ‖q‖ := by linarith [hqre, hθ1, Complex.re_le_norm q]
  have hqθ : θ₀ < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hθG : T.geometry.threshold < θ₀ :=
    lt_of_le_of_lt (le_max_right (1 : ℝ) T.geometry.threshold)
      (lt_of_lt_of_le Pc.threshold_large (threshold_le_additiveBChargeTheta0 Pc))
  set R₀ : ℝ := residualOuterModulus θ₀ R
  have hR₀ : R₀ = max (2 * R) (4 * θ₀) := rfl
  have h2le : 2 * R ≤ R₀ := by rw [hR₀]; exact le_max_left _ _
  have h4θle : 4 * θ₀ ≤ R₀ := by rw [hR₀]; exact le_max_right _ _
  have hqR₀ : ‖q‖ < R₀ := by linarith [hq2R, h2le]
  have hthr_q : T.geometry.threshold < ‖q‖ := by linarith [hθG, hqθ]
  have hthr_R : T.geometry.threshold < R₀ / 4 := by linarith [hθG, h4θle]
  have hq4q : ‖q‖ / 4 < ‖q‖ := by linarith [hqpos]
  have hq4R : ‖q‖ / 4 < R₀ / 4 := by linarith [hqR₀]
  have hab : max T.geometry.threshold (‖q‖ / 4) < min ‖q‖ (R₀ / 4) :=
    max_lt (lt_min hthr_q hthr_R) (lt_min hq4q hq4R)
  set q₀ : ℝ := residualInnerModulus T θ₀ q R
  have hq₀eq : q₀ = (max T.geometry.threshold (‖q‖ / 4) + min ‖q‖ (R₀ / 4)) / 2 := rfl
  have h₁ : T.geometry.threshold < q₀ := by
    rw [hq₀eq]; linarith [hab, le_max_left T.geometry.threshold (‖q‖ / 4)]
  have h₂ : ‖q‖ / 4 < q₀ := by
    rw [hq₀eq]; linarith [hab, le_max_right T.geometry.threshold (‖q‖ / 4)]
  have h₃ : q₀ < ‖q‖ := by
    rw [hq₀eq]; linarith [hab, min_le_left ‖q‖ (R₀ / 4)]
  have h₄ : 4 * q₀ < R₀ := by
    rw [hq₀eq]; linarith [hab, min_le_right ‖q‖ (R₀ / 4)]
  have hcase : R₀ ≤ 2 * R ∨ R₀ ≤ 4 * ‖q‖ := by
    rcases le_total (4 * θ₀) (2 * R) with h | h
    · left
      rw [hR₀]
      exact max_le le_rfl h
    · right
      rw [hR₀]
      exact max_le (by linarith [h, hqθ]) (by linarith [hqθ])
  have hadm : ResidualInnerAdmissible T q q₀ R₀ := ⟨h₁, h₂, h₃, h₄⟩
  have hpack := residualInnerPoint_working P hc' hcc Pc C upper R q₀ R₀ q z w u hV hw hadm hcase hu
  set y := additiveBComplexBounded C w
  set x := residualInnerPoint S q z y u
  have hdom : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q₀ R₀ := by
    have hdom' := hpack.2.1.1
    rw [hpack.1] at hdom'
    exact hdom'
  have hcsmall : c' ≤ 1 / 4096 := (pureLeft_core_pack (S := S) hc' hcc).2.2.2.2.1
  have hyb : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) := by
    simpa [additiveBChargeRoom, y] using hw
  obtain ⟨he4, -, heT⟩ := pureLeft_fast_bounds P hc' hcsmall hyb
  have hzero := pureLeft_rightTail_zero T upper q₀ R₀ x h₁ h₄ hdom
  have hdiff := pureLeft_tail_diff T upper q₀ R₀ x h₁ h₄ hdom
  have hball : ∀ v : ComplexSpace S.left.count, ‖v‖ < T.fastRadius →
      ‖T.rightTail true 0 upper q₀ R₀ x v‖ ≤ T.stateRadius / 8 :=
    fun v hv => (T.pure_left_small upper q₀ R₀ x v h₁ h₄ hdom hv).1
  have hsch := pureLeft_schwarz T.fastRadius_positive
    (fun E : ComplexSpace S.left.count => T.rightTail true 0 upper q₀ R₀ x E)
    hdiff hzero hball heT
  have hent : residualInnerEntry T θ₀ true 0 upper R q z y u =
      T.rightTail true 0 upper q₀ R₀ x y.2.2.1 := by
    simp [residualInnerEntry, residualInnerModulus, residualOuterModulus, x, y, q₀, R₀, θ₀]
  rw [hent, residualStateRadius]
  have hdiv : (A.formal.ordinaryRadius / 2) / 8 = A.formal.ordinaryRadius / 16 := by ring
  rw [hdiv]
  exact pureLeft_fast_le hc' hcsmall A.formal.fastRadius_positive A.formal.fastRoom
    T.stateRadius_positive P.ordinaryRadius_positive A.formal.ordinaryRadius_positive
    P.ordinary_inside (norm_nonneg _) he4 hsch

set_option maxHeartbeats 8000000 in
private lemma pureLeft_passage_all
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) (q Q : ℂ)
    (hwide : (q, Q) ∈ additiveWideClockRoom (additiveBChargeTheta0 Pc)
      (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper)
    (hQ : 0 < ‖Q‖)
    (w : ComplexSpace a)
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (R : ℝ) (hRu : R ≤ 4 * 2 * ‖Q‖) (hqR : ‖q‖ < 2 * R) :
    T.geometry.threshold < ‖q‖ ∧ 4 * ‖q‖ < 16 * R ∧
      ‖(additiveBComplexBounded C w).2.2.1‖ < T.fastRadius ∧
      ∀ v : ℂ, ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius →
        passagePointB S q Q q (additiveBComplexBounded C w) v ∈
            additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
              upper ‖q‖ (16 * R) ∧
          ‖T.rightTail true 0 upper ‖q‖ (16 * R)
              (passagePointB S q Q q (additiveBComplexBounded C w) v)
              (additiveBComplexBounded C w).2.2.1‖ ≤ residualStateRadius A / 16 := by
  set θ₀ : ℝ := additiveBChargeTheta0 Pc
  set α₀ : ℝ := additiveBChargeAngle0 Pc
  set y := additiveBComplexBounded C w
  obtain ⟨hr32, -, -, hcK, hcsmall, hEb⟩ := pureLeft_core_pack (S := S) hc' hcc
  set d : ℕ := additiveBDenominator S
  set r : ℝ := additiveBChargeRadius d
  set E : ℕ := additiveBRoomExponentBound (additiveBRoomData S)
  set M : ℝ := (8 * r) ^ d
  set Kpow : ℝ := M ^ E
  have hcK' : c' * Kpow ≤ 1 / 4096 := by simpa [d, r, M, Kpow, E] using hcK
  have hKpos : 0 < Kpow := by linarith [show (1 : ℝ) ≤ Kpow by simpa [d, r, M, Kpow, E] using
    (pureLeft_core_pack (S := S) hc' hcc).2.2.1]
  set m : ℝ := min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
    (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)
  have hm_pos : 0 < m := by
    unfold m
    exact lt_min
      (lt_min (lt_min P.profileRadius_positive A.formal.fastRadius_positive) T.geometry.tilt_positive)
      (mul_pos (div_pos P.ordinaryRadius_positive T.stateRadius_positive) A.formal.fastRadius_positive)
  have hm_P : m ≤ P.profileRadius :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hPT : P.profileRadius < T.profileRadius := by
    linarith [P.profile_inside, A.formal.profileRoom, P.profileRadius_positive,
      A.formal.profileRadius_positive]
  have hcoe : 7 / 4 * c' < 1 := by
    have hle : 7 / 4 * c' ≤ 7 / 4 * (1 / 4096) :=
      mul_le_mul_of_nonneg_left hcsmall (by norm_num)
    exact hle.trans_lt (by norm_num)
  have hsmall_amp : 7 / 4 * (c' * m) < m := by
    calc 7 / 4 * (c' * m) = (7 / 4 * c') * m := by ring
      _ < 1 * m := mul_lt_mul_of_pos_right hcoe hm_pos
      _ = m := one_mul _
  have hcore : 7 / 4 * (c' * m) * Kpow < m := by
    have hmul : 7 / 4 * (c' * m) * Kpow = m * (7 / 4 * (c' * Kpow)) := by ring
    rw [hmul]
    have hck : 7 / 4 * (c' * Kpow) ≤ 7 / 4 * (1 / 4096) :=
      mul_le_mul_of_nonneg_left hcK' (by norm_num)
    have hlt : (7 : ℝ) / 4 * (1 / 4096) < 1 := by norm_num
    calc m * (7 / 4 * (c' * Kpow)) ≤ m * (7 / 4 * (1 / 4096)) :=
          mul_le_mul_of_nonneg_left hck hm_pos.le
      _ < m * 1 := mul_lt_mul_of_pos_left hlt hm_pos
      _ = m := mul_one _
  have hyb : y ∈ additiveBBoundedBox S (7 / 4 * (c' * m)) (7 / 4 * (c' * P.ordinaryRadius))
      (7 / 4 * (c' * P.ordinaryRadius)) := by
    simpa [additiveBChargeRoom, y, m] using hw
  obtain ⟨hδ, hχ, -, -, -, hη⟩ := hyb
  have hχj : ∀ j : Fin S.slow.count, ‖y.2.1 j‖ < 7 / 4 * (c' * m) :=
    fun j => (norm_le_pi_norm y.2.1 j).trans_lt hχ
  have hθ3 : (3 : ℝ) ≤ θ₀ := by unfold θ₀; exact le_max_left _ _
  have hθG : T.geometry.threshold < θ₀ :=
    lt_of_le_of_lt (le_max_right (1 : ℝ) T.geometry.threshold)
      (lt_of_lt_of_le Pc.threshold_large (threshold_le_additiveBChargeTheta0 Pc))
  have hα_tilt : α₀ ≤ T.geometry.tilt / 64 := by
    unfold α₀
    calc min (Pc.angle / 2) (1 / 1024) ≤ Pc.angle / 2 := min_le_left _ _
      _ ≤ Pc.angle := half_le_self Pc.angle_positive.le
      _ ≤ T.geometry.tilt / 64 := Pc.angle_small
  have hα_small : α₀ ≤ 1 / 512 := by
    have h : α₀ ≤ 1 / 1024 := by unfold α₀; exact min_le_right _ _
    linarith
  have hq_in : q ∈ additiveInnerRoom θ₀ α₀ upper := ⟨hwide.1, hwide.2.2.2.1⟩
  have hq4R : ‖q‖ < 4 * R := by
    have hnn : (0 : ℝ) ≤ ‖q‖ := norm_nonneg q
    linarith
  obtain ⟨hthr, h4q, hinner, -⟩ :=
    pureLeft_innerClock T.geometry upper hθG hθ3 hα_tilt hα_small hq_in hq4R
  obtain ⟨he4, -, heT⟩ := pureLeft_fast_bounds P hc' hcsmall (by simpa [additiveBChargeRoom] using hw)
  have hR8 : R ≤ 8 * ‖Q‖ := by nlinarith
  have h16 : 0 < 16 * R := by
    have hqpos : 0 < ‖q‖ := by linarith [hwide.1, hθ3, Complex.re_le_norm q]
    linarith
  have hdiv_le : 16 * R / ‖Q‖ ≤ 128 := (div_le_iff₀ hQ).2 (by nlinarith)
  have hQne : Q ≠ 0 := norm_pos_iff.mp hQ
  have hordT : P.ordinaryRadius < T.parameterRadius := by
    have h8 : 8 * A.formal.ordinaryRadius < T.parameterRadius :=
      A.formal.ordinaryRoom.trans_le (min_le_left _ _)
    linarith [P.ordinary_inside, h8, P.ordinaryRadius_positive]
  have hord_lt : 7 / 4 * (c' * P.ordinaryRadius) < T.parameterRadius := by
    calc 7 / 4 * (c' * P.ordinaryRadius) = (7 / 4 * c') * P.ordinaryRadius := by ring
      _ < 1 * P.ordinaryRadius := mul_lt_mul_of_pos_right hcoe P.ordinaryRadius_positive
      _ = P.ordinaryRadius := one_mul _
      _ < T.parameterRadius := hordT
  have hd1 : 1 ≤ d := additiveBDenominator_pos S
  have h128K : ∀ {e : ℝ}, 0 ≤ e → e ≤ (E : ℝ) → (128 : ℝ) ^ e ≤ Kpow := by
    intro e he0 heE
    have h1 : (128 : ℝ) ^ e ≤ (128 : ℝ) ^ (E : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) heE
    have h2 : (128 : ℝ) ^ (E : ℝ) = (128 : ℝ) ^ E := Real.rpow_natCast 128 E
    have h3 : (128 : ℝ) ^ E ≤ (8 * r) ^ E :=
      pow_le_pow_left₀ (by norm_num) (by linarith [hr32]) E
    have h4 : (8 * r) ^ E ≤ Kpow := by
      have hle : E ≤ d * E := Nat.le_mul_of_pos_left E (by omega : 0 < d)
      simpa [Kpow, M, pow_mul] using pow_le_pow_right₀ (by linarith [hr32]) hle
    exact h1.trans (by rw [h2]; exact h3.trans h4)
  have hbox_prof : ∀ v : ℂ, (passagePointB S q Q q y v).1.2.2 ∈
      radialProfileBox S.slow (complexify S.parameterCenter) T.profileRadius T.parameterRadius
        (16 * R) := by
    intro v
    refine ⟨?_, ?_⟩
    · rw [pi_norm_lt_iff T.profileRadius_positive]
      intro i
      have hslot_left : (passagePointB S q Q q y v).1.2.2 (Fin.castAdd S.ordinaryDimension i) =
          Fin.append (fun j : Fin S.slow.count =>
            if 0 < S.slow.exponent j then
              y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)
            else y.2.1 j) (fun _ : Fin 1 => y.1) i := by
        simp [passagePointB, Fin.append_left]
      rw [hslot_left]
      refine Fin.addCases (fun j => ?_) (fun k => ?_) i
      · have hw_eq : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
          simp [additiveSlowWeight, Fin.append_left]
        simp only [Fin.append_left, hw_eq]
        by_cases hpos : 0 < S.slow.exponent j
        · simp only [hpos, ↓reduceIte]
          let rj : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
          have hrj : 0 < rj := Rat.cast_pos.mpr hpos
          have hexp : ‖Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)‖ =
              ‖Q‖ ^ (-rj) := pureLeft_normExp hQne
          have hscale : ‖(Real.rpow (16 * R) rj : ℂ)‖ = (16 * R) ^ rj := by
            rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_eq_pow]
            exact abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 16 * R) rj)
          have hprod : ‖Q‖ ^ (-rj) * (16 * R) ^ rj = (16 * R / ‖Q‖) ^ rj := by
            calc ‖Q‖ ^ (-rj) * (16 * R) ^ rj
                = (‖Q‖ ^ rj)⁻¹ * (16 * R) ^ rj := by rw [Real.rpow_neg (norm_nonneg Q)]
              _ = (16 * R) ^ rj * (‖Q‖ ^ rj)⁻¹ := by rw [mul_comm]
              _ = (16 * R) ^ rj / ‖Q‖ ^ rj := by rw [← div_eq_mul_inv]
              _ = (16 * R / ‖Q‖) ^ rj := by
                rw [← Real.div_rpow (by linarith : 0 ≤ 16 * R) (norm_nonneg Q)]
          have hratio : (16 * R / ‖Q‖) ^ rj ≤ Kpow :=
            (Real.rpow_le_rpow (div_nonneg (by linarith) hQ.le) hdiv_le hrj.le).trans
              (h128K hrj.le ((le_abs_self rj).trans (hEb j)))
          rw [norm_mul, norm_mul, hexp, hscale]
          calc ‖y.2.1 j‖ * ‖Q‖ ^ (-rj) * (16 * R) ^ rj
              = ‖y.2.1 j‖ * (16 * R / ‖Q‖) ^ rj := by rw [mul_assoc, hprod]
            _ ≤ ‖y.2.1 j‖ * Kpow :=
              mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
            _ < 7 / 4 * (c' * m) * Kpow := mul_lt_mul_of_pos_right (hχj j) hKpos
            _ < T.profileRadius := (hcore.trans_le hm_P).trans hPT
        · simp only [hpos, ↓reduceIte, mul_one]
          exact (((hχj j).trans hsmall_amp).trans_le hm_P).trans hPT
      · have hw_eq : additiveSlowWeight S.slow (Fin.natAdd S.slow.count k) = -1 := by
          simp [additiveSlowWeight, Fin.append_right]
        have hnot : ¬ (0 : ℚ) < -1 := by norm_num
        simp only [Fin.append_right, hw_eq, hnot, ↓reduceIte, mul_one]
        exact ((hδ.trans hsmall_amp).trans_le hm_P).trans hPT
    · have hslot_right : (fun i : Fin S.ordinaryDimension =>
          (passagePointB S q Q q y v).1.2.2 (Fin.natAdd (S.slow.count + 1) i)) =
          y.2.2.2.2.2 := by
        funext i
        simp [passagePointB, Fin.append_right]
      rw [hslot_right]
      exact hη.trans hord_lt
  refine ⟨hthr, h4q, heT, ?_⟩
  intro v hv
  have hdom : passagePointB S q Q q y v ∈ additiveBParameterDomain T.geometry S T.profileRadius
      T.parameterRadius T.stateRadius upper ‖q‖ (16 * R) :=
    ⟨hinner, Or.inl (Or.inl hinner.1), hbox_prof v, hv⟩
  set x := passagePointB S q Q q y v
  have hzero := pureLeft_rightTail_zero T upper ‖q‖ (16 * R) x hthr h4q hdom
  have hdiff := pureLeft_tail_diff T upper ‖q‖ (16 * R) x hthr h4q hdom
  have hball : ∀ E : ComplexSpace S.left.count, ‖E‖ < T.fastRadius →
      ‖T.rightTail true 0 upper ‖q‖ (16 * R) x E‖ ≤ T.stateRadius / 8 :=
    fun E hE => (T.pure_left_small upper ‖q‖ (16 * R) x E hthr h4q hdom hE).1
  have hsch := pureLeft_schwarz T.fastRadius_positive
    (fun E : ComplexSpace S.left.count => T.rightTail true 0 upper ‖q‖ (16 * R) x E)
    hdiff hzero hball heT
  rw [residualStateRadius]
  have hdiv : (A.formal.ordinaryRadius / 2) / 16 = A.formal.ordinaryRadius / 32 := by ring
  rw [hdiv]
  refine ⟨hdom, ?_⟩
  exact pureLeft_passage_le hc' hcsmall A.formal.fastRadius_positive A.formal.fastRoom
    T.stateRadius_positive P.ordinaryRadius_positive A.formal.ordinaryRadius_positive
    P.ordinary_inside (norm_nonneg _) he4 hsch

set_option maxHeartbeats 8000000 in
private lemma pureLeft_formal_disk
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) {z : ℂ} {y : AdditiveBBoundedPoint S}
    {u : ℂ} (hz : ‖z‖ < 8 * additiveBChargeRadius (additiveBDenominator S))
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hu : u ∈ ball (S.stateCenter : ℂ) (residualStateRadius A))
    (hbox : residualInnerFormalArguments S z y u ∈
      additiveBFormalBox S (4 * A.formal.profileRadius) (4 * A.formal.ordinaryRadius))
    (F : ComplexSpace S.left.count) (hF : ‖F‖ < A.formal.fastRadius) :
    ‖A.formal.formalTail true (.right (0 : Fin S.right.count → ℕ)) 0 0
      (residualInnerFormalArguments S z y u, F)‖ ≤ T.stateRadius / 8 := by
  set X := residualInnerFormalArguments S z y u
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨K, c, Mrem, hK, hc, hMnn, hMsum, hMbound, hrem⟩ :=
    A.formal.lateral_remainder true (.right (0 : Fin S.right.count → ℕ)) 0 0
  set t : ℝ := max (4 * T.geometry.threshold + 1)
    (max (1 / c + 1) (K ^ 2 / ε + 1))
  have ht_thr : 4 * T.geometry.threshold < t := by
    have : 4 * T.geometry.threshold + 1 ≤ t := le_max_left _ _
    linarith
  have ht0 : 0 < t := by linarith [T.geometry.threshold_large, ht_thr]
  have ht_c : 1 / c + 1 ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have ht_ε : K ^ 2 / ε + 1 ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  let E : ℕ := additiveBRoomExponentBound (additiveBRoomData S)
  let ρ : ℝ := 1 / ((E : ℝ) + 1)
  let q₀ : ℝ := t * (1 / 4 + ρ / 8)
  let R₀ : ℝ := (1 + ρ) * t
  have hlarge : T.geometry.threshold < q₀ ∧ 4 * q₀ < R₀ ∧
      additiveBSlowWorkingPoint T A.formal.profileRadius A.formal.ordinaryRadius upper q₀ R₀
        ((t : ℂ) / 2) (t : ℂ) (residualInnerSlowArguments S (t : ℂ) z y u) ∧
      additiveBFormalArguments T.geometry S upper q₀ R₀
        (residualInnerPoint S (t : ℂ) z y u) = X :=
    pureLeft_large P hc' hcc Pc upper hz hy hu ht_thr
  set slowZ := residualInnerSlowArguments S (t : ℂ) z y u
  set point := additiveBSlowPoint S ((t : ℂ) / 2) (t : ℂ) slowZ
  have hdec : point = residualInnerPoint S (t : ℂ) z y u := pureLeft_decode S (t : ℂ) z y u
  have hform : additiveBFormalArguments T.geometry S upper q₀ R₀ point = X := by
    rw [hdec]; exact hlarge.2.2.2
  have hwork := hlarge.2.2.1
  have hdom : point ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q₀ R₀ := hwork.1
  have hFfast : ‖F‖ < T.fastRadius := by
    have : A.formal.fastRadius < T.fastRadius := by
      linarith [A.formal.fastRoom, A.formal.fastRadius_positive]
    exact hF.trans this
  have hsmall : ‖T.rightTail true 0 upper q₀ R₀ point F‖ ≤ T.stateRadius / 8 :=
    (T.pure_left_small upper q₀ R₀ point F hlarge.1 hlarge.2.1 hdom hFfast).1
  have hact_eq : AdditiveBTailRequest.actual (.right (0 : Fin S.right.count → ℕ)) T true 0
      upper q₀ R₀ point F = T.rightTail true 0 upper q₀ R₀ point F := by
    simp [AdditiveBTailRequest.actual, iteratedDeriv_zero]
  have hformal := A.formal.formal_tail_sum true (.right (0 : Fin S.right.count → ℕ)) 0 0 X F hbox hF
  have hactual := A.formal.actual_tail_sum true (.right (0 : Fin S.right.count → ℕ)) 0 upper
    q₀ R₀ ((t : ℂ) / 2) (t : ℂ) slowZ F hlarge.1 hlarge.2.1 hwork hF
  have hsub := hformal.sub hactual
  have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  have hJt : ↑(1 : ℕ) ≤ c * ‖(t : ℂ)‖ := by
    rw [Nat.cast_one, htn]
    have hgrow : 1 < c * (1 / c + 1) := by
      have : c * (1 / c + 1) = 1 + c := by field_simp
      linarith [hc]
    have hle : c * (1 / c + 1) ≤ c * t := mul_le_mul_of_nonneg_left ht_c hc.le
    linarith
  have hsum_le : (∑' ν : Fin S.left.count → ℕ,
      Mrem 1 ν * A.formal.fastRadius ^ additiveFastDegree ν) ≤ K ^ 2 := by
    have h := hMbound 1
    have hfac : K ^ (1 + 1) * ((1 : ℕ).factorial : ℝ) = K ^ 2 := by norm_num
    exact h.trans_eq hfac
  have hg : HasSum (fun ν : Fin S.left.count → ℕ =>
      t⁻¹ * (Mrem 1 ν * A.formal.fastRadius ^ additiveFastDegree ν))
      (t⁻¹ * ∑' ν, Mrem 1 ν * A.formal.fastRadius ^ additiveFastDegree ν) :=
    (hMsum 1).hasSum.mul_left t⁻¹
  have hclose : ‖A.formal.formalTail true (.right (0 : Fin S.right.count → ℕ)) 0 0 (X, F) -
      AdditiveBTailRequest.actual (.right (0 : Fin S.right.count → ℕ)) T true 0 upper q₀ R₀
        point F‖ ≤
      t⁻¹ * ∑' ν, Mrem 1 ν * A.formal.fastRadius ^ additiveFastDegree ν := by
    rw [← hsub.tsum_eq]
    refine tsum_of_norm_bounded hg ?_
    intro ν
    let entry : AdditiveBSlowEntry S :=
      ⟨true, AdditiveBTailRequest.index (.right (0 : Fin S.right.count → ℕ)) ν, 0⟩
    have hjet := hrem upper q₀ R₀ ((t : ℂ) / 2) (t : ℂ) slowZ
      ([] : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)))) 1 ν
      hlarge.1 hlarge.2.1 (le_of_eq List.length_nil) le_rfl hJt hwork
    have hrpow : Real.rpow ‖(t : ℂ)‖ ((radialJetWeight S.slow
        ([] : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)))) : ℝ) - ↑(1 : ℕ)) = t⁻¹ := by
      have h0 : (radialJetWeight S.slow
          ([] : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)))) : ℝ) = 0 := by
        simp [radialJetWeight]
      rw [h0, zero_sub, Real.rpow_eq_pow, Real.rpow_neg (norm_nonneg _), htn, ← Real.rpow_eq_pow]
      have hone : Real.rpow t (Nat.cast (1 : ℕ)) = t := by
        rw [Real.rpow_eq_pow, Real.rpow_natCast]
        exact pow_one t
      rw [hone]
    simp only [complexProfileJet] at hjet
    rw [hrpow] at hjet
    have hpart : additiveBSlowPartial T A.formal.coefficient entry 1 upper q₀ R₀ point =
        additiveBFormalEntry A.formal.coefficient entry 0 X := by
      rw [pureLeft_partial_one, hform]
    rw [hpart] at hjet
    have hgap : ‖additiveBFormalEntry A.formal.coefficient entry 0 X -
        T.entry entry upper q₀ R₀ point‖ ≤ Mrem 1 ν * t⁻¹ := by
      rw [norm_sub_rev]
      simpa [entry] using hjet
    have hmon : ‖fastMonomial F ν‖ ≤ A.formal.fastRadius ^ additiveFastDegree ν := by
      calc ‖fastMonomial F ν‖ ≤ ‖F‖ ^ ∑ i, ν i := pureLeft_fastMonomial_norm_le F ν
        _ ≤ A.formal.fastRadius ^ ∑ i, ν i := pow_le_pow_left₀ (norm_nonneg _) hF.le _
        _ = A.formal.fastRadius ^ additiveFastDegree ν := by simp [additiveFastDegree]
    have hdiff_term : ‖additiveBFormalEntry A.formal.coefficient entry 0 X * fastMonomial F ν -
        T.entry entry upper q₀ R₀ point * fastMonomial F ν‖ ≤
        t⁻¹ * (Mrem 1 ν * A.formal.fastRadius ^ additiveFastDegree ν) := by
      have hring : additiveBFormalEntry A.formal.coefficient entry 0 X * fastMonomial F ν -
          T.entry entry upper q₀ R₀ point * fastMonomial F ν =
          (additiveBFormalEntry A.formal.coefficient entry 0 X -
            T.entry entry upper q₀ R₀ point) * fastMonomial F ν := by ring
      rw [hring, norm_mul]
      calc ‖additiveBFormalEntry A.formal.coefficient entry 0 X -
            T.entry entry upper q₀ R₀ point‖ * ‖fastMonomial F ν‖
          ≤ (Mrem 1 ν * t⁻¹) * (A.formal.fastRadius ^ additiveFastDegree ν) :=
            mul_le_mul hgap hmon (norm_nonneg _) (mul_nonneg (hMnn 1 ν) (inv_nonneg.mpr ht0.le))
        _ = t⁻¹ * (Mrem 1 ν * A.formal.fastRadius ^ additiveFastDegree ν) := by ring
    unfold point at hdiff_term
    exact hdiff_term
  have hεt : K ^ 2 / t ≤ ε := by
    have hlt : K ^ 2 / ε < t := by linarith
    have hmul : K ^ 2 < t * ε := (div_lt_iff₀ hε).1 hlt
    have : K ^ 2 ≤ ε * t := by
      rw [mul_comm]
      exact hmul.le
    exact (div_le_iff₀ ht0).2 this
  have hdiff_le : ‖A.formal.formalTail true (.right (0 : Fin S.right.count → ℕ)) 0 0 (X, F) -
      T.rightTail true 0 upper q₀ R₀ point F‖ ≤ ε := by
    rw [← hact_eq]
    have hscaled : t⁻¹ * ∑' ν, Mrem 1 ν * A.formal.fastRadius ^ additiveFastDegree ν ≤
        t⁻¹ * K ^ 2 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr ht0.le)
    have hKε : t⁻¹ * K ^ 2 = K ^ 2 / t := by ring
    exact hclose.trans (hscaled.trans (by rw [hKε]; exact hεt))
  calc ‖A.formal.formalTail true (.right (0 : Fin S.right.count → ℕ)) 0 0 (X, F)‖
      = ‖(A.formal.formalTail true (.right (0 : Fin S.right.count → ℕ)) 0 0 (X, F) -
          T.rightTail true 0 upper q₀ R₀ point F) + T.rightTail true 0 upper q₀ R₀ point F‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖A.formal.formalTail true (.right (0 : Fin S.right.count → ℕ)) 0 0 (X, F) -
          T.rightTail true 0 upper q₀ R₀ point F‖ +
        ‖T.rightTail true 0 upper q₀ R₀ point F‖ := norm_add_le _ _
    _ ≤ ε + T.stateRadius / 8 := add_le_add hdiff_le hsmall
    _ = T.stateRadius / 8 + ε := by ring

/-- Under the amplitude cap `P.ordinaryRadius / T.stateRadius · A.formal.fastRadius`, the pure-left transformation at the inner point and
its formal value of order `0` are at most an eighth of the state radius of the inner families, and the input state is within a sixteenth
of it from the centre: the hypotheses of `SlowChargeInnerParam.exists_inverse` for the pure-left inverse `H₀`.
Proof sketch. Actual: `E ↦ T.rightTail true 0 upper q₀ R₀ x E` is analytic on `‖E‖ < T.fastRadius` (`right_tail_analytic`), bounded by
`T.stateRadius / 8` (`pure_left_small`; the inner point in the parameter domain: `residualInnerPoint_mem`) and vanishes at `E = 0`
(`right_tail_sum`: only `m = 0` survives, `T.transformCoefficient … (Fin.append 0 0) = 0` by `transform_balanced`), so by Schwarz's lemma on the
complex line through `e`, `‖t_L (e)‖ ≤ ‖e‖ / T.fastRadius · T.stateRadius / 8`; with `‖e‖ < 7/4 c' · P.ordinaryRadius / T.stateRadius ·
A.formal.fastRadius` (the room) and `2 A.formal.fastRadius < T.fastRadius`: `≤ (7/64) c' P.ordinaryRadius ≤ A.formal.ordinaryRadius / 16`
(`8 P.ordinaryRadius < A.formal.ordinaryRadius`, `c' ≤ 1/4096`). Formal: at fixed formal arguments `X` (in the working box by the core
fraction), `E ↦ A.formal.formalTail true (.right 0) 0 0 (X, E)` is analytic on `‖E‖ < A.formal.fastRadius`, vanishes at `0`
(`transform_support`), and is bounded by `T.stateRadius / 8`: it is the limit of actual pure-left tails at working points with these formal
arguments and `|w| → ∞` (clock `w/2`, modulus `4 w`, amplitudes rescaled; `A.formal.lateral_remainder` with `J = 1` summed over the tail,
`A.formal.actual_tail_sum`, and `pure_left_small` there); Schwarz again. Input state: `‖z_in - centre‖ < 7/4 c' P.ordinaryRadius ≤
A.formal.ordinaryRadius / 32`. At the actual inner endpoint (moduli `(‖q‖, 16 R)`, clock `q`; in the parameter domain above a threshold, as in the
existence of the dummy flow) the same Schwarz bound for every state of the state room of `T`. Source: `06-additive.tex:11–15,1160–1169`. -/
theorem residualPureLeft_small
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeCoreFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) (upper : Bool) :
    let d := additiveBDenominator S
    let r := additiveBChargeRadius d
    let θ₀ := additiveBChargeTheta0 Pc
    let α₀ := additiveBChargeAngle0 Pc
    let room := additiveBChargeRoom C
      (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    (∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a) (u : ℂ), InnerValid θ₀ α₀ upper d r R q z → w ∈ room → u ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A) →
      ‖residualInnerEntry T θ₀ true 0 upper R q z (additiveBComplexBounded C w) u‖ ≤ residualStateRadius A / 8) ∧
    (∀ (z : ℂ) (w : ComplexSpace a) (u : ℂ), ‖z‖ < 8 * r → w ∈ room → u ∈ Metric.ball (S.stateCenter : ℂ) (residualStateRadius A) →
      ‖residualInnerFormal A true 0 0 z (additiveBComplexBounded C w) u‖ ≤ residualStateRadius A / 8) ∧
    (∀ w ∈ room, ‖(additiveBComplexBounded C w).2.2.2.2.1 - (S.stateCenter : ℂ)‖ ≤ residualStateRadius A / 16) ∧
    ∃ T₀ : ℝ, ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ (additiveBChargeSlope0 S Pc) α₀ upper → T₀ < ‖Q‖ →
      ∀ w ∈ room, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ → ‖q‖ < 2 * R →
      T.geometry.threshold < ‖q‖ ∧ 4 * ‖q‖ < 16 * R ∧ ‖(additiveBComplexBounded C w).2.2.1‖ < T.fastRadius ∧
      ∀ v : ℂ, ‖v - (S.stateCenter : ℂ)‖ < T.stateRadius →
        passagePointB S q Q q (additiveBComplexBounded C w) v ∈
            additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius upper ‖q‖ (16 * R) ∧
        ‖T.rightTail true 0 upper ‖q‖ (16 * R) (passagePointB S q Q q (additiveBComplexBounded C w) v)
            (additiveBComplexBounded C w).2.2.1‖ ≤ residualStateRadius A / 16 := by
  intro d r θ₀ α₀ room
  have hcsmall : c' ≤ 1 / 4096 := (pureLeft_core_pack (S := S) hc' hcc).2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R q z w u hV hw hu
    exact pureLeft_actual P hc' hcc Pc C upper R q z w u hV hw hu
  · intro z w u hz hw hu
    set y := additiveBComplexBounded C w
    have hy : y ∈ additiveBBoundedBox S
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) := by
      simpa [room, additiveBChargeRoom, y] using hw
    have hbox := pureLeft_in_box P hc' hcc Pc C upper hz hw hu
    obtain ⟨he4, heAf, -⟩ := pureLeft_fast_bounds P hc' hcsmall hy
    have hdisk : ∀ v : ComplexSpace S.left.count, ‖v‖ < A.formal.fastRadius →
        ‖A.formal.formalTail true (.right (0 : Fin S.right.count → ℕ)) 0 0
          (residualInnerFormalArguments S z y u, v)‖ ≤ T.stateRadius / 8 :=
      fun v hv => pureLeft_formal_disk P hc' hcc Pc upper hz hy hu hbox v hv
    have h0 := pureLeft_formal_zero A hbox
    have hdiff := pureLeft_formal_diff A hbox
    have hsch := pureLeft_schwarz A.formal.fastRadius_positive
      (fun E : ComplexSpace S.left.count =>
        A.formal.formalTail true (.right (0 : Fin S.right.count → ℕ)) 0 0
          (residualInnerFormalArguments S z y u, E))
      hdiff h0 hdisk heAf
    rw [residualInnerFormal, residualStateRadius]
    have hdiv : (A.formal.ordinaryRadius / 2) / 8 = A.formal.ordinaryRadius / 16 := by ring
    rw [hdiv]
    exact pureLeft_formal_le hc' hcsmall A.formal.fastRadius_positive T.stateRadius_positive
      P.ordinaryRadius_positive A.formal.ordinaryRadius_positive P.ordinary_inside
      (norm_nonneg _) he4 hsch
  · intro w hw
    have hy : (additiveBComplexBounded C w) ∈ additiveBBoundedBox S
        (7 / 4 * (c' * min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius)))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)) := by
      simpa [room, additiveBChargeRoom] using hw
    obtain ⟨-, -, -, -, hz, -⟩ := hy
    rw [residualStateRadius]
    have hdiv : (A.formal.ordinaryRadius / 2) / 16 = A.formal.ordinaryRadius / 32 := by ring
    rw [hdiv]
    exact pureLeft_state_le hcsmall P.ordinaryRadius_positive A.formal.ordinaryRadius_positive
      P.ordinary_inside (by simpa [mul_assoc] using hz)
  · refine ⟨(0 : ℝ), ?_⟩
    intro q Q hwide hQ w hw R _hQu hRu hqR
    exact pureLeft_passage_all P hc' hcc Pc C upper q Q hwide hQ w hw R hRu hqR

end Hilbert16.AdditiveB

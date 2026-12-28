import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.BKernel.Pending.EndBounds
import Hilbert16.PowerAnnuli.PowerAdmitCert
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
/-!
# Profile bounds along a residual additive passage
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem profileBounds_slow_mass (D : AdditiveBRoomData) (j : Fin D.slow.count) :
    |(D.slow.exponent j : ℝ)| ≤ addBPowerMass D := by
  unfold addBPowerMass
  have hsingle := Finset.single_le_sum
    (f := fun k : Fin D.slow.count => |(D.slow.exponent k : ℝ)|)
    (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  have hleft : 0 ≤ ∑ k : Fin D.left.count, |(D.leftPower k : ℝ)| :=
    Finset.sum_nonneg fun k _ => abs_nonneg _
  have hright : 0 ≤ ∑ k : Fin D.right.count, |(D.rightPower k : ℝ)| :=
    Finset.sum_nonneg fun k _ => abs_nonneg _
  linarith

private theorem profileBounds_left_mass (D : AdditiveBRoomData) (j : Fin D.left.count) :
    |(D.leftPower j : ℝ)| ≤ addBPowerMass D := by
  unfold addBPowerMass
  have hsingle := Finset.single_le_sum
    (f := fun k : Fin D.left.count => |(D.leftPower k : ℝ)|)
    (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  have hslow : 0 ≤ ∑ k : Fin D.slow.count, |(D.slow.exponent k : ℝ)| :=
    Finset.sum_nonneg fun k _ => abs_nonneg _
  have hright : 0 ≤ ∑ k : Fin D.right.count, |(D.rightPower k : ℝ)| :=
    Finset.sum_nonneg fun k _ => abs_nonneg _
  linarith

private theorem profileBounds_right_mass (D : AdditiveBRoomData) (j : Fin D.right.count) :
    |(D.rightPower j : ℝ)| ≤ addBPowerMass D := by
  unfold addBPowerMass
  have hsingle := Finset.single_le_sum
    (f := fun k : Fin D.right.count => |(D.rightPower k : ℝ)|)
    (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  have hslow : 0 ≤ ∑ k : Fin D.slow.count, |(D.slow.exponent k : ℝ)| :=
    Finset.sum_nonneg fun k _ => abs_nonneg _
  have hleft : 0 ≤ ∑ k : Fin D.left.count, |(D.leftPower k : ℝ)| :=
    Finset.sum_nonneg fun k _ => abs_nonneg _
  linarith

set_option maxHeartbeats 1000000 in
private theorem profileBounds_end_facts {S : AdditiveBSpec} (M : AddBRoom S)
    {x : Space (bDim S)} (hx : x ∈ M.domain) :
    2 * (1 + addBPowerMass (additiveBRoomData S)) < addBInner S x ∧
      1 < addBInner S x ∧
      |addBDelta S x| < 1 / 32 ∧
      addBInner S x < addBEnd S x ∧
      action (addBInner S x) (addBDelta S x) (addBEnd S x) = addBOuter S x ∧
      3 * addBEnd S x ≤ 4 * addBOuter S x ∧ 4 * addBOuter S x ≤ 5 * addBEnd S x ∧
      ∀ w ∈ Icc (addBInner S x) (addBEnd S x),
        3 / 4 * (w - addBInner S x) ≤
            action (addBInner S x) (addBDelta S x) w - addBInner S x ∧
          3 / 4 * (addBEnd S x - w) ≤
            addBOuter S x - action (addBInner S x) (addBDelta S x) w := by
  let D := additiveBRoomData S
  let q := addBInner S x
  let Q := addBOuter S x
  let δ := addBDelta S x
  let p := addBEnd S x
  change x ∈ admitBox S.slow.count S.left.count S.right.count S.ordinaryDimension
    M.thr M.amp M.inRad M.pSlack S.stateCenter S.parameterCenter at hx
  rcases hx with ⟨hqbox, hQbox, hδbox, _, _, _, _, _⟩
  have hthrM : addBThr D < M.thr := by
    have h := lt_of_le_of_lt (le_max_right 1 (addBThr (additiveBRoomData S))) M.thr_large
    simpa [D] using h
  have hthr1 : 1 < M.thr := lt_of_le_of_lt (le_max_left 1 _) M.thr_large
  have hqbox' : M.thr < q := by simpa [q] using hqbox
  have hQbox' : 4 * q < Q := by simpa [q, Q] using hQbox
  have hδbox' : |δ| < M.amp := by simpa [δ] using hδbox
  have hqM : 2 * (1 + addBPowerMass D) < q := by
    have h := hthrM.trans hqbox'
    simpa [addBThr] using h
  have hq1 : 1 < q := hthr1.trans hqbox'
  have hq : 0 < q := by linarith
  have hexp : 1 ≤ Real.exp (addBPowerMass D) := by
    have h := Real.add_one_le_exp (addBPowerMass D)
    linarith [addBPowerMass_nonneg D]
  have hratio : 1 ≤ 1 + |D.boundRatio| := by
    nlinarith [abs_nonneg D.boundRatio]
  have hproduct : 1 ≤ Real.exp (addBPowerMass D) * (1 + |D.boundRatio|) := by
    have h := mul_le_mul hexp hratio (by norm_num) (Real.exp_pos _).le
    simpa using h
  have hden : 64 ≤ 64 * Real.exp (addBPowerMass D) * (1 + |D.boundRatio|) := by
    nlinarith
  have hbudget : addBBudget D ≤ 1 / 64 := by
    unfold addBBudget
    apply (div_le_iff₀ (by positivity :
      0 < 64 * Real.exp (addBPowerMass D) * (1 + |D.boundRatio|))).2
    nlinarith
  have hmin : min (min 1 S.profileRadius) S.stateRadius ≤ 1 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hbudgetMin := mul_le_mul_of_nonneg_left hmin (addBBudget_pos D).le
  have hamp : M.amp ≤ 1 / 64 := by
    calc M.amp ≤ addBBudget (additiveBRoomData S) *
          min (min 1 S.profileRadius) S.stateRadius := M.amp_le
      _ ≤ addBBudget D := by simpa [D] using hbudgetMin
      _ ≤ 1 / 64 := hbudget
  have hδ32 : |δ| < 1 / 32 := by
    calc |δ| < M.amp := hδbox'
      _ ≤ 1 / 64 := hamp
      _ < 1 / 32 := by norm_num
  have hδ4 : |δ| < 1 / 4 := lt_trans hδ32 (by norm_num)
  have hspec := certOuterEndpoint_spec S.slow.count S.left.count S.right.count
    S.ordinaryDimension x hq1 hQbox hδ4
  have hqp : q < p := by simpa [q, p] using hspec.1
  have hactP : action q δ p = Q := by simpa [q, δ, p, Q] using hspec.2
  have hp : 0 < p := lt_trans hq hqp
  have hpratio : 0 < p / q := div_pos hp hq
  have hlogP0 : 0 ≤ Real.log (p / q) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hq]
    linarith
  have hlogP_le0 : Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos hpratio
  have hratioP_eq : p / q - 1 = (p - q) / q := by field_simp
  have hlogP_le : Real.log (p / q) ≤ (p - q) / q := hratioP_eq ▸ hlogP_le0
  have hqlogP0 : 0 ≤ q * Real.log (p / q) := mul_nonneg hq.le hlogP0
  have hqlogP_le : q * Real.log (p / q) ≤ p - q := by
    calc q * Real.log (p / q) ≤ q * ((p - q) / q) :=
          mul_le_mul_of_nonneg_left hlogP_le hq.le
      _ = p - q := by field_simp
  have hδPterm : |δ * (q * Real.log (p / q))| ≤ (p - q) / 32 := by
    rw [abs_mul, abs_of_nonneg hqlogP0]
    calc |δ| * (q * Real.log (p / q)) ≤ (1 / 32) * (q * Real.log (p / q)) :=
          mul_le_mul_of_nonneg_right hδ32.le hqlogP0
      _ ≤ (1 / 32) * (p - q) :=
          mul_le_mul_of_nonneg_left hqlogP_le (by norm_num)
      _ = (p - q) / 32 := by ring
  have hQeq : Q = p + δ * (q * Real.log (p / q)) := by
    rw [← hactP]
    unfold action
    ring
  have hQlower : p - (p - q) / 32 ≤ Q := by
    have h := neg_le_of_abs_le hδPterm
    rw [hQeq]
    nlinarith
  have hQupper : Q ≤ p + (p - q) / 32 := by
    have h := (abs_le.mp hδPterm).2
    rw [hQeq]
    nlinarith
  have h3p : 3 * p ≤ 4 * Q := by nlinarith [hQlower, hp, hq]
  have h4Q : 4 * Q ≤ 5 * p := by nlinarith [hQupper, hp, hq]
  have hgaps : ∀ v ∈ Icc q p,
      3 / 4 * (v - q) ≤ action q δ v - q ∧
        3 / 4 * (p - v) ≤ Q - action q δ v := by
    intro v hv
    rcases hv with ⟨hqv, hvp⟩
    have hv : 0 < v := lt_of_lt_of_le hq hqv
    have hleftRatio : 0 < v / q := div_pos hv hq
    have hleftRatioLe : 1 ≤ v / q := by
      rw [le_div_iff₀ hq]
      linarith
    have hleftLog0 : 0 ≤ Real.log (v / q) :=
      (Real.log_nonneg_iff hleftRatio).2 hleftRatioLe
    have hleftLogLe0 : Real.log (v / q) ≤ v / q - 1 :=
      Real.log_le_sub_one_of_pos hleftRatio
    have hleftRatioEq : v / q - 1 = (v - q) / q := by field_simp
    have hleftLogLe : Real.log (v / q) ≤ (v - q) / q :=
      hleftRatioEq ▸ hleftLogLe0
    have hleftQlog0 : 0 ≤ q * Real.log (v / q) := mul_nonneg hq.le hleftLog0
    have hleftQlogLe : q * Real.log (v / q) ≤ v - q := by
      calc q * Real.log (v / q) ≤ q * ((v - q) / q) :=
            mul_le_mul_of_nonneg_left hleftLogLe hq.le
        _ = v - q := by field_simp
    have hleftTerm : |δ * (q * Real.log (v / q))| ≤ (v - q) / 32 := by
      rw [abs_mul, abs_of_nonneg hleftQlog0]
      calc |δ| * (q * Real.log (v / q)) ≤ (1 / 32) * (q * Real.log (v / q)) :=
            mul_le_mul_of_nonneg_right hδ32.le hleftQlog0
        _ ≤ (1 / 32) * (v - q) :=
            mul_le_mul_of_nonneg_left hleftQlogLe (by norm_num)
        _ = (v - q) / 32 := by ring
    have hleftEq : action q δ v - q = (v - q) + δ * (q * Real.log (v / q)) := by
      unfold action
      ring
    have hleftLower := neg_le_of_abs_le hleftTerm
    rw [hleftEq]
    have hgapLeft : 3 / 4 * (v - q) ≤ (v - q) + δ * (q * Real.log (v / q)) := by
      nlinarith [hleftLower, sub_nonneg.mpr hqv]
    have hrightRatio : 0 < p / v := div_pos hp hv
    have hrightRatioLe : 1 ≤ p / v := by
      rw [le_div_iff₀ hv]
      linarith
    have hrightLog0 : 0 ≤ Real.log (p / v) :=
      (Real.log_nonneg_iff hrightRatio).2 hrightRatioLe
    have hrightLogLe0 : Real.log (p / v) ≤ p / v - 1 :=
      Real.log_le_sub_one_of_pos hrightRatio
    have hrightRatioEq : p / v - 1 = (p - v) / v := by field_simp
    have hrightLogLe : Real.log (p / v) ≤ (p - v) / v :=
      hrightRatioEq ▸ hrightLogLe0
    have hqvDiv : q / v ≤ 1 := by
      apply (div_le_iff₀ hv).2
      simpa using hqv
    have hrightQlog0 : 0 ≤ q * Real.log (p / v) := mul_nonneg hq.le hrightLog0
    have hrightQlogLe : q * Real.log (p / v) ≤ p - v := by
      calc q * Real.log (p / v) ≤ q * ((p - v) / v) :=
            mul_le_mul_of_nonneg_left hrightLogLe hq.le
        _ = (q / v) * (p - v) := by ring
        _ ≤ 1 * (p - v) :=
            mul_le_mul_of_nonneg_right hqvDiv (sub_nonneg.mpr hvp)
        _ = p - v := by ring
    have hrightTerm : |δ * (q * Real.log (p / v))| ≤ (p - v) / 32 := by
      rw [abs_mul, abs_of_nonneg hrightQlog0]
      calc |δ| * (q * Real.log (p / v)) ≤ (1 / 32) * (q * Real.log (p / v)) :=
            mul_le_mul_of_nonneg_right hδ32.le hrightQlog0
        _ ≤ (1 / 32) * (p - v) :=
            mul_le_mul_of_nonneg_left hrightQlogLe (by norm_num)
        _ = (p - v) / 32 := by ring
    have hlogId : Real.log (p / q) - Real.log (v / q) = Real.log (p / v) := by
      rw [Real.log_div hp.ne' hq.ne', Real.log_div hv.ne' hq.ne', Real.log_div hp.ne' hv.ne']
      ring
    have hlogSplit : Real.log (p / q) = Real.log (v / q) + Real.log (p / v) := by
      linarith [hlogId]
    have hrightEq : Q - action q δ v = (p - v) + δ * (q * Real.log (p / v)) := by
      calc Q - action q δ v = action q δ p - action q δ v := by rw [← hactP]
        _ = (p - v) + δ * (q * Real.log (p / v)) := by
          unfold action
          rw [hlogSplit]
          ring
    have hrightLower := neg_le_of_abs_le hrightTerm
    refine ⟨hgapLeft, ?_⟩
    rw [hrightEq]
    nlinarith [hrightLower, sub_nonneg.mpr hvp]
  refine ⟨?_, ?_, hδ32, hspec.1, hspec.2, ?_, ?_, ?_⟩
  · simpa [D, q, addBThr] using hqM
  · simpa [q] using hq1
  · simpa [p, Q] using h3p
  · simpa [p, Q] using h4Q
  · intro v hv
    simpa [q, p, Q, δ] using hgaps v (by simpa [q, p] using hv)

private theorem profileBounds_slow_factor (S : SlowProfileList) (q Q p w M : ℝ)
    (j : Fin S.count) (hq : 0 < q) (hQ : 0 < Q) (hw : 0 < w)
    (hqw : q ≤ w) (hwp : w ≤ p) (h3p : 3 * p ≤ 4 * Q)
    (hmass : |(S.exponent j : ℝ)| ≤ M) :
    Real.rpow (if S.exponent j < 0 then w / q else w / Q) (S.exponent j : ℝ) ≤
      Real.exp M := by
  by_cases hneg : S.exponent j < 0
  · have hbase : 0 < w / q := div_pos hw hq
    have hratio : 1 ≤ w / q := by
      rw [le_div_iff₀ hq]
      nlinarith
    have hlog : 0 ≤ Real.log (w / q) := (Real.log_nonneg_iff hbase).2 hratio
    have hexp : (S.exponent j : ℝ) < 0 := by exact_mod_cast hneg
    rw [if_pos hneg]
    have hpow : Real.rpow (w / q) (S.exponent j : ℝ) =
        Real.exp (Real.log (w / q) * (S.exponent j : ℝ)) :=
      Real.rpow_def_of_pos hbase (S.exponent j : ℝ)
    rw [hpow]
    apply Real.exp_le_exp.mpr
    have hprod : (S.exponent j : ℝ) * Real.log (w / q) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hexp.le hlog
    have hMnonneg : 0 ≤ M := le_trans (abs_nonneg _) hmass
    exact le_trans (by simpa [mul_comm] using hprod) hMnonneg
  · have hbase : 0 < w / Q := div_pos hw hQ
    have hratio : w / Q ≤ 4 / 3 := by
      rw [div_le_iff₀ hQ]
      nlinarith
    have hlog : Real.log (w / Q) ≤ 1 := by
      have hlog' := Real.log_le_sub_one_of_pos hbase
      linarith
    have hexp : 0 ≤ (S.exponent j : ℝ) := by
      exact_mod_cast (not_lt.mp hneg)
    have hmass' : (S.exponent j : ℝ) ≤ M := (le_abs_self _).trans hmass
    rw [if_neg hneg]
    have hpow : Real.rpow (w / Q) (S.exponent j : ℝ) =
        Real.exp (Real.log (w / Q) * (S.exponent j : ℝ)) :=
      Real.rpow_def_of_pos hbase (S.exponent j : ℝ)
    rw [hpow]
    apply Real.exp_le_exp.mpr
    calc Real.log (w / Q) * (S.exponent j : ℝ)
        = (S.exponent j : ℝ) * Real.log (w / Q) := by ring
      _ ≤ (S.exponent j : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog hexp
      _ ≤ M := by simpa using hmass'

private theorem profileBounds_left_factor (q δ w β n M : ℝ)
    (hq : 0 < q) (hqw : q ≤ w) (hβ : |β| ≤ M) (hn : 1 ≤ n)
    (hqM : 2 * (1 + M) < q)
    (hgap : 3 / 4 * (w - q) ≤ action q δ w - q) :
    Real.rpow (w / q) β * Real.exp (-n * (action q δ w - q)) ≤
      Real.exp (-(w - q) / 4) := by
  have hw : 0 < w := lt_of_lt_of_le hq hqw
  have hbase : 0 < w / q := div_pos hw hq
  have hratio : 1 ≤ w / q := by
    rw [le_div_iff₀ hq]
    nlinarith
  have hdelta : 0 ≤ w - q := sub_nonneg.mpr hqw
  have hlog0 : 0 ≤ Real.log (w / q) := (Real.log_nonneg_iff hbase).2 hratio
  have hlogle0 : Real.log (w / q) ≤ w / q - 1 := Real.log_le_sub_one_of_pos hbase
  have hratioeq : w / q - 1 = (w - q) / q := by field_simp
  have hlogle : Real.log (w / q) ≤ (w - q) / q := hratioeq ▸ hlogle0
  have hMq : M / q ≤ 1 / 2 := by
    rw [div_le_iff₀ hq]
    nlinarith [hqM]
  have hβq : |β| / q ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right hβ hq.le).trans hMq
  have hβlog : β * Real.log (w / q) ≤ 1 / 2 * (w - q) := by
    have h1 : β * Real.log (w / q) ≤ |β| * Real.log (w / q) :=
      mul_le_mul_of_nonneg_right (le_abs_self β) hlog0
    have h2 : |β| * Real.log (w / q) ≤ |β| * ((w - q) / q) :=
      mul_le_mul_of_nonneg_left hlogle (abs_nonneg β)
    have h3 : |β| * ((w - q) / q) = (|β| / q) * (w - q) := by ring
    have h4 : (|β| / q) * (w - q) ≤ 1 / 2 * (w - q) :=
      mul_le_mul_of_nonneg_right hβq hdelta
    linarith [h3 ▸ h2]
  have hgapn : n * (3 / 4 * (w - q)) ≤ n * (action q δ w - q) :=
    mul_le_mul_of_nonneg_left hgap (by linarith [hn])
  have hbetaN : β * Real.log (w / q) ≤ n / 2 * (w - q) := by
    have hhalf : (1 / 2 : ℝ) ≤ n / 2 := by linarith
    have := mul_le_mul_of_nonneg_right hhalf hdelta
    linarith
  have hexp : β * Real.log (w / q) - n * (action q δ w - q) ≤
      -(w - q) / 4 := by
    nlinarith [hgapn, hbetaN, hn, hdelta]
  have hpow : Real.rpow (w / q) β = Real.exp (Real.log (w / q) * β) :=
    Real.rpow_def_of_pos hbase β
  calc Real.rpow (w / q) β * Real.exp (-n * (action q δ w - q))
      = Real.exp (β * Real.log (w / q) - n * (action q δ w - q)) := by
        rw [hpow, ← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (-(w - q) / 4) := Real.exp_le_exp.mpr hexp

private theorem profileBounds_right_factor (q Q p δ w ν n M : ℝ)
    (hq : 0 < q) (hQ : 0 < Q) (hp : 0 < p) (hqw : q ≤ w) (hwp : w ≤ p)
    (h3p : 3 * p ≤ 4 * Q) (h4Q : 4 * Q ≤ 5 * p)
    (hν : |ν| ≤ M) (hn : 1 ≤ n) (hqM : 2 * (1 + M) < q)
    (hgap : 3 / 4 * (p - w) ≤ Q - action q δ w) :
    Real.rpow (w / Q) ν * Real.exp (-n * (Q - action q δ w)) ≤
      Real.exp M * Real.exp (-(p - w) / 4) := by
  have hw : 0 < w := lt_of_lt_of_le hq hqw
  have hdelta : 0 ≤ p - w := sub_nonneg.mpr hwp
  have hbase : 0 < w / Q := div_pos hw hQ
  have hratio : w / Q ≤ 4 / 3 := by
    rw [div_le_iff₀ hQ]
    nlinarith
  have hlog_wQ : Real.log (w / Q) ≤ 1 := by
    have hlog := Real.log_le_sub_one_of_pos hbase
    linarith
  have hMnonneg : 0 ≤ M := le_trans (abs_nonneg ν) hν
  have hνlog : ν * Real.log (w / Q) ≤ M + (p - w) / 2 := by
    by_cases hν0 : 0 ≤ ν
    · have hνM : ν ≤ M := (le_abs_self _).trans hν
      calc ν * Real.log (w / Q) ≤ ν * 1 := mul_le_mul_of_nonneg_left hlog_wQ hν0
        _ ≤ M := by simpa using hνM
        _ ≤ M + (p - w) / 2 := by linarith
    · have hνneg : ν < 0 := lt_of_not_ge hν0
      have hνabs : |ν| = -ν := abs_of_neg hνneg
      have hQp : 0 < Q / p := div_pos hQ hp
      have hpw : 0 < p / w := div_pos hp hw
      have hQp_le : Q / p ≤ 5 / 4 := by
        rw [div_le_iff₀ hp]
        nlinarith [h4Q]
      have hlogQp : Real.log (Q / p) ≤ 1 := by
        have hlog := Real.log_le_sub_one_of_pos hQp
        linarith
      have hratioPW : p / w - 1 = (p - w) / w := by field_simp
      have hlogPW : Real.log (p / w) ≤ (p - w) / w :=
        hratioPW ▸ Real.log_le_sub_one_of_pos hpw
      have hlogsplit : Real.log (Q / w) = Real.log (Q / p) + Real.log (p / w) := by
        rw [Real.log_div hQ.ne' hw.ne', Real.log_div hQ.ne' hp.ne', Real.log_div hp.ne' hw.ne']
        ring
      have hlogQw : Real.log (Q / w) ≤ 1 + (p - w) / w := by
        rw [hlogsplit]
        linarith
      have hlogrev : Real.log (w / Q) = -Real.log (Q / w) := by
        rw [Real.log_div hw.ne' hQ.ne', Real.log_div hQ.ne' hw.ne']
        ring
      have hMw : M / w ≤ 1 / 2 := by
        rw [div_le_iff₀ hw]
        nlinarith [hqM, hqw]
      have hνw : |ν| / w ≤ 1 / 2 :=
        (div_le_div_of_nonneg_right hν hw.le).trans hMw
      have hgrowth : |ν| * ((p - w) / w) ≤ 1 / 2 * (p - w) := by
        have heq : |ν| * ((p - w) / w) = (|ν| / w) * (p - w) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hνw hdelta
      have hprod : |ν| * (1 + (p - w) / w) ≤ M + (p - w) / 2 := by
        have hνM : |ν| ≤ M := hν
        nlinarith [hgrowth]
      have heq : ν * Real.log (w / Q) = |ν| * Real.log (Q / w) := by
        rw [hνabs, hlogrev]
        ring
      have hprod' := mul_le_mul_of_nonneg_left hlogQw (abs_nonneg ν)
      calc ν * Real.log (w / Q)
          = |ν| * Real.log (Q / w) := heq
        _ ≤ |ν| * (1 + (p - w) / w) := hprod'
        _ ≤ M + (p - w) / 2 := hprod
  have hgapn : n * (3 / 4 * (p - w)) ≤ n * (Q - action q δ w) :=
    mul_le_mul_of_nonneg_left hgap (by linarith [hn])
  have hexp : ν * Real.log (w / Q) - n * (Q - action q δ w) ≤ M - (p - w) / 4 := by
    nlinarith [hνlog, hgapn, hn, hdelta]
  have hpow : Real.rpow (w / Q) ν = Real.exp (Real.log (w / Q) * ν) :=
    Real.rpow_def_of_pos hbase ν
  calc Real.rpow (w / Q) ν * Real.exp (-n * (Q - action q δ w))
      = Real.exp (ν * Real.log (w / Q) - n * (Q - action q δ w)) := by
        rw [hpow, ← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (M - (p - w) / 4) := Real.exp_le_exp.mpr hexp
    _ = Real.exp M * Real.exp (-(p - w) / 4) := by
      rw [show M - (p - w) / 4 = M + (-(p - w) / 4) by ring, Real.exp_add]

/-- Along an admitted passage the action stays in `[q, p]`, the slow profiles are
bounded by `e^M` times their amplitudes, the left fast profiles decay like
`e^{-(w - q)/4}` from the inner end and the right ones like `e^{-(p - w)/4}` from
the outer end. Source: 06-additive.tex:71-75,139-157. -/
theorem AddBRoom.profile_bounds {S : AdditiveBSpec} (M : AddBRoom S) {x : Space (bDim S)}
    (hx : x ∈ M.domain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    addBInner S x ≤ addBW S x t ∧ addBW S x t ≤ addBEnd S x ∧
      ‖addBSlow S x t‖ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) * ‖addBChi S x‖ ∧
      ‖addBLeft S x t‖ ≤ ‖addBLeftAmp S x‖ * Real.exp (-(addBW S x t - addBInner S x) / 4) ∧
      ‖addBRight S x t‖ ≤ Real.exp (addBPowerMass (additiveBRoomData S)) * ‖addBRightAmp S x‖ *
        Real.exp (-(addBEnd S x - addBW S x t) / 4) := by
  let D := additiveBRoomData S
  let q := addBInner S x
  let Q := addBOuter S x
  let δ := addBDelta S x
  let p := addBEnd S x
  let w := addBW S x t
  have hmassNonneg : 0 ≤ addBPowerMass D := addBPowerMass_nonneg D
  rcases profileBounds_end_facts M hx with
    ⟨hqM, hq1, hδ, hqp, hactionEnd, h3p, h4Q, hactionGaps⟩
  have hq : 0 < q := by dsimp [q]; linarith
  have hp : 0 < p := lt_trans hq hqp
  have hQ : 0 < Q := by dsimp [Q, q, p] at *; nlinarith
  have hwq : q ≤ w := by
    dsimp [w, q, addBW]
    nlinarith [ht.1, hqp]
  have hwp : w ≤ p := by
    dsimp [w, q, p, addBW]
    nlinarith [ht.2, hqp]
  have hw : 0 < w := lt_of_lt_of_le hq hwq
  have hwmem : w ∈ Icc q p := ⟨hwq, hwp⟩
  obtain ⟨hgapLeft, hgapRight⟩ := hactionGaps w (by simpa [q, p] using hwmem)
  have hslow : ‖addBSlow S x t‖ ≤ Real.exp (addBPowerMass D) * ‖addBChi S x‖ := by
    refine (pi_norm_le_iff_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).2 fun j => ?_
    rw [Real.norm_eq_abs]
    change |slowProfiles S.slow q Q w (addBChi S x) j| ≤ _
    have hmass := profileBounds_slow_mass D j
    have hfactor := profileBounds_slow_factor S.slow q Q p w (addBPowerMass D) j
      hq hQ hw hwq hwp (by simpa [Q, p] using h3p) hmass
    have hbase : 0 < if S.slow.exponent j < 0 then w / q else w / Q := by
      split_ifs <;> positivity
    have hpow : 0 ≤ Real.rpow
        (if S.slow.exponent j < 0 then w / q else w / Q) (S.slow.exponent j : ℝ) :=
      Real.rpow_nonneg hbase.le _
    have hchi : |addBChi S x j| ≤ ‖addBChi S x‖ := by
      have h := norm_le_pi_norm (addBChi S x) j
      rwa [Real.norm_eq_abs] at h
    have hcoord : slowProfiles S.slow q Q w (addBChi S x) j =
        addBChi S x j * Real.rpow
          (if S.slow.exponent j < 0 then w / q else w / Q) (S.slow.exponent j : ℝ) := rfl
    rw [hcoord, abs_mul, abs_of_nonneg hpow]
    calc |addBChi S x j| * Real.rpow
          (if S.slow.exponent j < 0 then w / q else w / Q) (S.slow.exponent j : ℝ)
        ≤ ‖addBChi S x‖ * Real.rpow
            (if S.slow.exponent j < 0 then w / q else w / Q) (S.slow.exponent j : ℝ) :=
          mul_le_mul hchi le_rfl hpow (norm_nonneg _)
      _ ≤ ‖addBChi S x‖ * Real.exp (addBPowerMass D) :=
          mul_le_mul_of_nonneg_left hfactor (norm_nonneg _)
      _ = Real.exp (addBPowerMass D) * ‖addBChi S x‖ := by ring
  have hleft : ‖addBLeft S x t‖ ≤
      ‖addBLeftAmp S x‖ * Real.exp (-(w - q) / 4) := by
    refine (pi_norm_le_iff_of_nonneg
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    change |additiveLeftProfiles S.left S.leftPower q δ w (addBLeftAmp S x) j| ≤ _
    have hmass := profileBounds_left_mass D j
    have hn : 1 ≤ (S.left.weight j : ℝ) := by exact_mod_cast S.left.positive j
    have hfactor := profileBounds_left_factor q δ w (S.leftPower j : ℝ)
      (S.left.weight j : ℝ) (addBPowerMass D) hq hwq hmass hn hqM hgapLeft
    have hpow : 0 ≤ Real.rpow (w / q) (S.leftPower j : ℝ) :=
      Real.rpow_nonneg (div_nonneg hw.le hq.le) _
    have hamp : |addBLeftAmp S x j| ≤ ‖addBLeftAmp S x‖ := by
      have h := norm_le_pi_norm (addBLeftAmp S x) j
      rwa [Real.norm_eq_abs] at h
    have hcoord : additiveLeftProfiles S.left S.leftPower q δ w (addBLeftAmp S x) j =
        addBLeftAmp S x j * Real.rpow (w / q) (S.leftPower j : ℝ) *
          Real.exp (-(S.left.weight j : ℝ) * (action q δ w - q)) := rfl
    rw [hcoord, abs_mul, abs_mul, abs_of_nonneg hpow,
      abs_of_nonneg (Real.exp_pos _).le]
    calc (|addBLeftAmp S x j| * Real.rpow (w / q) (S.leftPower j : ℝ)) *
          Real.exp (-(S.left.weight j : ℝ) * (action q δ w - q))
        ≤ (‖addBLeftAmp S x‖ * Real.rpow (w / q) (S.leftPower j : ℝ)) *
            Real.exp (-(S.left.weight j : ℝ) * (action q δ w - q)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hamp le_rfl hpow (norm_nonneg _)) (Real.exp_pos _).le
      _ = ‖addBLeftAmp S x‖ *
            (Real.rpow (w / q) (S.leftPower j : ℝ) *
              Real.exp (-(S.left.weight j : ℝ) * (action q δ w - q))) := by ring
      _ ≤ ‖addBLeftAmp S x‖ * Real.exp (-(w - q) / 4) :=
          mul_le_mul_of_nonneg_left hfactor (norm_nonneg _)
  have hright : ‖addBRight S x t‖ ≤
      Real.exp (addBPowerMass D) * ‖addBRightAmp S x‖ * Real.exp (-(p - w) / 4) := by
    refine (pi_norm_le_iff_of_nonneg
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (Real.exp_pos _).le)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    change |additiveRightProfiles S.right S.rightPower q Q δ w (addBRightAmp S x) j| ≤ _
    have hmass := profileBounds_right_mass D j
    have hn : 1 ≤ (S.right.weight j : ℝ) := by exact_mod_cast S.right.positive j
    have hfactor := profileBounds_right_factor q Q p δ w (S.rightPower j : ℝ)
      (S.right.weight j : ℝ) (addBPowerMass D) hq hQ hp hwq hwp
      (by simpa [Q, p] using h3p) (by simpa [Q, p] using h4Q) hmass hn hqM hgapRight
    have hpow : 0 ≤ Real.rpow (w / Q) (S.rightPower j : ℝ) :=
      Real.rpow_nonneg (div_nonneg hw.le hQ.le) _
    have hamp : |addBRightAmp S x j| ≤ ‖addBRightAmp S x‖ := by
      have h := norm_le_pi_norm (addBRightAmp S x) j
      rwa [Real.norm_eq_abs] at h
    have hcoord : additiveRightProfiles S.right S.rightPower q Q δ w (addBRightAmp S x) j =
        addBRightAmp S x j * Real.rpow (w / Q) (S.rightPower j : ℝ) *
          Real.exp (-(S.right.weight j : ℝ) * (Q - action q δ w)) := rfl
    rw [hcoord, abs_mul, abs_mul, abs_of_nonneg hpow,
      abs_of_nonneg (Real.exp_pos _).le]
    calc (|addBRightAmp S x j| * Real.rpow (w / Q) (S.rightPower j : ℝ)) *
          Real.exp (-(S.right.weight j : ℝ) * (Q - action q δ w))
        ≤ (‖addBRightAmp S x‖ * Real.rpow (w / Q) (S.rightPower j : ℝ)) *
            Real.exp (-(S.right.weight j : ℝ) * (Q - action q δ w)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hamp le_rfl hpow (norm_nonneg _)) (Real.exp_pos _).le
      _ = ‖addBRightAmp S x‖ *
            (Real.rpow (w / Q) (S.rightPower j : ℝ) *
              Real.exp (-(S.right.weight j : ℝ) * (Q - action q δ w))) := by ring
      _ ≤ ‖addBRightAmp S x‖ *
            (Real.exp (addBPowerMass D) * Real.exp (-(p - w) / 4)) :=
          mul_le_mul_of_nonneg_left hfactor (norm_nonneg _)
      _ = Real.exp (addBPowerMass D) * ‖addBRightAmp S x‖ *
            Real.exp (-(p - w) / 4) := by ring
  exact ⟨by simpa [q, w] using hwq, by simpa [w, p] using hwp,
    by simpa [D] using hslow, by simpa [w, q] using hleft,
    by simpa [D, p, w] using hright⟩

end Hilbert16.PowerAnnuli

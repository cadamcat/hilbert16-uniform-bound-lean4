import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.SideRoomsAtLargerConstant
import Hilbert16.CleanRoom.Tools.JointLawRetunedAngularGeometry
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreePath
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreeRules
/-! # Angular rooms for a retuned free path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Hilbert16.OneRateLayers.PathSupply

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- An earlier tuning decreases each exceptional amplitude and changes
its logarithmic cost by at most the retuning time. Source:
02-flags.tex:288–305,793–834; 03-separation.tex:1092–1103. -/
theorem FreePath.retune_exceptional_bounds (P : FreePath F) (a : ℝ) (after : P.start < a)
    (earlier : a ≤ P.anchor) (delay : ℝ) (paid : P.anchor - a ≤ delay) (j : Fin m) :
    min 1 (Real.log 2) ≤ (P.retune a after).exceptional j ∧
      (P.retune a after).exceptional j ≤ P.exceptional j ∧
      P.exceptional j ≤ (P.retune a after).exceptional j + delay := by
  have wait : 0 ≤ delay := (sub_nonneg.mpr earlier).trans paid
  cases h : P.uncappedAnchor j with
  | none =>
    simp only [FreePath.exceptional, FreePath.retune, FreePath.reanchor, h, Option.map_none]
    exact ⟨min_le_left _ _, le_rfl, le_add_of_nonneg_right wait⟩
  | some x =>
    have positive := P.uncapped_positive j x h
    let r := Real.exp (a - P.anchor)
    have r_pos : 0 < r := Real.exp_pos _
    have r_small : r ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr earlier)
    have delay_exp : 1 ≤ Real.exp delay := Real.one_le_exp wait
    have inverse : 1 ≤ r * Real.exp delay := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have larger : 2 + x ≤ (2 + x * r) * Real.exp delay := by
      nlinarith [mul_le_mul_of_nonneg_left inverse positive.le]
    have monotone : 2 + x * r ≤ 2 + x := by
      nlinarith [mul_le_mul_of_nonneg_left r_small positive.le]
    simp only [FreePath.exceptional, FreePath.retune, FreePath.reanchor, h, Option.map_some]
    change min 1 (Real.log 2) ≤ Real.log (2 + x * r) ∧
      Real.log (2 + x * r) ≤ Real.log (2 + x) ∧ Real.log (2 + x) ≤ Real.log (2 + x * r) + delay
    refine ⟨(min_le_right _ _).trans (Real.log_le_log (by norm_num) (le_add_of_nonneg_right (mul_nonneg positive.le r_pos.le))),
      Real.log_le_log (by positivity) monotone, ?_⟩
    have compare := Real.log_le_log (by positivity : 0 < 2 + x) larger
    rwa [Real.log_mul (by positivity : 2 + x * r ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at compare

theorem FreePath.retune_enteringExceptional_bounds (P : FreePath F) (a : ℝ) (after : P.start < a)
    (earlier : a ≤ P.anchor) (delay : ℝ) (paid : P.anchor - a ≤ delay) (j : Fin m) (positive : 0 < j.val) :
    min 1 (Real.log 2) ≤ (P.retune a after).enteringExceptional j ∧
      (P.retune a after).enteringExceptional j ≤ P.enteringExceptional j ∧
      P.enteringExceptional j ≤ (P.retune a after).enteringExceptional j + delay := by
  simpa only [FreePath.enteringExceptional, dite_eq_left positive] using
    P.retune_exceptional_bounds a after earlier delay paid ⟨j.val - 1, by omega⟩

theorem FreePath.enteringExceptional_le_retune_mul (P : FreePath F) (a : ℝ) (after : P.start < a)
    (earlier : a ≤ P.anchor) (delay : ℝ) (paid : P.anchor - a ≤ delay) (j : Fin m) :
    P.enteringExceptional j ≤ (1 + delay / min 1 (Real.log 2)) * (P.retune a after).enteringExceptional j := by
  by_cases positive : 0 < j.val
  · have bounds := P.retune_enteringExceptional_bounds a after earlier delay paid j positive
    let c := min 1 (Real.log 2)
    have c_pos : 0 < c := lt_min one_pos (Real.log_pos (by norm_num))
    have wait : 0 ≤ delay := (sub_nonneg.mpr earlier).trans paid
    have add := mul_le_mul_of_nonneg_left bounds.1 (div_nonneg wait c_pos.le)
    change delay / c * c ≤ _ at add
    rw [div_mul_cancel₀ _ c_pos.ne'] at add
    linarith only [bounds.2.2, add, one_mul ((P.retune a after).enteringExceptional j),
      add_mul 1 (delay / c) ((P.retune a after).enteringExceptional j)]
  · simp [FreePath.enteringExceptional, positive]

/-- Retune a complete geometry to an earlier anchor within a fixed
allowance. Shrink the outward side widths in proportion to the
constant that pays the new exceptional bounds. The retuning does not
move any good or side contour.
Source: 02-flags.tex:288–305,581–630,793–834;
03-separation.tex:91–112,142–172,1092–1103. -/
theorem AngularGeometry.exists_retuneEarlier (G : AngularGeometry P)
    (a : ℝ) (after : P.start < a) (earlier : a ≤ P.anchor) (delay : ℝ) (paid : P.anchor - a ≤ delay) :
    let mass := Real.exp delay * (1 + delay / min 1 (Real.log 2)) * G.constant
    ∃ B : AngularGeometry (P.retune a after),
      B.sideDefining = G.sideDefining ∧ B.constant = mass ∧ B.commonStart = G.commonStart ∧ B.sideWeight = G.sideWeight ∧
      B.sidePower = G.sidePower ∧ B.epsilon = G.epsilon ∧ B.error = G.error ∧ B.jetOrder = G.jetOrder ∧
      B.polylogPower = G.polylogPower ∧ B.bufferPower = G.bufferPower ∧
      (∀ sign j, (B.room sign j).domain ⊆ (G.room sign j).domain) ∧
      ∀ sign j,
        (B.determination sign j).logarithm = (G.determination sign j).logarithm ∧
        (B.determination sign j).background = (G.determination sign j).background ∧
        (B.room sign j).lower = (G.room sign j).lower ∧ (B.room sign j).good = (G.room sign j).good ∧
        (B.room sign j).side = (G.room sign j).side ∧ (B.room sign j).collarWidth = (G.room sign j).collarWidth ∧
        (∀ u, (B.room sign j).sideWidth u = G.constant / mass * (G.room sign j).sideWidth u) ∧
        ∀ u, (B.room sign j).upper u =
          (G.room sign j).side u + G.constant / mass * ((G.room sign j).upper u - (G.room sign j).side u) := by
  let c := min 1 (Real.log 2)
  have c_pos : 0 < c := lt_min one_pos (Real.log_pos (by norm_num))
  have wait : 0 ≤ delay := (sub_nonneg.mpr earlier).trans paid
  let mass := Real.exp delay * (1 + delay / c) * G.constant
  have bigE : 1 ≤ Real.exp delay := Real.one_le_exp wait
  have more : 1 ≤ 1 + delay / c := by linarith [div_nonneg wait c_pos.le]
  have payRatio : Real.exp delay * G.constant ≤ mass := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left more (Real.exp_pos delay).le) G.constant_positive.le
    simpa only [mul_one] using h
  have expPays : G.constant ≤ Real.exp delay * G.constant := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right bigE G.constant_positive.le
  have big : G.constant ≤ mass := expPays.trans payRatio
  obtain ⟨H, defining, constant, start, det, side, power, angle, error, order, logPower, buffer, inside, bands⟩ :=
    AngularGeometry.enlargeConstant_retainingSide G mass big
  let T := P.retune a after
  have upper sign (j : Fin m) (positiveIndex : 0 < j.val) z (present : z ∈ (H.room sign j).domain) :
      Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ z.re) ≤
        H.constant * T.enteringExceptional j + H.error.value z.re * ((H.determination sign j).scale j z).re := by
    have bounds := P.retune_enteringExceptional_bounds a after earlier delay paid j positiveIndex
    change c ≤ T.enteringExceptional j ∧ T.enteringExceptional j ≤ P.enteringExceptional j ∧
      P.enteringExceptional j ≤ T.enteringExceptional j + delay at bounds
    have moreLoss := P.enteringExceptional_le_retune_mul a after earlier delay paid j
    have cover : G.constant * (1 + delay / c) ≤ H.constant := by
      rw [constant]
      dsimp [mass]
      nlinarith [mul_le_mul_of_nonneg_right bigE (mul_nonneg (by linarith : 0 ≤ 1 + delay / c) G.constant_positive.le)]
    have estimate := G.exceptional_speed_bound sign j positiveIndex z (inside sign j present)
    rw [error, det]
    exact estimate.trans (add_le_add_left
      ((mul_le_mul_of_nonneg_left moreLoss G.constant_positive.le).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right cover (c_pos.le.trans bounds.1))) _)
  have lower sign (j : Fin m) (positiveIndex : 0 < j.val) u
      (past : (H.room sign j).start < u) (exceptional : H.constant < T.enteringExceptional j) :
      Real.exp (T.enteringExceptional j) * Real.exp (u - a) / H.constant ≤
        P.rate ⟨j.val - 1, by omega⟩ u := by
    have bounds := P.retune_enteringExceptional_bounds a after earlier delay paid j positiveIndex
    change c ≤ T.enteringExceptional j ∧ T.enteringExceptional j ≤ P.enteringExceptional j ∧
      P.enteringExceptional j ≤ T.enteringExceptional j + delay at bounds
    have oldPast : (G.room sign j).start < u := by
      rw [H.common_start sign j, start, ← G.common_start sign j] at past
      exact past
    have old := G.exceptional_large_speed sign j positiveIndex u oldPast
      ((big.trans_eq constant.symm).trans_lt (exceptional.trans_le bounds.2.1))
    have moved : Real.exp (u - a) ≤ Real.exp (u - P.anchor) * Real.exp delay := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      _ ≤ Real.exp (P.enteringExceptional j) * (Real.exp (u - P.anchor) * Real.exp delay) / H.constant :=
        div_le_div_of_nonneg_right
          (mul_le_mul (Real.exp_le_exp.mpr bounds.2.1) moved (Real.exp_pos _).le (Real.exp_pos _).le)
          H.constant_positive.le
      _ ≤ Real.exp (P.enteringExceptional j) * (Real.exp (u - P.anchor) * Real.exp delay) /
            (Real.exp delay * G.constant) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (Real.exp_pos _) G.constant_positive)
          (payRatio.trans_eq constant.symm)
      _ = Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / G.constant := by
        field_simp [Real.exp_ne_zero, G.constant_positive.ne']
      _ ≤ _ := old
  let V : AngularGeometry T := H.retuneOfExceptionalBounds a after T.uncappedAnchor T.uncapped_positive upper lower
  refine ⟨V, defining, constant, start, side, power, angle, error, order, logPower, buffer, inside, ?_⟩
  intro sign j
  exact ⟨by change (H.determination sign j).logarithm = _; rw [det],
    by change (H.determination sign j).background = _; rw [det], bands sign j⟩

#print axioms FreePath.retune_exceptional_bounds
#print axioms FreePath.retune_enteringExceptional_bounds
#print axioms FreePath.enteringExceptional_le_retune_mul
#print axioms AngularGeometry.exists_retuneEarlier

end Hilbert16.Blueprint

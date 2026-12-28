import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.SideRoomsAtLargerConstant
import Hilbert16.CleanRoom.Tools.JointLawRetunedAngularGeometry
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreeRules
import Hilbert16.CleanRoom.Tools.JointLawRetunedNativeGeometry
/-! # Sample geometry on the original free path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Hilbert16.OneRateLayers.PathSupply

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

/-- In an admitted trial with an earlier numerical tuning, restoring the
original amplitudes and anchor increases the exceptional costs by a
bounded ratio. The exponential appearing in the lower speed bound
decreases, because the later anchor pays the change of amplitude.
Source: 02-flags.tex:288–305,793–834; 03-separation.tex:91–112,1092–1103. -/
theorem FreePath.originalExceptional_of_retuned
    (after : P.start < Q.anchor) (earlier : Q.anchor ≤ P.anchor)
    (delay : ℝ) (paid : P.anchor - Q.anchor ≤ delay)
    (uncapped : Q.uncappedAnchor = (P.retune Q.anchor after).uncappedAnchor)
    (j : Fin m) (positiveIndex : 0 < j.val) :
    Q.enteringExceptional j ≤ P.enteringExceptional j ∧
      P.enteringExceptional j ≤ (1 + delay / min 1 (Real.log 2)) * Q.enteringExceptional j ∧
      ∀ u, Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) ≤
        Real.exp (Q.enteringExceptional j) * Real.exp (u - Q.anchor) := by
  let T := P.retune Q.anchor after
  have cost : Q.enteringExceptional j = T.enteringExceptional j := by
    simp only [FreePath.enteringExceptional, dite_eq_left positiveIndex, FreePath.exceptional]
    rw [uncapped]
  have bounds := P.retune_enteringExceptional_bounds Q.anchor after earlier (P.anchor - Q.anchor)
    le_rfl j positiveIndex
  have ratio := P.enteringExceptional_le_retune_mul Q.anchor after earlier delay paid j
  refine ⟨cost.trans_le bounds.2.1, ?_, ?_⟩
  · rw [cost]
    exact ratio
  · intro u
    rw [← Real.exp_add, ← Real.exp_add, cost]
    exact Real.exp_le_exp.mpr (by linarith only [bounds.2.2])

/-- Read the native angular rooms with the original free path.
The earlier numerical tuning remains available on the native side
of the comparison. The returned geometry uses the original path and
keeps the native starts, contours and determinations on its smaller rooms.
Source: 02-flags.tex:288–305,581–630,793–834;
03-separation.tex:91–112,142–172,1092–1103; 04-calculus.tex:695–713. -/
theorem AngularGeometry.exists_onOriginalSamplePath (G : AngularGeometry Q)
    (free : P.freeLog = Q.freeLog) (reference : P.referenceLog = Q.referenceLog)
    (start : P.start ≤ G.commonStart) (range : ∀ sign j, (G.room sign j).domain ⊆ P.domain)
    (after : P.start < Q.anchor) (earlier : Q.anchor ≤ P.anchor)
    (delay : ℝ) (paid : P.anchor - Q.anchor ≤ delay)
    (uncapped : Q.uncappedAnchor = (P.retune Q.anchor after).uncappedAnchor) :
    let ratio := 1 + delay / min 1 (Real.log 2)
    ∃ B : AngularGeometry P, B.sideDefining = G.sideDefining ∧
      B.constant = ratio * G.constant ∧ B.commonStart = G.commonStart ∧
      B.sideWeight = G.sideWeight ∧ B.sidePower = G.sidePower ∧ B.epsilon = G.epsilon ∧ B.error = G.error ∧
      B.jetOrder = G.jetOrder ∧ B.polylogPower = G.polylogPower ∧ B.bufferPower = G.bufferPower ∧
      ∀ sign j, (B.room sign j).domain ⊆ (G.room sign j).domain ∧
        (B.determination sign j).logarithm = (G.determination sign j).logarithm ∧
        (B.determination sign j).background = (G.determination sign j).background ∧
        (B.room sign j).lower = (G.room sign j).lower ∧
        (B.room sign j).good = (G.room sign j).good ∧ (B.room sign j).side = (G.room sign j).side ∧
        (B.room sign j).collarWidth = (G.room sign j).collarWidth := by
  let c := min 1 (Real.log 2)
  let r := 1 + delay / c
  have delay_nonnegative : 0 ≤ delay := (sub_nonneg.mpr earlier).trans paid
  have c_pos : 0 < c := lt_min one_pos (Real.log_pos (by norm_num))
  have ratio : 1 ≤ r := by
    dsimp [r]
    linarith [div_nonneg delay_nonnegative c_pos.le]
  have large : G.constant ≤ r * G.constant := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ratio G.constant_positive.le
  obtain ⟨H, defining, mass, Hstart, chart, weight, power, angle, error, order, logPower, buffer, inside, contour⟩ :=
    AngularGeometry.enlargeConstant_retainingSide G (r * G.constant) large
  have upper sign (j : Fin m) (positiveIndex : 0 < j.val) z (present : z ∈ (H.room sign j).domain) :
      Real.log (2 + Q.rate ⟨j.val - 1, by omega⟩ z.re) ≤
        H.constant * P.enteringExceptional j + H.error.value z.re * ((H.determination sign j).scale j z).re := by
    have read := FreePath.originalExceptional_of_retuned after earlier delay paid uncapped j positiveIndex
    have estimate := G.exceptional_speed_bound sign j positiveIndex z (inside sign j present)
    have larger := mul_le_mul (large.trans_eq mass.symm) read.1
      (Q.enteringExceptional_nonnegative j) H.constant_positive.le
    rw [error, chart]
    exact estimate.trans (add_le_add_left larger _)
  have lower sign (j : Fin m) (positiveIndex : 0 < j.val) u
      (past : (H.room sign j).start < u) (exceptional : H.constant < P.enteringExceptional j) :
      Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / H.constant ≤
        Q.rate ⟨j.val - 1, by omega⟩ u := by
    have read := FreePath.originalExceptional_of_retuned after earlier delay paid uncapped j positiveIndex
    have oldPast : (G.room sign j).start < u := by
      rwa [H.common_start sign j, Hstart, ← G.common_start sign j] at past
    have activate : G.constant < Q.enteringExceptional j :=
      lt_of_mul_lt_mul_left ((mass.symm.trans_lt exceptional).trans_le read.2.1)
        (zero_le_one.trans ratio)
    have estimate := G.exceptional_large_speed sign j positiveIndex u oldPast activate
    exact ((div_le_div_of_nonneg_right (read.2.2 u) H.constant_positive.le).trans
      (div_le_div_of_nonneg_left (by positivity) G.constant_positive (large.trans_eq mass.symm))).trans estimate
  let B := H.onSharedFreeFunctions free reference (start.trans_eq Hstart.symm)
    (fun sign j => (inside sign j).trans (range sign j)) upper lower
  refine ⟨B, defining, mass, Hstart, weight, power, angle, error, order, logPower, buffer, ?_⟩
  intro sign j
  obtain ⟨lowerEq, good, side, collar, _, _⟩ := contour sign j
  exact ⟨inside sign j, congrArg (fun det => (det sign j).logarithm) chart,
    congrArg (fun det => (det sign j).background) chart, lowerEq, good, side, collar⟩

#print axioms FreePath.originalExceptional_of_retuned
#print axioms AngularGeometry.exists_onOriginalSamplePath

end Hilbert16.Blueprint

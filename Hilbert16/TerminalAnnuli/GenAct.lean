import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.ShortAdm
import Hilbert16.TerminalAnnuli.ShortAvoid
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.StepAct
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepOp
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Completeness, admission and avoidance of margin towers

The margin tower of a stepped passage is positive-margin complete. At a
system point whose bundle values form an admitted room point, under explicit
numerical fits of the step box and the exponential radius, all margins are
positive. Margins whose bundle avoids a coordinate avoid it too. Fits exist
for rooms with state room to spare.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {S : MixedSpec} {Dm c : ℕ} {Qc : Fin c → PrimitiveCall Dm}
variable (T : TowerData Qc S) (B : StepBox S) (N : ℕ)

/-- The tower is positive-margin complete. -/
theorem gV_complete (hN : 0 < N) (zs : ℕ → Space Dm) (b : Space Dm)
    (hlim : Tendsto zs atTop (𝓝 b))
    (hu : ∀ ι, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (uM T B N ι).eval (zs n))
    (hneg : ∀ m, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (inNeg T B N m).eval (zs n))
    (hpos : ∀ m, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (inPos T B N m).eval (zs n)) :
    b ∈ gV T B N N := by
  have hU : b ∈ gU T B N := fun ι =>
    pos_of_limit ((uM_cont T B N hN ι).continuousAt) hlim (hu ι)
  have key : ∀ m ≤ N, b ∈ gV T B N m := by
    intro m
    induction m with
    | zero => intro _; rw [gV_zero]; exact hU
    | succ m ih =>
        intro hmle
        have hm : m < N := hmle
        have hb := ih hm.le
        have hreg := (gV_reg T B N hN m hm.le).2 b hb
        have hit : ContinuousAt (fun z => ((iterExprX B T.G T.R T.hR N m)).eval z) b :=
          (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ hreg).continuousAt
        have cN : ContinuousAt (fun z => (inNeg T B N ⟨m, hm⟩).eval z) b := by
          have e : (fun z => (inNeg T B N ⟨m, hm⟩).eval z) = fun z =>
              1 + -1 * ((((iterExprX B T.G T.R T.hR N m)).eval z - S.stateCenter) / B.wZ) := by
            funext z
            simp only [inNeg, mInputNegX_eval, inputX_eval]
          rw [e]
          exact continuousAt_const.add (continuousAt_const.mul
            ((hit.sub continuousAt_const).div_const _))
        have cP : ContinuousAt (fun z => (inPos T B N ⟨m, hm⟩).eval z) b := by
          have e : (fun z => (inPos T B N ⟨m, hm⟩).eval z) = fun z =>
              1 + ((((iterExprX B T.G T.R T.hR N m)).eval z - S.stateCenter) / B.wZ) := by
            funext z
            simp only [inPos, mInputPosX_eval, inputX_eval]
          rw [e]
          exact continuousAt_const.add ((hit.sub continuousAt_const).div_const _)
        refine ⟨hU, fun m' hm' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with h' | h'
        · exact hb.2 m' h'
        · have : m' = ⟨m, hm⟩ := Fin.ext h'
          subst this
          exact ⟨pos_of_limit cN hlim (hneg _), pos_of_limit cP hlim (hpos _)⟩
  exact key N le_rfl

/-- The input margins are regular on the top level. -/
theorem inputs_regular (hN : 0 < N) (z : Space Dm) (hz : z ∈ gV T B N N) (m : Fin N) :
    (inNeg T B N m).RegularAt z ∧ (inPos T B N m).RegularAt z := by
  have h := (gV_reg T B N hN m.val m.isLt.le).2 z (gV_anti T B N m.isLt.le hz)
  exact ⟨negOne_reg (inputX_regular B _ z h), posOne_reg (inputX_regular B _ z h)⟩

/-- Numerical fits of the step box and the exponential radius to a room and a
length bound. -/
structure GFit (M : MixedRoom S) (Lmax : ℝ) (R : ℝ) : Prop where
  N_pos : 0 < N
  len : Lmax ≤ N * B.wL
  slope : M.maxSlope * Lmax ≤ N * B.wW
  amp : M.amp ≤ B.wE
  param : M.pSlack ≤ B.wP
  state : M.inRad + (S.stateRadius - M.inRad) / 4 ≤ B.wZ
  rateL : ∀ l : Fin S.left.count, (|(S.left.intercept l : ℝ)| +
    |(S.left.slope l : ℝ)| * M.maxSlope) * Lmax < R
  rateR : ∀ l : Fin S.right.count, (|(S.right.intercept l : ℝ)| +
    |(S.right.slope l : ℝ)| * M.maxSlope) * Lmax < R

/-- At an admitted room point all margins of the tower are positive. -/
theorem gV_actual (M : MixedRoom S) (Lmax : ℝ) (hfit : GFit B N M Lmax T.R) (z : Space Dm)
    (hX : bundleRoom T.G z ∈ M.domain) (hLen : sLen S (bundleRoom T.G z) < Lmax)
    (hdrift : ∀ l, |(T.DR l).eval z| < T.R) : z ∈ gV T B N N := by
  have hX' := hX
  obtain ⟨hL0, hW0, hWs, -⟩ := hX'
  have hL0' : 0 < sLen S (bundleRoom T.G z) := hL0
  have hW0' : 0 < sSl S (bundleRoom T.G z) := hW0
  have hWs' : sSl S (bundleRoom T.G z) < M.maxSlope * sLen S (bundleRoom T.G z) := hWs
  have hms : 0 < M.maxSlope := by linarith [M.maxSlope_large, S.slopeLimit_nonnegative]
  have hLE : T.G.LE.eval z = sLen S (bundleRoom T.G z) := (bundleLen T.G z).symm
  have hWE : T.G.WE.eval z = sSl S (bundleRoom T.G z) := (bundleSlope T.G z).symm
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hfit.N_pos
  have hact : ∀ m < N, ActMargins B T.G T.R T.hR N m z := by
    intro m hm
    refine actMargins M B T.G T.R T.hR N hfit.N_pos z hX ?_ ?_ hfit.amp hfit.param hfit.state m hm
    · exact lt_of_lt_of_le hLen hfit.len
    · exact le_trans (mul_le_mul_of_nonneg_left hLen.le hms.le) hfit.slope
  have hfL : ∀ m : Fin N, |(-((m : ℝ) / (N : ℝ)))| ≤ 1 := by
    intro m
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_one hNpos]
    exact_mod_cast m.isLt.le
  have hfR : ∀ m : Fin N, |(-(1 - ((m : ℝ) + 1) / (N : ℝ)))| ≤ 1 := by
    intro m
    have h1 : ((m : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast m.isLt
    have h2 : 0 ≤ ((m : ℝ) + 1) / N := by positivity
    rw [abs_neg, abs_le]
    constructor <;> linarith
  have hrL : ∀ (m : Fin N) l, |((rateLeftX T.G N m.val l)).eval z| < T.R := by
    intro m l
    rw [rateLeftX_eval, hLE, hWE]
    exact rate_abs_lt hL0' hLen hW0' hWs' (hfL m) (hfit.rateL l)
  have hrR : ∀ (m : Fin N) l, |((rateRightX T.G N m.val l)).eval z| < T.R := by
    intro m l
    rw [rateRightX_eval, hLE, hWE]
    exact rate_abs_lt hL0' hLen hW0' hWs' (hfR m) (hfit.rateR l)
  have h0 := hact 0 hfit.N_pos
  have hU : z ∈ gU T B N := by
    rintro (l | l | ml | ml | ml | ml | u | u | u | u | ml | ml | ml | ml | l | l)
    · simp only [uM, negOne_eval, TerminalExpression.eval]
      exact (ratePairs_of_abs T.hR (hdrift l)).1
    · simp only [uM, posOne_eval, TerminalExpression.eval]
      exact (ratePairs_of_abs T.hR (hdrift l)).2
    · simp only [uM]; rw [mRateLNeg_eval]; exact (ratePairs_of_abs T.hR (hrL ml.1 ml.2)).1
    · simp only [uM]; rw [mRateLPos_eval]; exact (ratePairs_of_abs T.hR (hrL ml.1 ml.2)).2
    · simp only [uM]; rw [mRateRNeg_eval]; exact (ratePairs_of_abs T.hR (hrR ml.1 ml.2)).1
    · simp only [uM]; rw [mRateRPos_eval]; exact (ratePairs_of_abs T.hR (hrR ml.1 ml.2)).2
    · exact h0.len.1
    · exact h0.len.2
    · exact h0.slope.1
    · exact h0.slope.2
    · exact ((hact ml.1.val ml.1.isLt).left ml.2).1
    · exact ((hact ml.1.val ml.1.isLt).left ml.2).2
    · exact ((hact ml.1.val ml.1.isLt).right ml.2).1
    · exact ((hact ml.1.val ml.1.isLt).right ml.2).2
    · exact (h0.param l).1
    · exact (h0.param l).2
  exact ⟨hU, fun m _ => (hact m.val m.isLt).input⟩

/-- Margins of a bundle avoiding a coordinate avoid it. -/
theorem uM_avoid (hN : 0 < N) {s : Fin Dm} (hG : BundleAvoids T.G s)
    (hD : ∀ l, AvoidsCoord (T.DR l) s) (ι) : AvoidsCoord (uM T B N ι) s := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  intro x y hxy
  have hL := hG.len x y hxy
  have hW := hG.slope x y hxy
  have hE := fun l => hG.left l x y hxy
  have hH := fun l => hG.right l x y hxy
  have hP := fun l => hG.param l x y hxy
  have hDr := fun l => hD l x y hxy
  rcases ι with (l | l | ml | ml | ml | ml | u | u | u | u | ml | ml | ml | ml | l | l)
  · simp only [uM, negOne_eval, TerminalExpression.eval, hDr l]
  · simp only [uM, posOne_eval, TerminalExpression.eval, hDr l]
  · simp only [uM, mRateLNeg_eval, rateLeftX_eval, hL, hW]
  · simp only [uM, mRateLPos_eval, rateLeftX_eval, hL, hW]
  · simp only [uM, mRateRNeg_eval, rateRightX_eval, hL, hW]
  · simp only [uM, mRateRPos_eval, rateRightX_eval, hL, hW]
  · simp only [uM, mLenNegX_eval, lenX_eval B _ N hNr, hL]
  · simp only [uM, mLenPosX_eval, lenX_eval B _ N hNr, hL]
  · simp only [uM, mSlopeNegX_eval, slopeX_eval B _ N hNr, hW]
  · simp only [uM, mSlopePosX_eval, slopeX_eval B _ N hNr, hW]
  · simp only [uM, mLeftNegX_eval, leftX_eval, rateLeftX_eval, hL, hW, hE ml.2]
  · simp only [uM, mLeftPosX_eval, leftX_eval, rateLeftX_eval, hL, hW, hE ml.2]
  · simp only [uM, mRightNegX_eval, rightX_eval, rateRightX_eval, hL, hW, hH ml.2]
  · simp only [uM, mRightPosX_eval, rightX_eval, rateRightX_eval, hL, hW, hH ml.2]
  · simp only [uM, mParamNegX_eval, paramX_eval, hP l]
  · simp only [uM, mParamPosX_eval, paramX_eval, hP l]

theorem inputs_avoid (hN : 0 < N) {s : Fin Dm} (hG : BundleAvoids T.G s) (m : Fin N) :
    AvoidsCoord (inNeg T B N m) s ∧ AvoidsCoord (inPos T B N m) s := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hI := iterExprX_avoid B hG T.R T.hR N hNr m.val
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
  · simp only [inNeg, mInputNegX_eval, inputX_eval, hI x y hxy]
  · simp only [inPos, mInputPosX_eval, inputX_eval, hI x y hxy]

/-- Fits exist for fitted rooms, with the radius above any given bound. -/
theorem exists_gFit (M : MixedRoom S) (Lmax R0 : ℝ) (hL : 0 < Lmax) (h0 : 0 ≤ R0)
    (hfit : RoomFit M) : ∃ (B : StepBox S) (N : ℕ) (R : ℝ), R0 < R ∧ GFit B N M Lmax R := by
  have hSR := S.stateRadius_positive
  have hin0 := M.inRad_pos
  set ζ := (M.inRad + (S.stateRadius - M.inRad) / 4 + S.stateRadius / 2) / 2
  have hfi := hfit.inRad
  have hζlo : M.inRad + (S.stateRadius - M.inRad) / 4 ≤ ζ := by simp only [ζ]; linarith
  have hζ0 : 0 < ζ := by simp only [ζ]; linarith
  have hζS : 2 * ζ < S.stateRadius := by simp only [ζ]; linarith
  obtain ⟨N, hN, B, hwL, hwW, hwE, hwZ, hwP⟩ := exists_step_box M Lmax ζ hL hζ0 hζS hfit.pSlack
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set tL : Fin S.left.count → ℝ := fun l => (|(S.left.intercept l : ℝ)| +
    |(S.left.slope l : ℝ)| * M.maxSlope) * Lmax
  set tR : Fin S.right.count → ℝ := fun l => (|(S.right.intercept l : ℝ)| +
    |(S.right.slope l : ℝ)| * M.maxSlope) * Lmax
  have hms : 0 < M.maxSlope := by linarith [M.maxSlope_large, S.slopeLimit_nonnegative]
  have htL : ∀ l, 0 ≤ tL l := fun l => by simp only [tL]; positivity
  have htR : ∀ l, 0 ≤ tR l := fun l => by simp only [tR]; positivity
  have hsL := Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => htL l)
  have hsR := Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => htR l)
  refine ⟨B, N, 1 + R0 + ∑ l, tL l + ∑ l, tR l, by linarith, ⟨hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hwL]; field_simp; rfl
  · rw [hwW]; field_simp; rfl
  · rw [hwE]
  · rw [hwP]
  · rw [hwZ]; exact hζlo
  · intro l
    have := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => htL l) (Finset.mem_univ l)
    show tL l < _
    linarith
  · intro l
    have := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => htR l) (Finset.mem_univ l)
    show tR l < _
    linarith

#print axioms gV_complete
#print axioms gV_actual
#print axioms exists_gFit

end Hilbert16.TerminalAnnuli

import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepIdentity
import Hilbert16.TerminalAnnuli.StepOp
/-!
# Step margins at admitted room points

When the bundle values form an admitted room point, every step of the
passage lies in the smaller step box. Hence all substituted pair margins and
all input margins of the nested transfer expression are positive there.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {S : MixedSpec} {D c : ℕ} {P : Fin c → PrimitiveCall D}

theorem pairs_of_abs_lt_one {t : ℝ} (h : |t| < 1) : 0 < 1 + -1 * t ∧ 0 < 1 + t := by
  rw [abs_lt] at h
  constructor <;> linarith [h.1, h.2]

/-- Margins of a passage at an admitted room point. -/
structure ActMargins (B : StepBox S) (G : StepBundle P S) (R : ℝ) (hR : 0 < R) (N k : ℕ)
    (z : Space D) : Prop where
  len : 0 < ((mLenNegX (P := P) B G N)).eval z ∧ 0 < ((mLenPosX (P := P) B G N)).eval z
  slope : 0 < ((mSlopeNegX (P := P) B G N)).eval z ∧ 0 < ((mSlopePosX (P := P) B G N)).eval z
  left : ∀ j, 0 < ((mLeftNegX (P := P) B G R hR N k j)).eval z ∧
    0 < ((mLeftPosX (P := P) B G R hR N k j)).eval z
  right : ∀ j, 0 < ((mRightNegX (P := P) B G R hR N k j)).eval z ∧
    0 < ((mRightPosX (P := P) B G R hR N k j)).eval z
  input : 0 < ((mInputNegX (P := P) B G R hR N k)).eval z ∧
    0 < ((mInputPosX (P := P) B G R hR N k)).eval z
  param : ∀ j, 0 < ((mParamNegX (P := P) B G j)).eval z ∧
    0 < ((mParamPosX (P := P) B G j)).eval z

/-- At an admitted room point every level of the passage has positive
margins. -/
theorem actMargins (M : MixedRoom S) (B : StepBox S) (G : StepBundle P S) (R : ℝ)
    (hR : 0 < R) (N : ℕ) (hN : 0 < N) (z : Space D) (hx : bundleRoom G z ∈ M.domain)
    (hL : sLen S (bundleRoom G z) < N * B.wL)
    (hW : M.maxSlope * sLen S (bundleRoom G z) ≤ N * B.wW)
    (hE : M.amp ≤ B.wE) (hP : M.pSlack ≤ B.wP)
    (hζ : M.inRad + (S.stateRadius - M.inRad) / 4 ≤ B.wZ)
    (k : ℕ) (hk : k < N) : ActMargins B G R hR N k z := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set X := bundleRoom G z with hX
  have hcen : ∀ m ≤ N, |M.solution X ((m : ℝ) / N) - S.stateCenter| < B.wZ := by
    intro m hm
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have ht : ((m : ℝ) / N) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hNpos]
      exact_mod_cast hm
    exact lt_of_lt_of_le (M.solution_center X hx _ ht) hζ
  have hsmall : ∀ m < N, stepPt N X m (M.solution X ((m : ℝ) / N)) ∈ B.small := fun m hm =>
    stepPt_small M B N hN X hx m hm _ hL hW hE (hcen m hm.le) hP
  have hbig : ∀ m < N, stepPt N X m (M.solution X ((m : ℝ) / N)) ∈ B.big := fun m hm =>
    B.small_subset (hsmall m hm)
  have hiter : ((iterExprX (P := P) B G R hR N k)).eval z = M.solution X ((k : ℝ) / N) := by
    rw [iterExprX_eval B G R hR N hNr z k]
    exact stepIter_eq M B N hN X hx hbig k hk.le
  have hball : ‖B.scale (stepPt N X k (M.solution X ((k : ℝ) / N)))‖ < 1 :=
    (B.scale_norm_lt_one_iff _).mpr (hsmall k hk)
  obtain ⟨h1, h2, h3, h4, _, h6⟩ := (mixed_norm_lt_iff _ one_pos).mp hball
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mLenNegX_eval, mLenPosX_eval, lenX_eval B G.LE N hNr z]
    rw [subLenX] at h1
    exact pairs_of_abs_lt_one h1
  · rw [mSlopeNegX_eval, mSlopePosX_eval, slopeX_eval B G.WE N hNr z]
    rw [subSlopeX] at h2
    exact pairs_of_abs_lt_one h2
  · intro j
    have hj : |sE S (B.scale (stepPt N X k (M.solution X ((k : ℝ) / N)))) j| < 1 :=
      lt_of_le_of_lt (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ j) h3
    rw [subLeftX] at hj
    rw [mLeftNegX_eval, mLeftPosX_eval, leftX_eval, rateLeftX_eval]
    have e : (G.EE j).eval z * (Real.exp (((S.left.intercept j : ℝ) * G.LE.eval z +
        (S.left.slope j : ℝ) * G.WE.eval z) * (-((k : ℝ) / (N : ℝ)))) * B.wE⁻¹) =
        B.wE⁻¹ * ((G.EE j).eval z * Real.exp (-((S.left.intercept j : ℝ) *
        G.LE.eval z + (S.left.slope j : ℝ) * G.WE.eval z) * ((k : ℝ) / (N : ℝ)))) := by
      ring_nf
    rw [e]
    exact pairs_of_abs_lt_one hj
  · intro j
    have hj : |sH S (B.scale (stepPt N X k (M.solution X ((k : ℝ) / N)))) j| < 1 :=
      lt_of_le_of_lt (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ j) h4
    rw [subRightX] at hj
    rw [mRightNegX_eval, mRightPosX_eval, rightX_eval, rateRightX_eval]
    have e : (G.HE j).eval z * (Real.exp (((S.right.intercept j : ℝ) * G.LE.eval z +
        (S.right.slope j : ℝ) * G.WE.eval z) * (-(1 - ((k : ℝ) + 1) / (N : ℝ)))) * B.wE⁻¹) =
        B.wE⁻¹ * ((G.HE j).eval z * Real.exp (-((S.right.intercept j : ℝ) *
        G.LE.eval z + (S.right.slope j : ℝ) * G.WE.eval z) * (1 - ((k : ℝ) + 1) / (N : ℝ)))) := by
      ring_nf
    rw [e]
    exact pairs_of_abs_lt_one hj
  · rw [mInputNegX_eval, mInputPosX_eval, inputX_eval, hiter]
    have hw : 0 < B.wZ := B.wZ_pos
    have h := hcen k hk.le
    have h' : |(M.solution X ((k : ℝ) / N) - S.stateCenter) / B.wZ| < 1 := by
      rw [abs_div, abs_of_pos hw, div_lt_one hw]
      exact h
    exact pairs_of_abs_lt_one h'
  · intro j
    have hj : |sPar S (B.scale (stepPt N X k (M.solution X ((k : ℝ) / N)))) j| < 1 :=
      lt_of_le_of_lt (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ j) h6
    rw [subParamX] at hj
    rw [mParamNegX_eval, mParamPosX_eval, paramX_eval]
    have e : ((G.PE j).eval z - S.parameterCenter j) / B.wP =
        B.wP⁻¹ * ((G.PE j).eval z - S.parameterCenter j) := by
      rw [div_eq_inv_mul]
    rw [e]
    exact pairs_of_abs_lt_one hj

/-- At an admitted room point the rate margins hold once the rates are
bounded by the exp-operation radius. -/
theorem ratePairs_of_abs {t R : ℝ} (hR : 0 < R) (h : |t| < R) :
    0 < 1 + -1 * (t * R⁻¹) ∧ 0 < 1 + t * R⁻¹ := by
  apply pairs_of_abs_lt_one
  rw [abs_mul, abs_inv, abs_of_pos hR, ← div_eq_mul_inv, div_lt_one hR]
  exact h

#print axioms actMargins

end Hilbert16.TerminalAnnuli

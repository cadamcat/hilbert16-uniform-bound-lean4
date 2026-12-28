import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepIdentity
import Hilbert16.TerminalAnnuli.StepNest
import Hilbert16.TerminalAnnuli.StepOp
import Hilbert16.TerminalAnnuli.StepSolve
/-!
# Substituted step iterations

For letter equations the previous state cannot stay a coordinate slot: the
transfer equation must evaluate to the room transfer on every domain point,
so the `N`-fold step composition is a single nested expression. Here the
previous state is itself an expression. `iterExpr k` is the `k`-th sample as
an expression in the room slots; its value is the passage sample for every
slot point, with no admission needed. Regularity at each level is the
unit-ball condition on the substituted scaled arguments, enforced by linear
pair margins. A big-box twin of the step admission puts actual passage
samples in the doubled box.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {S : MixedSpec} {D c : ℕ} {P : Fin c → PrimitiveCall D}

/-- Input leaf with the previous state as an expression. -/
def inputLeafE (B : StepBox S) (Q : StepSlots S D)
    (prev : TerminalExpression P) : TerminalExpression P :=
  .mul (.add prev (.constant (-S.stateCenter))) (.constant B.wZ⁻¹)

theorem inputLeafE_eval (B : StepBox S) (Q : StepSlots S D)
    (prev : TerminalExpression P) (z : Space D) :
    ((inputLeafE (P := P) B Q prev)).eval z =
      (prev.eval z - S.stateCenter) / B.wZ := by
  simp only [inputLeafE, TerminalExpression.eval]
  ring

theorem inputLeafE_regular (B : StepBox S) (Q : StepSlots S D)
    (prev : TerminalExpression P) (z : Space D) (hprev : prev.RegularAt z) :
    ((inputLeafE (P := P) B Q prev)).RegularAt z := by
  unfold inputLeafE
  exact ⟨⟨hprev, trivial⟩, trivial⟩

/-- Step arguments with the previous state as an expression. -/
def stepExprsE (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (prev : TerminalExpression P) :
    Fin (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) →
      TerminalExpression P :=
  Fin.addCases (fun _ => lenLeaf (P := P) B Q N)
    (Fin.addCases (fun _ => slopeLeaf (P := P) B Q N)
      (Fin.addCases (fun j => leftLeaf (P := P) B Q N k j)
        (Fin.addCases (fun j => rightLeaf (P := P) B Q N k j)
          (Fin.addCases (fun _ => inputLeafE (P := P) B Q prev)
            (fun j => paramLeaf (P := P) B Q j)))))

/-- The expression vector is the scaled step point at the expressed state. -/
theorem stepExprsE_pt (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (hN : (N : ℝ) ≠ 0) (prev : TerminalExpression P) (z : Space D) :
    (fun i => (stepExprsE (P := P) B Q N k prev i).eval z) =
      B.scale (stepPt N (nestRoom Q z) k (prev.eval z)) := by
  apply mixed_ext
  · have h : sLen S (fun i => (stepExprsE (P := P) B Q N k prev i).eval z) =
        (stepExprsE (P := P) B Q N k prev (Fin.castAdd
          (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))
          (0 : Fin 1))).eval z := rfl
    rw [h]
    simp only [stepExprsE, Fin.addCases_left]
    rw [lenLeaf_eval (P := P) B Q N hN z]
    simp only [nestRoom, StepBox.scale, sLen_mk, sLen_stepPt]
  · have h : sSl S (fun i => (stepExprsE (P := P) B Q N k prev i).eval z) =
        (stepExprsE (P := P) B Q N k prev (Fin.natAdd 1 (Fin.castAdd
          (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))
          (0 : Fin 1)))).eval z := rfl
    rw [h]
    simp only [stepExprsE, Fin.addCases_right, Fin.addCases_left]
    rw [slopeLeaf_eval (P := P) B Q N hN z]
    simp only [nestRoom, StepBox.scale, sSl_mk, sSl_stepPt]
  · have h : sE S (fun i => (stepExprsE (P := P) B Q N k prev i).eval z) =
        (fun j => (stepExprsE (P := P) B Q N k prev (Fin.natAdd 1 (Fin.natAdd 1
          (Fin.castAdd (S.right.count + (1 + S.ordinaryDimension)) j)))).eval z) :=
      rfl
    rw [h]
    funext j
    simp only [stepExprsE, Fin.addCases_right, Fin.addCases_left]
    rw [leftLeaf_eval (P := P) B Q N k z j]
    simp only [nestRoom, StepBox.scale, sLen_mk, sSl_mk, sE_mk, sE_stepPt,
      Pi.smul_apply, smul_eq_mul]
    ring
  · have h : sH S (fun i => (stepExprsE (P := P) B Q N k prev i).eval z) =
        (fun j => (stepExprsE (P := P) B Q N k prev (Fin.natAdd 1 (Fin.natAdd 1
          (Fin.natAdd S.left.count
            (Fin.castAdd (1 + S.ordinaryDimension) j))))).eval z) := rfl
    rw [h]
    funext j
    simp only [stepExprsE, Fin.addCases_right, Fin.addCases_left]
    rw [rightLeaf_eval (P := P) B Q N k z j]
    simp only [nestRoom, StepBox.scale, sLen_mk, sSl_mk, sH_mk, sH_stepPt,
      Pi.smul_apply, smul_eq_mul]
    ring
  · have h : sIn S (fun i => (stepExprsE (P := P) B Q N k prev i).eval z) =
        (stepExprsE (P := P) B Q N k prev (Fin.natAdd 1 (Fin.natAdd 1
          (Fin.natAdd S.left.count (Fin.natAdd S.right.count (Fin.castAdd
            S.ordinaryDimension (0 : Fin 1))))))).eval z := rfl
    rw [h]
    simp only [stepExprsE, Fin.addCases_right, Fin.addCases_left]
    rw [inputLeafE_eval (P := P) B Q prev z]
    simp only [nestRoom, StepBox.scale, sIn_mk, sIn_stepPt]
  · have h : sPar S (fun i => (stepExprsE (P := P) B Q N k prev i).eval z) =
        (fun j => (stepExprsE (P := P) B Q N k prev (Fin.natAdd 1 (Fin.natAdd 1
          (Fin.natAdd S.left.count
            (Fin.natAdd S.right.count (Fin.natAdd 1 j)))))).eval z) := rfl
    rw [h]
    funext j
    simp only [stepExprsE, Fin.addCases_right, Fin.addCases_left]
    rw [paramLeaf_eval (P := P) B Q z j]
    simp only [nestRoom, StepBox.scale, sPar_mk, sPar_stepPt, Pi.smul_apply,
      smul_eq_mul, Pi.sub_apply]
    ring

theorem stepExprsE_regular (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (prev : TerminalExpression P) (z : Space D) (hprev : prev.RegularAt z)
    (i) : ((stepExprsE (P := P) B Q N k prev i)).RegularAt z := by
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_)
    (Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_)
      (Fin.addCases (fun _ => ?_) (fun _ => ?_))))) i
  · simp only [stepExprsE, Fin.addCases_left]
    exact lenLeaf_regular B Q N z
  · simp only [stepExprsE, Fin.addCases_right, Fin.addCases_left]
    exact slopeLeaf_regular B Q N z
  · simp only [stepExprsE, Fin.addCases_right, Fin.addCases_left]
    exact leftLeaf_regular B Q N k z _
  · simp only [stepExprsE, Fin.addCases_right, Fin.addCases_left]
    exact rightLeaf_regular B Q N k z _
  · simp only [stepExprsE, Fin.addCases_right, Fin.addCases_left]
    exact inputLeafE_regular B Q prev z hprev
  · simp only [stepExprsE, Fin.addCases_right, Fin.addCases_left]
    exact paramLeaf_regular B Q z _

/-- One step with the previous state as an expression. -/
def stepNextE (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (prev : TerminalExpression P) : TerminalExpression P :=
  .analytic _ B.op (stepExprsE (P := P) B Q N k prev)

theorem stepNextE_eval (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (hN : (N : ℝ) ≠ 0) (prev : TerminalExpression P) (z : Space D) :
    ((stepNextE (P := P) B Q N k prev)).eval z =
      B.op.value (B.scale (stepPt N (nestRoom Q z) k (prev.eval z))) := by
  have h : (fun i => (stepExprsE (P := P) B Q N k prev i).eval z) =
      B.scale (stepPt N (nestRoom Q z) k (prev.eval z)) :=
    stepExprsE_pt B Q N k hN prev z
  simp only [stepNextE, TerminalExpression.eval, h]

theorem stepNextE_regular (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (hN : (N : ℝ) ≠ 0) (prev : TerminalExpression P) (z : Space D)
    (hprev : prev.RegularAt z)
    (hball : B.scale (stepPt N (nestRoom Q z) k (prev.eval z)) ∈
      Metric.ball B.op.center B.op.radius) :
    ((stepNextE (P := P) B Q N k prev)).RegularAt z := by
  refine ⟨stepExprsE_regular B Q N k prev z hprev, ?_⟩
  have h : (fun i => (stepExprsE (P := P) B Q N k prev i).eval z) =
      B.scale (stepPt N (nestRoom Q z) k (prev.eval z)) :=
    stepExprsE_pt B Q N k hN prev z
  rw [h]
  exact hball

/-! ## Iterated transfer expressions -/

/-- The `k`-th sample as a nested expression in the room slots. -/
def iterExpr (B : StepBox S) (Q : StepSlots S D) (N : ℕ) :
    (k : ℕ) → TerminalExpression P
  | 0 => .coordinate Q.jZ
  | k + 1 => stepNextE (P := P) B Q N k (iterExpr B Q N k)

theorem iterExpr_eval (B : StepBox S) (Q : StepSlots S D) (N : ℕ)
    (hN : (N : ℝ) ≠ 0) (z : Space D) (k : ℕ) :
    ((iterExpr (P := P) B Q N k)).eval z = stepIter B N (nestRoom Q z) k := by
  induction k with
  | zero =>
      simp only [iterExpr, nestRoom, sIn_mk, stepIter, TerminalExpression.eval]
  | succ k ih =>
      have e1 : ((iterExpr (P := P) B Q N (k + 1))).eval z =
          ((stepNextE (P := P) B Q N k ((iterExpr (P := P) B Q N k)))).eval z :=
        rfl
      rw [e1, stepNextE_eval (P := P) B Q N k hN
        ((iterExpr (P := P) B Q N k)) z, ih, StepBox.op_value_scale,
        show stepIter B N (nestRoom Q z) (k + 1) =
          B.map (stepPt N (nestRoom Q z) k (stepIter B N (nestRoom Q z) k))
          from rfl]

theorem iterExpr_regular (B : StepBox S) (Q : StepSlots S D) (N : ℕ)
    (hN : (N : ℝ) ≠ 0) (z : Space D) (k : ℕ)
    (hball : ∀ j, j ≤ k → B.scale (stepPt N (nestRoom Q z) j
      (((iterExpr (P := P) B Q N j)).eval z)) ∈
      Metric.ball B.op.center B.op.radius) :
    ((iterExpr (P := P) B Q N k)).RegularAt z := by
  induction k with
  | zero => trivial
  | succ k ih =>
      have e1 : (iterExpr (P := P) B Q N (k + 1))
          = stepNextE (P := P) B Q N k (iterExpr (P := P) B Q N k) := rfl
      rw [e1]
      apply stepNextE_regular B Q N k hN _ z
      · exact ih (fun j hj => hball j (le_trans hj (Nat.le_succ _)))
      · exact hball k (Nat.le_succ k)

/-! ## Linear pair margins -/

/-- One minus an expression. -/
def negOne (T : TerminalExpression P) : TerminalExpression P :=
  .add (.constant 1) (.mul (.constant (-1)) T)

/-- One plus an expression. -/
def posOne (T : TerminalExpression P) : TerminalExpression P :=
  .add (.constant 1) T

theorem negOne_eval (T : TerminalExpression P) (z : Space D) :
    (negOne T).eval z = 1 + -1 * T.eval z := by
  simp only [negOne, TerminalExpression.eval]

theorem posOne_eval (T : TerminalExpression P) (z : Space D) :
    (posOne T).eval z = 1 + T.eval z := by
  simp only [posOne, TerminalExpression.eval]

/-- From a margin pair to an absolute value below one. -/
theorem abs_lt_one_of_pairs (t : ℝ) (h0 : 0 < 1 + -1 * t)
    (h1 : 0 < 1 + t) : |t| < 1 := by
  rw [abs_lt]
  constructor <;> linarith

def mLenNeg (B : StepBox S) (Q : StepSlots S D) (N : ℕ) :
    TerminalExpression P := negOne (lenLeaf (P := P) B Q N)

def mLenPos (B : StepBox S) (Q : StepSlots S D) (N : ℕ) :
    TerminalExpression P := posOne (lenLeaf (P := P) B Q N)

def mSlopeNeg (B : StepBox S) (Q : StepSlots S D) (N : ℕ) :
    TerminalExpression P := negOne (slopeLeaf (P := P) B Q N)

def mSlopePos (B : StepBox S) (Q : StepSlots S D) (N : ℕ) :
    TerminalExpression P := posOne (slopeLeaf (P := P) B Q N)

def mLeftNeg (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (j : Fin S.left.count) : TerminalExpression P :=
  negOne (leftLeaf (P := P) B Q N k j)

def mLeftPos (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (j : Fin S.left.count) : TerminalExpression P :=
  posOne (leftLeaf (P := P) B Q N k j)

def mRightNeg (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (j : Fin S.right.count) : TerminalExpression P :=
  negOne (rightLeaf (P := P) B Q N k j)

def mRightPos (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (j : Fin S.right.count) : TerminalExpression P :=
  posOne (rightLeaf (P := P) B Q N k j)

def mInputNeg (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) :
    TerminalExpression P :=
  negOne (inputLeafE (P := P) B Q ((iterExpr (P := P) B Q N k)))

def mInputPos (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) :
    TerminalExpression P :=
  posOne (inputLeafE (P := P) B Q ((iterExpr (P := P) B Q N k)))

def mParamNeg (B : StepBox S) (Q : StepSlots S D)
    (j : Fin S.ordinaryDimension) : TerminalExpression P :=
  negOne (paramLeaf (P := P) B Q j)

def mParamPos (B : StepBox S) (Q : StepSlots S D)
    (j : Fin S.ordinaryDimension) : TerminalExpression P :=
  posOne (paramLeaf (P := P) B Q j)

theorem mLenNeg_eval (B : StepBox S) (Q : StepSlots S D) (N : ℕ)
    (z : Space D) :
    ((mLenNeg (P := P) B Q N)).eval z =
      1 + -1 * (lenLeaf (P := P) B Q N).eval z := by
  simp only [mLenNeg, negOne_eval]

theorem mLenPos_eval (B : StepBox S) (Q : StepSlots S D) (N : ℕ)
    (z : Space D) :
    ((mLenPos (P := P) B Q N)).eval z =
      1 + (lenLeaf (P := P) B Q N).eval z := by
  simp only [mLenPos, posOne_eval]

theorem mSlopeNeg_eval (B : StepBox S) (Q : StepSlots S D) (N : ℕ)
    (z : Space D) :
    ((mSlopeNeg (P := P) B Q N)).eval z =
      1 + -1 * (slopeLeaf (P := P) B Q N).eval z := by
  simp only [mSlopeNeg, negOne_eval]

theorem mSlopePos_eval (B : StepBox S) (Q : StepSlots S D) (N : ℕ)
    (z : Space D) :
    ((mSlopePos (P := P) B Q N)).eval z =
      1 + (slopeLeaf (P := P) B Q N).eval z := by
  simp only [mSlopePos, posOne_eval]

theorem mLeftNeg_eval (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) (j : Fin S.left.count) :
    ((mLeftNeg (P := P) B Q N k j)).eval z =
      1 + -1 * (leftLeaf (P := P) B Q N k j).eval z := by
  simp only [mLeftNeg, negOne_eval]

theorem mLeftPos_eval (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) (j : Fin S.left.count) :
    ((mLeftPos (P := P) B Q N k j)).eval z =
      1 + (leftLeaf (P := P) B Q N k j).eval z := by
  simp only [mLeftPos, posOne_eval]

theorem mRightNeg_eval (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) (j : Fin S.right.count) :
    ((mRightNeg (P := P) B Q N k j)).eval z =
      1 + -1 * (rightLeaf (P := P) B Q N k j).eval z := by
  simp only [mRightNeg, negOne_eval]

theorem mRightPos_eval (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) (j : Fin S.right.count) :
    ((mRightPos (P := P) B Q N k j)).eval z =
      1 + (rightLeaf (P := P) B Q N k j).eval z := by
  simp only [mRightPos, posOne_eval]

theorem mInputNeg_eval (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) :
    ((mInputNeg (P := P) B Q N k)).eval z = 1 + -1 *
      (inputLeafE (P := P) B Q ((iterExpr (P := P) B Q N k))).eval z := by
  simp only [mInputNeg, negOne_eval]

theorem mInputPos_eval (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) :
    ((mInputPos (P := P) B Q N k)).eval z = 1 +
      (inputLeafE (P := P) B Q ((iterExpr (P := P) B Q N k))).eval z := by
  simp only [mInputPos, posOne_eval]

theorem mParamNeg_eval (B : StepBox S) (Q : StepSlots S D)
    (z : Space D) (j : Fin S.ordinaryDimension) :
    ((mParamNeg (P := P) B Q j)).eval z =
      1 + -1 * (paramLeaf (P := P) B Q j).eval z := by
  simp only [mParamNeg, negOne_eval]

theorem mParamPos_eval (B : StepBox S) (Q : StepSlots S D)
    (z : Space D) (j : Fin S.ordinaryDimension) :
    ((mParamPos (P := P) B Q j)).eval z =
      1 + (paramLeaf (P := P) B Q j).eval z := by
  simp only [mParamPos, posOne_eval]

/-- Substituted block values at one level. -/
theorem subLen (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) (w : ℝ)
    (z : Space D) :
    sLen S (B.scale (stepPt N (nestRoom Q z) k w)) = z Q.jL / N / B.wL := by
  simp only [StepBox.scale, sLen_mk, sLen_stepPt, nestRoom, sLen_mk]

theorem subSlope (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) (w : ℝ)
    (z : Space D) :
    sSl S (B.scale (stepPt N (nestRoom Q z) k w)) = z Q.jW / N / B.wW := by
  simp only [StepBox.scale, sSl_mk, sSl_stepPt, nestRoom, sSl_mk]

theorem subLeft (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) (w : ℝ)
    (z : Space D) (j : Fin S.left.count) :
    sE S (B.scale (stepPt N (nestRoom Q z) k w)) j =
      B.wE⁻¹ * (z (Q.jE j) * Real.exp (-((S.left.intercept j : ℝ) * z Q.jL +
        (S.left.slope j : ℝ) * z Q.jW) * ((k : ℝ) / (N : ℝ)))) := by
  simp only [StepBox.scale, sLen_mk, sSl_mk, sE_mk, sE_stepPt, nestRoom,
    sLen_mk, sSl_mk, sE_mk, Pi.smul_apply, smul_eq_mul]

theorem subRight (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) (w : ℝ)
    (z : Space D) (j : Fin S.right.count) :
    sH S (B.scale (stepPt N (nestRoom Q z) k w)) j =
      B.wE⁻¹ * (z (Q.jH j) * Real.exp (-((S.right.intercept j : ℝ) * z Q.jL +
        (S.right.slope j : ℝ) * z Q.jW) * (1 - ((k : ℝ) + 1) / (N : ℝ)))) := by
  simp only [StepBox.scale, sLen_mk, sSl_mk, sH_mk, sH_stepPt, nestRoom,
    sLen_mk, sSl_mk, sH_mk, Pi.smul_apply, smul_eq_mul]

theorem subInput (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) (w : ℝ)
    (z : Space D) :
    sIn S (B.scale (stepPt N (nestRoom Q z) k w)) = (w - S.stateCenter) / B.wZ := by
  simp only [StepBox.scale, sIn_mk, sIn_stepPt]

theorem subParam (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) (w : ℝ)
    (z : Space D) (j : Fin S.ordinaryDimension) :
    sPar S (B.scale (stepPt N (nestRoom Q z) k w)) j =
      B.wP⁻¹ * (z (Q.jP j) - S.parameterCenter j) := by
  simp only [StepBox.scale, sPar_mk, sPar_stepPt, nestRoom, sPar_mk,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply]

/-- Positive pair margins put the substituted scaled arguments in the ball. -/
theorem substBall (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (hN : (N : ℝ) ≠ 0) (z : Space D)
    (hL : 0 < ((mLenNeg (P := P) B Q N)).eval z ∧
      0 < ((mLenPos (P := P) B Q N)).eval z)
    (hW : 0 < ((mSlopeNeg (P := P) B Q N)).eval z ∧
      0 < ((mSlopePos (P := P) B Q N)).eval z)
    (hE : ∀ j, 0 < ((mLeftNeg (P := P) B Q N k j)).eval z ∧
      0 < ((mLeftPos (P := P) B Q N k j)).eval z)
    (hH : ∀ j, 0 < ((mRightNeg (P := P) B Q N k j)).eval z ∧
      0 < ((mRightPos (P := P) B Q N k j)).eval z)
    (hZ : 0 < ((mInputNeg (P := P) B Q N k)).eval z ∧
      0 < ((mInputPos (P := P) B Q N k)).eval z)
    (hP : ∀ j, 0 < ((mParamNeg (P := P) B Q j)).eval z ∧
      0 < ((mParamPos (P := P) B Q j)).eval z) :
    B.scale (stepPt N (nestRoom Q z) k
      (((iterExpr (P := P) B Q N k)).eval z)) ∈
      Metric.ball B.op.center B.op.radius := by
  have hc : B.op.center = 0 := rfl
  have hr : B.op.radius = 1 := rfl
  rw [hc, hr, Metric.mem_ball, dist_zero_right, mixed_norm_lt_iff _ one_pos]
  have eL : sLen S (B.scale (stepPt N (nestRoom Q z) k
      (((iterExpr (P := P) B Q N k)).eval z))) =
      (lenLeaf (P := P) B Q N).eval z := by
    rw [subLen B Q N k _ z, lenLeaf_eval (P := P) B Q N hN z]
  have eW : sSl S (B.scale (stepPt N (nestRoom Q z) k
      (((iterExpr (P := P) B Q N k)).eval z))) =
      (slopeLeaf (P := P) B Q N).eval z := by
    rw [subSlope B Q N k _ z, slopeLeaf_eval (P := P) B Q N hN z]
  have eE : ∀ j, sE S (B.scale (stepPt N (nestRoom Q z) k
      (((iterExpr (P := P) B Q N k)).eval z))) j =
      (leftLeaf (P := P) B Q N k j).eval z := by
    intro j
    rw [subLeft B Q N k _ z j, leftLeaf_eval (P := P) B Q N k z j]
    ring
  have eH : ∀ j, sH S (B.scale (stepPt N (nestRoom Q z) k
      (((iterExpr (P := P) B Q N k)).eval z))) j =
      (rightLeaf (P := P) B Q N k j).eval z := by
    intro j
    rw [subRight B Q N k _ z j, rightLeaf_eval (P := P) B Q N k z j]
    ring
  have eZ : sIn S (B.scale (stepPt N (nestRoom Q z) k
      (((iterExpr (P := P) B Q N k)).eval z))) =
      (inputLeafE (P := P) B Q ((iterExpr (P := P) B Q N k))).eval z := by
    rw [subInput B Q N k _ z, inputLeafE_eval (P := P) B Q _ z]
  have eP : ∀ j, sPar S (B.scale (stepPt N (nestRoom Q z) k
      (((iterExpr (P := P) B Q N k)).eval z))) j =
      (paramLeaf (P := P) B Q j).eval z := by
    intro j
    rw [subParam B Q N k _ z j, paramLeaf_eval (P := P) B Q z j]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : 0 < 1 + -1 * (lenLeaf (P := P) B Q N).eval z := by
      rw [← mLenNeg_eval (P := P) B Q N z]
      exact hL.1
    have h1 : 0 < 1 + (lenLeaf (P := P) B Q N).eval z := by
      rw [← mLenPos_eval (P := P) B Q N z]
      exact hL.2
    rw [eL]
    exact abs_lt_one_of_pairs _ h0 h1
  · have h0 : 0 < 1 + -1 * (slopeLeaf (P := P) B Q N).eval z := by
      rw [← mSlopeNeg_eval (P := P) B Q N z]
      exact hW.1
    have h1 : 0 < 1 + (slopeLeaf (P := P) B Q N).eval z := by
      rw [← mSlopePos_eval (P := P) B Q N z]
      exact hW.2
    rw [eW]
    exact abs_lt_one_of_pairs _ h0 h1
  · rw [pi_norm_lt_iff one_pos]
    intro j
    obtain ⟨hj0, hj1⟩ := hE j
    have h0 : 0 < 1 + -1 * (leftLeaf (P := P) B Q N k j).eval z := by
      rw [← mLeftNeg_eval (P := P) B Q N k z j]
      exact hj0
    have h1 : 0 < 1 + (leftLeaf (P := P) B Q N k j).eval z := by
      rw [← mLeftPos_eval (P := P) B Q N k z j]
      exact hj1
    rw [Real.norm_eq_abs, eE j]
    exact abs_lt_one_of_pairs _ h0 h1
  · rw [pi_norm_lt_iff one_pos]
    intro j
    obtain ⟨hj0, hj1⟩ := hH j
    have h0 : 0 < 1 + -1 * (rightLeaf (P := P) B Q N k j).eval z := by
      rw [← mRightNeg_eval (P := P) B Q N k z j]
      exact hj0
    have h1 : 0 < 1 + (rightLeaf (P := P) B Q N k j).eval z := by
      rw [← mRightPos_eval (P := P) B Q N k z j]
      exact hj1
    rw [Real.norm_eq_abs, eH j]
    exact abs_lt_one_of_pairs _ h0 h1
  · have h0 : 0 < 1 + -1 *
        (inputLeafE (P := P) B Q ((iterExpr (P := P) B Q N k))).eval z := by
      rw [← mInputNeg_eval (P := P) B Q N k z]
      exact hZ.1
    have h1 : 0 < 1 +
        (inputLeafE (P := P) B Q ((iterExpr (P := P) B Q N k))).eval z := by
      rw [← mInputPos_eval (P := P) B Q N k z]
      exact hZ.2
    rw [eZ]
    exact abs_lt_one_of_pairs _ h0 h1
  · rw [pi_norm_lt_iff one_pos]
    intro j
    obtain ⟨hj0, hj1⟩ := hP j
    have h0 : 0 < 1 + -1 * (paramLeaf (P := P) B Q j).eval z := by
      rw [← mParamNeg_eval (P := P) B Q z j]
      exact hj0
    have h1 : 0 < 1 + (paramLeaf (P := P) B Q j).eval z := by
      rw [← mParamPos_eval (P := P) B Q z j]
      exact hj1
    rw [Real.norm_eq_abs, eP j]
    exact abs_lt_one_of_pairs _ h0 h1

/-! ## Big-box step admission -/

/-- Admitted step arguments with passage samples lie in the doubled box. -/
theorem stepPt_big (M : MixedRoom S) (B : StepBox S) (N : ℕ) (hN : 0 < N)
    (x : MixedPoint S) (hx : x ∈ M.domain) (k : ℕ) (hk : k < N) (z : ℝ)
    (hL : sLen S x < N * B.wL) (hW : M.maxSlope * sLen S x ≤ N * B.wW)
    (hE : M.amp ≤ B.wE) (hz : |z - S.stateCenter| < 2 * B.wZ)
    (hP : M.pSlack ≤ B.wP) :
    stepPt N x k z ∈ B.big := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hx' := hx
  obtain ⟨hL0, hW0, hWs, hleft, hright, -, -, hEa, hHa, -, hη⟩ := hx'
  have hL0' : 0 < sLen S x := hL0
  have hW0' : 0 < sSl S x := hW0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sLen_stepPt, abs_of_pos (div_pos hL0' hNr), div_lt_iff₀ hNr]
    have h1 : sLen S x < N * B.wL := hL
    nlinarith [B.wL_pos, hNr, h1, mul_pos hNr B.wL_pos]
  · rw [sSl_stepPt, abs_of_pos (div_pos hW0' hNr), div_lt_iff₀ hNr]
    have h2 : sSl S x < N * B.wW := lt_of_lt_of_le hWs hW
    have hpos : (0 : ℝ) < N * B.wW := mul_pos hNr B.wW_pos
    linarith [h2, hpos]
  · have h1 : ‖sE S x‖ < B.wE := lt_of_lt_of_le hEa hE
    refine (pi_norm_lt_iff (show (0 : ℝ) < 2 * B.wE by
      linarith [B.wE_pos])).mpr fun j => ?_
    have hr : 0 < (S.left.intercept j : ℝ) * sLen S x +
        (S.left.slope j : ℝ) * sSl S x := mem_iInter.mp hleft j
    have hs : (0 : ℝ) ≤ k / N := by positivity
    calc ‖sE S (stepPt N x k z) j‖
        ≤ ‖sE S x‖ := by
          simp only [sE_stepPt]
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
          calc |sE S x j| * Real.exp _ ≤ |sE S x j| * 1 :=
                mul_le_mul_of_nonneg_left (exp_neg_le_one hr hs) (abs_nonneg _)
            _ = ‖sE S x j‖ := by rw [mul_one, Real.norm_eq_abs]
            _ ≤ ‖sE S x‖ := norm_le_pi_norm _ j
      _ < 2 * B.wE := by linarith [h1, B.wE_pos]
  · have h1 : ‖sH S x‖ < B.wE := lt_of_lt_of_le hHa hE
    refine (pi_norm_lt_iff (show (0 : ℝ) < 2 * B.wE by
      linarith [B.wE_pos])).mpr fun j => ?_
    have hr : 0 < (S.right.intercept j : ℝ) * sLen S x +
        (S.right.slope j : ℝ) * sSl S x := mem_iInter.mp hright j
    have hs : (0 : ℝ) ≤ 1 - (k + 1) / N := by
      rw [sub_nonneg, div_le_one hNr]
      exact_mod_cast hk
    calc ‖sH S (stepPt N x k z) j‖
        ≤ ‖sH S x‖ := by
          simp only [sH_stepPt]
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
          calc |sH S x j| * Real.exp _ ≤ |sH S x j| * 1 :=
                mul_le_mul_of_nonneg_left (exp_neg_le_one hr hs) (abs_nonneg _)
              _ = ‖sH S x j‖ := by rw [mul_one, Real.norm_eq_abs]
              _ ≤ ‖sH S x‖ := norm_le_pi_norm _ j
      _ < 2 * B.wE := by linarith [h1, B.wE_pos]
  · rw [sIn_stepPt]; exact hz
  · rw [sPar_stepPt]
    have h1 : ‖sPar S x - S.parameterCenter‖ < B.wP := lt_of_lt_of_le hη hP
    linarith [h1, B.wP_pos]

/-- Passage samples satisfy the doubled input bound from the room center. -/
theorem stepPt_sample_big (M : MixedRoom S) (B : StepBox S) (N : ℕ)
    (hN : 0 < N) (x : MixedPoint S) (hx : x ∈ M.domain) (k : ℕ) (hk : k < N)
    (hL : sLen S x < N * B.wL) (hW : M.maxSlope * sLen S x ≤ N * B.wW)
    (hE : M.amp ≤ B.wE) (hP : M.pSlack ≤ B.wP)
    (hζ : M.inRad + (S.stateRadius - M.inRad) / 4 ≤ 2 * B.wZ) :
    stepPt N x k (M.solution x ((k : ℝ) / (N : ℝ))) ∈ B.big := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ((k : ℝ) / (N : ℝ)) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hNr.le
    · rw [div_le_one hNr]
      exact_mod_cast Nat.le_of_lt hk
  have hs := M.solution_center x hx _ hmem
  have hz : |M.solution x ((k : ℝ) / (N : ℝ)) - S.stateCenter| < 2 * B.wZ :=
    lt_of_lt_of_le hs hζ
  exact stepPt_big M B N hN x hx k hk _ hL hW hE hz hP

#print axioms iterExpr_eval
#print axioms iterExpr_regular
#print axioms substBall
#print axioms stepPt_sample_big

end Hilbert16.TerminalAnnuli

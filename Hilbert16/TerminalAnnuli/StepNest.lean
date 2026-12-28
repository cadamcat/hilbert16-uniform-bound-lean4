import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepIdentity
import Hilbert16.TerminalAnnuli.StepOp
/-!
# Nested step iterations as finite expressions

Fix a step box `B` and a number `N` of steps. The scaled arguments of the
`k`-th step are explicit closed functions of the room arguments and the
previous state: length and slope are scaled coordinates, left and right
amplitudes are coordinates times affine exponentials of the length and slope
slots, and input and parameter blocks are shifted scaled coordinates.

Each of these is a call-free terminal expression in the system coordinates,
regular everywhere. The next state is therefore one bounded analytic
operation applied to expressions, and the unit-ball membership is six squared
margins. Positivity of the margins implies membership, which is the only
direction the letter domains need.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {S : MixedSpec} {D c : ℕ} {P : Fin c → PrimitiveCall D}

/-- Coordinate slots for one step: room arguments plus the previous state. -/
structure StepSlots (S : MixedSpec) (D : ℕ) where
  jL : Fin D
  jW : Fin D
  jZ : Fin D
  jPrev : Fin D
  jE : Fin S.left.count → Fin D
  jH : Fin S.right.count → Fin D
  jP : Fin S.ordinaryDimension → Fin D

/-- The room point read off from coordinate slots. -/
def nestRoom (Q : StepSlots S D) (z : Space D) : MixedPoint S :=
  mkMixed (z Q.jL) (z Q.jW) (fun j => z (Q.jE j)) (fun j => z (Q.jH j))
    (z Q.jZ) (fun j => z (Q.jP j))

/-- The scaled arguments of the `k`-th step at the slotted room point. -/
def nestStep (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) (z : Space D) :
    MixedPoint S :=
  B.scale (stepPt N (nestRoom Q z) k (z Q.jPrev))

theorem nestLen (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) (z : Space D) :
    sLen S (nestStep B Q N k z) = z Q.jL / N / B.wL := by
  simp only [nestStep, nestRoom, StepBox.scale, sLen_mk, sLen_stepPt]

theorem nestSlope (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) (z : Space D) :
    sSl S (nestStep B Q N k z) = z Q.jW / N / B.wW := by
  simp only [nestStep, nestRoom, StepBox.scale, sSl_mk, sSl_stepPt]

theorem nestInput (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) (z : Space D) :
    sIn S (nestStep B Q N k z) = (z Q.jPrev - S.stateCenter) / B.wZ := by
  simp only [nestStep, nestRoom, StepBox.scale, sIn_mk, sIn_stepPt]

theorem nestLeft (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) (z : Space D)
    (j : Fin S.left.count) :
    sE S (nestStep B Q N k z) j =
      B.wE⁻¹ * (z (Q.jE j) * Real.exp (-((S.left.intercept j : ℝ) * z Q.jL +
        (S.left.slope j : ℝ) * z Q.jW) * ((k : ℝ) / (N : ℝ)))) := by
  simp only [nestStep, nestRoom, StepBox.scale, sLen_mk, sSl_mk, sE_mk,
    sE_stepPt, Pi.smul_apply, smul_eq_mul]

theorem nestRight (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) (z : Space D)
    (j : Fin S.right.count) :
    sH S (nestStep B Q N k z) j =
      B.wE⁻¹ * (z (Q.jH j) * Real.exp (-((S.right.intercept j : ℝ) * z Q.jL +
        (S.right.slope j : ℝ) * z Q.jW) * (1 - ((k : ℝ) + 1) / (N : ℝ)))) := by
  simp only [nestStep, nestRoom, StepBox.scale, sLen_mk, sSl_mk, sH_mk,
    sH_stepPt, Pi.smul_apply, smul_eq_mul]

theorem nestParam (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) (z : Space D)
    (j : Fin S.ordinaryDimension) :
    sPar S (nestStep B Q N k z) j =
      B.wP⁻¹ * (z (Q.jP j) - S.parameterCenter j) := by
  simp only [nestStep, nestRoom, StepBox.scale, sPar_mk, sPar_stepPt,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply]

/-- Single-support weight on one slot. -/
private def slotWeight (s : Fin D) (v : ℝ) : Space D :=
  fun i => if i = s then v else 0

private theorem slotWeight_sum (s : Fin D) (v : ℝ) (z : Space D) :
    ∑ i, slotWeight s v i * z i = v * z s := by
  simp only [slotWeight, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- Left decay weights: the exponent is linear in the length/slope slots. -/
private def leftWeight (Q : StepSlots S D) (N k : ℕ)
    (j : Fin S.left.count) : Space D :=
  slotWeight Q.jL (-((S.left.intercept j : ℝ)) * ((k : ℝ) / (N : ℝ))) +
    slotWeight Q.jW (-((S.left.slope j : ℝ)) * ((k : ℝ) / (N : ℝ)))

private theorem leftWeight_sum (Q : StepSlots S D) (N k : ℕ)
    (j : Fin S.left.count) (z : Space D) :
    ∑ i, leftWeight Q N k j i * z i =
      -((S.left.intercept j : ℝ) * z Q.jL + (S.left.slope j : ℝ) * z Q.jW) *
        ((k : ℝ) / (N : ℝ)) := by
  simp only [leftWeight, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    slotWeight_sum]
  ring

/-- Right decay weights. -/
private def rightWeight (Q : StepSlots S D) (N k : ℕ)
    (j : Fin S.right.count) : Space D :=
  slotWeight Q.jL (-((S.right.intercept j : ℝ)) * (1 - ((k : ℝ) + 1) / (N : ℝ))) +
    slotWeight Q.jW (-((S.right.slope j : ℝ)) * (1 - ((k : ℝ) + 1) / (N : ℝ)))

private theorem rightWeight_sum (Q : StepSlots S D) (N k : ℕ)
    (j : Fin S.right.count) (z : Space D) :
    ∑ i, rightWeight Q N k j i * z i =
      -((S.right.intercept j : ℝ) * z Q.jL + (S.right.slope j : ℝ) * z Q.jW) *
        (1 - ((k : ℝ) + 1) / (N : ℝ)) := by
  simp only [rightWeight, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    slotWeight_sum]
  ring

/-- Length leaf: the scaled length coordinate. -/
def lenLeaf (B : StepBox S) (Q : StepSlots S D) (N : ℕ) :
    TerminalExpression P :=
  .mul (.coordinate Q.jL) (.constant (((N : ℝ) * B.wL))⁻¹)

/-- Slope leaf. -/
def slopeLeaf (B : StepBox S) (Q : StepSlots S D) (N : ℕ) :
    TerminalExpression P :=
  .mul (.coordinate Q.jW) (.constant (((N : ℝ) * B.wW))⁻¹)

/-- Left amplitude leaf. -/
def leftLeaf (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (j : Fin S.left.count) : TerminalExpression P :=
  .mul (.coordinate (Q.jE j))
    (.mul (.affineExponential 0 (leftWeight Q N k j)) (.constant B.wE⁻¹))

/-- Right amplitude leaf. -/
def rightLeaf (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (j : Fin S.right.count) : TerminalExpression P :=
  .mul (.coordinate (Q.jH j))
    (.mul (.affineExponential 0 (rightWeight Q N k j)) (.constant B.wE⁻¹))

/-- Input leaf: the shifted scaled previous state. -/
def inputLeaf (B : StepBox S) (Q : StepSlots S D) :
    TerminalExpression P :=
  .mul (.add (.coordinate Q.jPrev) (.constant (-S.stateCenter)))
    (.constant B.wZ⁻¹)

/-- Parameter leaf. -/
def paramLeaf (B : StepBox S) (Q : StepSlots S D)
    (j : Fin S.ordinaryDimension) : TerminalExpression P :=
  .mul (.add (.coordinate (Q.jP j)) (.constant (-(S.parameterCenter j))))
    (.constant B.wP⁻¹)

/-- The step-argument expressions, by blocks. -/
def stepExprs (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) :
    Fin (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) →
      TerminalExpression P :=
  Fin.addCases (fun _ => lenLeaf (P := P) B Q N)
    (Fin.addCases (fun _ => slopeLeaf (P := P) B Q N)
      (Fin.addCases (fun j => leftLeaf (P := P) B Q N k j)
        (Fin.addCases (fun j => rightLeaf (P := P) B Q N k j)
          (Fin.addCases (fun _ => inputLeaf (P := P) B Q)
            (fun j => paramLeaf (P := P) B Q j)))))

/-- Sums of expressions, for the squared vector margins. -/
def addFoldExpr (n : ℕ) (e : Fin n → TerminalExpression P) :
    TerminalExpression P :=
  match n with
  | 0 => .constant 0
  | n + 1 => .add (addFoldExpr n (fun i => e (Fin.castSucc i))) (e (Fin.last n))

theorem addFoldExpr_eval (n : ℕ) (e : Fin n → TerminalExpression P)
    (z : Space D) :
    (addFoldExpr n e).eval z = ∑ i, (e i).eval z := by
  induction n with
  | zero =>
      simp only [addFoldExpr, TerminalExpression.eval]
      rw [Fintype.sum_empty]
  | succ n ih =>
      simp only [addFoldExpr, TerminalExpression.eval,
        ih (fun i => e (Fin.castSucc i)), Fin.sum_univ_castSucc]

theorem addFoldExpr_regular (n : ℕ) (e : Fin n → TerminalExpression P)
    (z : Space D) (h : ∀ i, (e i).RegularAt z) :
    (addFoldExpr n e).RegularAt z := by
  induction n with
  | zero => trivial
  | succ n ih =>
      exact ⟨ih _ (fun i => h _), h _⟩

/-! ## Evaluation of the leaves -/

theorem lenLeaf_eval (B : StepBox S) (Q : StepSlots S D) (N : ℕ)
    (hN : (N : ℝ) ≠ 0) (z : Space D) :
    (lenLeaf (P := P) B Q N).eval z = z Q.jL / N / B.wL := by
  have hw : B.wL ≠ 0 := ne_of_gt B.wL_pos
  simp only [lenLeaf, TerminalExpression.eval]
  field_simp

theorem slopeLeaf_eval (B : StepBox S) (Q : StepSlots S D) (N : ℕ)
    (hN : (N : ℝ) ≠ 0) (z : Space D) :
    (slopeLeaf (P := P) B Q N).eval z = z Q.jW / N / B.wW := by
  have hw : B.wW ≠ 0 := ne_of_gt B.wW_pos
  simp only [slopeLeaf, TerminalExpression.eval]
  field_simp

theorem leftLeaf_eval (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) (j : Fin S.left.count) :
    (leftLeaf (P := P) B Q N k j).eval z = z (Q.jE j) *
      (Real.exp (-((S.left.intercept j : ℝ) * z Q.jL +
        (S.left.slope j : ℝ) * z Q.jW) * ((k : ℝ) / (N : ℝ))) * B.wE⁻¹) := by
  simp only [leftLeaf, TerminalExpression.eval, leftWeight_sum, zero_add]

theorem rightLeaf_eval (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) (j : Fin S.right.count) :
    (rightLeaf (P := P) B Q N k j).eval z = z (Q.jH j) *
      (Real.exp (-((S.right.intercept j : ℝ) * z Q.jL +
        (S.right.slope j : ℝ) * z Q.jW) * (1 - ((k : ℝ) + 1) / (N : ℝ))) *
        B.wE⁻¹) := by
  simp only [rightLeaf, TerminalExpression.eval, rightWeight_sum, zero_add]

theorem inputLeaf_eval (B : StepBox S) (Q : StepSlots S D) (z : Space D) :
    (inputLeaf (P := P) B Q).eval z = (z Q.jPrev - S.stateCenter) / B.wZ := by
  simp only [inputLeaf, TerminalExpression.eval]
  ring

theorem paramLeaf_eval (B : StepBox S) (Q : StepSlots S D)
    (z : Space D) (j : Fin S.ordinaryDimension) :
    (paramLeaf (P := P) B Q j).eval z = (z (Q.jP j) - S.parameterCenter j) / B.wP := by
  simp only [paramLeaf, TerminalExpression.eval]
  ring

/-! ## Step expressions evaluate to the step arguments -/

theorem stepExprs_len (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (hN : (N : ℝ) ≠ 0) (z : Space D) :
    (stepExprs (P := P) B Q N k (Fin.castAdd
      (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))
      (0 : Fin 1))).eval z = z Q.jL / N / B.wL := by
  simp only [stepExprs, Fin.addCases_left]
  exact lenLeaf_eval B Q N hN z

theorem stepExprs_slope (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (hN : (N : ℝ) ≠ 0) (z : Space D) :
    (stepExprs (P := P) B Q N k (Fin.natAdd 1 (Fin.castAdd
      (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))
      (0 : Fin 1)))).eval z = z Q.jW / N / B.wW := by
  simp only [stepExprs, Fin.addCases_right, Fin.addCases_left]
  exact slopeLeaf_eval B Q N hN z

theorem stepExprs_left (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) (j : Fin S.left.count) :
    (stepExprs (P := P) B Q N k (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd
      (S.right.count + (1 + S.ordinaryDimension)) j)))).eval z =
      B.wE⁻¹ * (z (Q.jE j) * Real.exp (-((S.left.intercept j : ℝ) * z Q.jL +
        (S.left.slope j : ℝ) * z Q.jW) * ((k : ℝ) / (N : ℝ)))) := by
  simp only [stepExprs, Fin.addCases_right, Fin.addCases_left]
  rw [leftLeaf_eval B Q N k z j]
  ring

theorem stepExprs_right (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) (j : Fin S.right.count) :
    (stepExprs (P := P) B Q N k (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd
      S.left.count (Fin.castAdd (1 + S.ordinaryDimension) j))))).eval z =
      B.wE⁻¹ * (z (Q.jH j) * Real.exp (-((S.right.intercept j : ℝ) * z Q.jL +
        (S.right.slope j : ℝ) * z Q.jW) * (1 - ((k : ℝ) + 1) / (N : ℝ)))) := by
  simp only [stepExprs, Fin.addCases_right, Fin.addCases_left]
  rw [rightLeaf_eval B Q N k z j]
  ring

theorem stepExprs_input (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) :
    (stepExprs (P := P) B Q N k (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd
      S.left.count (Fin.natAdd S.right.count (Fin.castAdd
        S.ordinaryDimension (0 : Fin 1))))))).eval z =
      (z Q.jPrev - S.stateCenter) / B.wZ := by
  simp only [stepExprs, Fin.addCases_right, Fin.addCases_left]
  exact inputLeaf_eval B Q z

theorem stepExprs_param (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) (j : Fin S.ordinaryDimension) :
    (stepExprs (P := P) B Q N k (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd
      S.left.count (Fin.natAdd S.right.count (Fin.natAdd 1 j)))))).eval z =
      B.wP⁻¹ * (z (Q.jP j) - S.parameterCenter j) := by
  simp only [stepExprs, Fin.addCases_right, Fin.addCases_left]
  rw [paramLeaf_eval B Q z j]
  ring

/-- The expression vector is the step-argument point. -/
theorem stepExprs_pt (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (hN : (N : ℝ) ≠ 0) (z : Space D) :
    (fun i => (stepExprs (P := P) B Q N k i).eval z) = nestStep B Q N k z := by
  apply mixed_ext
  · have h : sLen S (fun i => (stepExprs (P := P) B Q N k i).eval z) =
        (stepExprs (P := P) B Q N k (Fin.castAdd
          (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))
          (0 : Fin 1))).eval z := rfl
    rw [h, stepExprs_len B Q N k hN z, nestLen]
  · have h : sSl S (fun i => (stepExprs (P := P) B Q N k i).eval z) =
        (stepExprs (P := P) B Q N k (Fin.natAdd 1 (Fin.castAdd
          (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))
          (0 : Fin 1)))).eval z := rfl
    rw [h, stepExprs_slope B Q N k hN z, nestSlope]
  · have h : sE S (fun i => (stepExprs (P := P) B Q N k i).eval z) =
        (fun j => (stepExprs (P := P) B Q N k (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd
          (S.right.count + (1 + S.ordinaryDimension)) j)))).eval z) := rfl
    rw [h]
    funext j
    rw [stepExprs_left B Q N k z j, nestLeft]
  · have h : sH S (fun i => (stepExprs (P := P) B Q N k i).eval z) =
        (fun j => (stepExprs (P := P) B Q N k (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd
          S.left.count (Fin.castAdd (1 + S.ordinaryDimension) j))))).eval z) :=
      rfl
    rw [h]
    funext j
    rw [stepExprs_right B Q N k z j, nestRight]
  · have h : sIn S (fun i => (stepExprs (P := P) B Q N k i).eval z) =
        (stepExprs (P := P) B Q N k (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd
          S.left.count (Fin.natAdd S.right.count (Fin.castAdd
            S.ordinaryDimension (0 : Fin 1))))))).eval z := rfl
    rw [h, stepExprs_input B Q N k z, nestInput]
  · have h : sPar S (fun i => (stepExprs (P := P) B Q N k i).eval z) =
        (fun j => (stepExprs (P := P) B Q N k (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd
          S.left.count (Fin.natAdd S.right.count (Fin.natAdd 1 j)))))).eval z) :=
      rfl
    rw [h]
    funext j
    rw [stepExprs_param B Q N k z j, nestParam]

/-! ## Regularity -/

theorem lenLeaf_regular (B : StepBox S) (Q : StepSlots S D) (N : ℕ)
    (z : Space D) : ((lenLeaf (P := P) B Q N)).RegularAt z := by
  unfold lenLeaf
  exact ⟨trivial, trivial⟩

theorem slopeLeaf_regular (B : StepBox S) (Q : StepSlots S D) (N : ℕ)
    (z : Space D) : ((slopeLeaf (P := P) B Q N)).RegularAt z := by
  unfold slopeLeaf
  exact ⟨trivial, trivial⟩

theorem leftLeaf_regular (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) (j : Fin S.left.count) :
    ((leftLeaf (P := P) B Q N k j)).RegularAt z := by
  unfold leftLeaf
  exact ⟨trivial, ⟨trivial, trivial⟩⟩

theorem rightLeaf_regular (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) (j : Fin S.right.count) :
    ((rightLeaf (P := P) B Q N k j)).RegularAt z := by
  unfold rightLeaf
  exact ⟨trivial, ⟨trivial, trivial⟩⟩

theorem inputLeaf_regular (B : StepBox S) (Q : StepSlots S D) (z : Space D) :
    ((inputLeaf (P := P) B Q)).RegularAt z := by
  unfold inputLeaf
  exact ⟨⟨trivial, trivial⟩, trivial⟩

theorem paramLeaf_regular (B : StepBox S) (Q : StepSlots S D) (z : Space D)
    (j : Fin S.ordinaryDimension) :
    ((paramLeaf (P := P) B Q j)).RegularAt z := by
  unfold paramLeaf
  exact ⟨⟨trivial, trivial⟩, trivial⟩

theorem stepExprs_regular (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) (i) : (stepExprs (P := P) B Q N k i).RegularAt z := by
  refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_)
    (Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_)
      (Fin.addCases (fun _ => ?_) (fun _ => ?_))))) i
  · simp only [stepExprs, Fin.addCases_left]
    exact lenLeaf_regular B Q N z
  · simp only [stepExprs, Fin.addCases_right, Fin.addCases_left]
    exact slopeLeaf_regular B Q N z
  · simp only [stepExprs, Fin.addCases_right, Fin.addCases_left]
    exact leftLeaf_regular B Q N k z _
  · simp only [stepExprs, Fin.addCases_right, Fin.addCases_left]
    exact rightLeaf_regular B Q N k z _
  · simp only [stepExprs, Fin.addCases_right, Fin.addCases_left]
    exact inputLeaf_regular B Q z
  · simp only [stepExprs, Fin.addCases_right, Fin.addCases_left]
    exact paramLeaf_regular B Q z _

/-! ## The step as one expression -/

/-- The next state as a single terminal expression. -/
def stepNext (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) :
    TerminalExpression P :=
  .analytic _ B.op (stepExprs (P := P) B Q N k)

theorem stepNext_eval (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (hN : (N : ℝ) ≠ 0) (z : Space D) :
    (stepNext (P := P) B Q N k).eval z = B.op.value (nestStep B Q N k z) := by
  have h : (fun i => (stepExprs (P := P) B Q N k i).eval z) = nestStep B Q N k z :=
    stepExprs_pt B Q N k hN z
  simp only [stepNext, TerminalExpression.eval, h]

theorem stepNext_regular (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (hN : (N : ℝ) ≠ 0) (z : Space D)
    (hball : nestStep B Q N k z ∈ Metric.ball B.op.center B.op.radius) :
    (stepNext (P := P) B Q N k).RegularAt z := by
  refine ⟨fun i => stepExprs_regular B Q N k z i, ?_⟩
  have h : (fun i => (stepExprs (P := P) B Q N k i).eval z) = nestStep B Q N k z :=
    stepExprs_pt B Q N k hN z
  rw [h]
  exact hball

/-! ## Unit-square margins -/

/-- From a square below one to an absolute value below one. -/
theorem abs_lt_one_of_sq (t : ℝ) (h : t * t < 1) : |t| < 1 := by
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]

theorem single_le_of_sum {n : ℕ} (f : Fin n → ℝ) (hpos : ∀ i, 0 ≤ f i)
    (j : Fin n) : f j ≤ ∑ i, f i :=
  Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_univ j)

/-- Length margin: one minus the squared scaled length. -/
def mLenSq (B : StepBox S) (Q : StepSlots S D) (N : ℕ) : TerminalExpression P :=
  .add (.constant 1)
    (.mul (.constant (-1)) (.mul (lenLeaf (P := P) B Q N) (lenLeaf (P := P) B Q N)))

/-- Slope margin. -/
def mSlopeSq (B : StepBox S) (Q : StepSlots S D) (N : ℕ) : TerminalExpression P :=
  .add (.constant 1)
    (.mul (.constant (-1)) (.mul (slopeLeaf (P := P) B Q N) (slopeLeaf (P := P) B Q N)))

/-- Left-amplitude margin: one minus the sum of squares. -/
def mLeftSq (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) : TerminalExpression P :=
  .add (.constant 1) (.mul (.constant (-1)) (addFoldExpr _
    (fun j => .mul (leftLeaf (P := P) B Q N k j) (leftLeaf (P := P) B Q N k j))))

/-- Right-amplitude margin. -/
def mRightSq (B : StepBox S) (Q : StepSlots S D) (N k : ℕ) :
    TerminalExpression P :=
  .add (.constant 1) (.mul (.constant (-1)) (addFoldExpr _
    (fun j => .mul (rightLeaf (P := P) B Q N k j) (rightLeaf (P := P) B Q N k j))))

/-- Input margin. -/
def mInputSq (B : StepBox S) (Q : StepSlots S D) : TerminalExpression P :=
  .add (.constant 1)
    (.mul (.constant (-1)) (.mul (inputLeaf (P := P) B Q) (inputLeaf (P := P) B Q)))

/-- Parameter margin. -/
def mParamSq (B : StepBox S) (Q : StepSlots S D) : TerminalExpression P :=
  .add (.constant 1) (.mul (.constant (-1)) (addFoldExpr _
    (fun j => .mul (paramLeaf (P := P) B Q j) (paramLeaf (P := P) B Q j))))

theorem mLenSq_eval (B : StepBox S) (Q : StepSlots S D) (N : ℕ) (z : Space D) :
    (mLenSq (P := P) B Q N).eval z = 1 + -1 *
      ((lenLeaf (P := P) B Q N).eval z * (lenLeaf (P := P) B Q N).eval z) := by
  simp only [mLenSq, TerminalExpression.eval]

theorem mSlopeSq_eval (B : StepBox S) (Q : StepSlots S D) (N : ℕ) (z : Space D) :
    (mSlopeSq (P := P) B Q N).eval z = 1 + -1 *
      ((slopeLeaf (P := P) B Q N).eval z * (slopeLeaf (P := P) B Q N).eval z) := by
  simp only [mSlopeSq, TerminalExpression.eval]

theorem mLeftSq_eval (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) :
    (mLeftSq (P := P) B Q N k).eval z = 1 + -1 * ∑ j,
      ((leftLeaf (P := P) B Q N k j).eval z *
        (leftLeaf (P := P) B Q N k j).eval z) := by
  simp only [mLeftSq, TerminalExpression.eval, addFoldExpr_eval]

theorem mRightSq_eval (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (z : Space D) :
    (mRightSq (P := P) B Q N k).eval z = 1 + -1 * ∑ j,
      ((rightLeaf (P := P) B Q N k j).eval z *
        (rightLeaf (P := P) B Q N k j).eval z) := by
  simp only [mRightSq, TerminalExpression.eval, addFoldExpr_eval]

theorem mInputSq_eval (B : StepBox S) (Q : StepSlots S D) (z : Space D) :
    (mInputSq (P := P) B Q).eval z = 1 + -1 *
      ((inputLeaf (P := P) B Q).eval z * (inputLeaf (P := P) B Q).eval z) := by
  simp only [mInputSq, TerminalExpression.eval]

theorem mParamSq_eval (B : StepBox S) (Q : StepSlots S D) (z : Space D) :
    (mParamSq (P := P) B Q).eval z = 1 + -1 * ∑ j,
      ((paramLeaf (P := P) B Q j).eval z * (paramLeaf (P := P) B Q j).eval z) := by
  simp only [mParamSq, TerminalExpression.eval, addFoldExpr_eval]

/-- Positive margins put the scaled step arguments in the operation ball. -/
theorem stepMargins_ball (B : StepBox S) (Q : StepSlots S D) (N k : ℕ)
    (hN : (N : ℝ) ≠ 0) (z : Space D)
    (h0 : 0 < (mLenSq (P := P) B Q N).eval z)
    (h1 : 0 < (mSlopeSq (P := P) B Q N).eval z)
    (h2 : 0 < (mLeftSq (P := P) B Q N k).eval z)
    (h3 : 0 < (mRightSq (P := P) B Q N k).eval z)
    (h4 : 0 < (mInputSq (P := P) B Q).eval z)
    (h5 : 0 < (mParamSq (P := P) B Q).eval z) :
    nestStep B Q N k z ∈ Metric.ball B.op.center B.op.radius := by
  have hc : B.op.center = 0 := rfl
  have hr : B.op.radius = 1 := rfl
  rw [hc, hr, Metric.mem_ball, dist_zero_right, mixed_norm_lt_iff _ one_pos]
  have eL : sLen S (nestStep B Q N k z) = (lenLeaf (P := P) B Q N).eval z := by
    rw [nestLen, lenLeaf_eval B Q N hN z]
  have eW : sSl S (nestStep B Q N k z) = (slopeLeaf (P := P) B Q N).eval z := by
    rw [nestSlope, slopeLeaf_eval B Q N hN z]
  have eE : ∀ j, sE S (nestStep B Q N k z) j =
      (leftLeaf (P := P) B Q N k j).eval z := by
    intro j
    rw [nestLeft B Q N k z j, leftLeaf_eval B Q N k z j]
    ring
  have eH : ∀ j, sH S (nestStep B Q N k z) j =
      (rightLeaf (P := P) B Q N k j).eval z := by
    intro j
    rw [nestRight B Q N k z j, rightLeaf_eval B Q N k z j]
    ring
  have eZ : sIn S (nestStep B Q N k z) = (inputLeaf (P := P) B Q).eval z := by
    rw [nestInput, inputLeaf_eval B Q z]
  have eP : ∀ j, sPar S (nestStep B Q N k z) j =
      (paramLeaf (P := P) B Q j).eval z := by
    intro j
    rw [nestParam B Q N k z j, paramLeaf_eval B Q z j]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eL]
    have hsq : (lenLeaf (P := P) B Q N).eval z * (lenLeaf (P := P) B Q N).eval z < 1 := by
      have he := mLenSq_eval (P := P) B Q N z
      linarith [h0]
    exact abs_lt_one_of_sq _ hsq
  · rw [eW]
    have hsq : (slopeLeaf (P := P) B Q N).eval z * (slopeLeaf (P := P) B Q N).eval z < 1 := by
      have he := mSlopeSq_eval (P := P) B Q N z
      linarith [h1]
    exact abs_lt_one_of_sq _ hsq
  · rw [pi_norm_lt_iff one_pos]
    intro j
    rw [Real.norm_eq_abs, eE j]
    have hsq : (leftLeaf (P := P) B Q N k j).eval z * (leftLeaf (P := P) B Q N k j).eval z < 1 := by
      have hsum := single_le_of_sum
        (fun j => (leftLeaf (P := P) B Q N k j).eval z * (leftLeaf (P := P) B Q N k j).eval z)
        (fun i => mul_self_nonneg _) j
      have he := mLeftSq_eval (P := P) B Q N k z
      linarith [h2]
    exact abs_lt_one_of_sq _ hsq
  · rw [pi_norm_lt_iff one_pos]
    intro j
    rw [Real.norm_eq_abs, eH j]
    have hsq : (rightLeaf (P := P) B Q N k j).eval z * (rightLeaf (P := P) B Q N k j).eval z < 1 := by
      have hsum := single_le_of_sum
        (fun j => (rightLeaf (P := P) B Q N k j).eval z * (rightLeaf (P := P) B Q N k j).eval z)
        (fun i => mul_self_nonneg _) j
      have he := mRightSq_eval (P := P) B Q N k z
      linarith [h3]
    exact abs_lt_one_of_sq _ hsq
  · have hsq : (inputLeaf (P := P) B Q).eval z * (inputLeaf (P := P) B Q).eval z < 1 := by
      have he := mInputSq_eval (P := P) B Q z
      linarith [h4]
    rw [eZ]
    exact abs_lt_one_of_sq _ hsq
  · rw [pi_norm_lt_iff one_pos]
    intro j
    rw [Real.norm_eq_abs, eP j]
    have hsq : (paramLeaf (P := P) B Q j).eval z * (paramLeaf (P := P) B Q j).eval z < 1 := by
      have hsum := single_le_of_sum
        (fun j => (paramLeaf (P := P) B Q j).eval z * (paramLeaf (P := P) B Q j).eval z)
        (fun i => mul_self_nonneg _) j
      have he := mParamSq_eval (P := P) B Q z
      linarith [h5]
    exact abs_lt_one_of_sq _ hsq

#print axioms stepExprs_pt
#print axioms stepNext_regular
#print axioms stepMargins_ball

end Hilbert16.TerminalAnnuli

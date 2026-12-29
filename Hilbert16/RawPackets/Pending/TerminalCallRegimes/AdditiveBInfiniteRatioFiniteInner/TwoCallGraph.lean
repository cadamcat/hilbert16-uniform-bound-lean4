import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RightArgumentGraph
/-! # One finite graph with both independent source calls and the final strip

Both copied argument blocks are independent throughout the ambient domain.
Source admission and the final ordinary ball are imposed before graph ties.
Source: 10-terminal.tex:890–945; 11-counting.tex:734–778.
-/

noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (k : ℕ) (T : ℝ) (hT : 0 < T) (leftOp : BoundedAnalyticOperation (segmentCount S))
  (pc : AdmittedPrimitive (bDim S)) (pr : AdmittedPrimitive (segmentCount S))

def twoCallFamily : Fin 2 → PrimitiveCall (a + ((7 + bDim S) + segmentCount S)) :=
  ![terminalExtendCall (segmentCount S) (argumentBlockCall a 7 pc),
    argumentBlockCall a (7 + bDim S) pr]

def twoCallEquations (reference : ℝ) : Fin ((7 + bDim S) + segmentCount S) →
    TerminalExpression (twoCallFamily (a := a) (S := S) pc pr) :=
  fun j => callIndexLift (twoCallFamily (a := a) (S := S) pc pr) (fun _ : Fin 1 => 0)
    (rightGraphEquations C k T leftOp pc reference j)

def lastStripArguments (reference : ℝ) : Fin (segmentCount S) →
    TerminalExpression (twoCallFamily (a := a) (S := S) pc pr) :=
  subdivisionArgumentExpressions C _
    ((terminalExtensionOldEmbedding a 7 (bDim S)).trans
      (terminalExtensionOldEmbedding a (7 + bDim S) (segmentCount S))) k T 0 3
    (.add (.primitive 1 []) (.constant reference))

def lastStripExpression (reference : ℝ) (rightOp : BoundedAnalyticOperation (segmentCount S)) :
    TerminalExpression (twoCallFamily (a := a) (S := S) pc pr) :=
  .analytic _ rightOp (lastStripArguments C k T pc pr reference)

def twoCallGraph (reference : ℝ) (rightOp : BoundedAnalyticOperation (segmentCount S)) :
    RegularGraph a ((7 + bDim S) + segmentCount S) :=
  guardedGraph (rightArgumentGraph C k T hT leftOp pc reference)
    {z | (argumentBlockCall a (7 + bDim S) pr).arguments z ∈ pr.kernel.domain ∧
      (lastStripExpression C k T pc pr reference rightOp).RegularAt z}
    ((terminalExpression_regular_open
      (.primitive (P := twoCallFamily (a := a) (S := S) pc pr) 1 [])).inter
      (terminalExpression_regular_open (lastStripExpression C k T pc pr reference rightOp)))

theorem twoCallGraph_finite (reference : ℝ) (rightOp : BoundedAnalyticOperation (segmentCount S))
    (z : Space (a + ((7 + bDim S) + segmentCount S)))
    (hz : z ∈ (twoCallGraph C k T hT leftOp pc pr reference rightOp).ambient) :
    ∀ j, (twoCallEquations C k T leftOp pc pr reference j).RegularAt z ∧
      (twoCallEquations C k T leftOp pc pr reference j).eval z =
        (twoCallGraph C k T hT leftOp pc pr reference rightOp).equation z j := by
  intro j
  have h := rightArgumentGraph_finite C k T hT leftOp pc reference z hz.1 j
  exact ⟨(callIndexLift_regular _ _ _ _).mpr h.1, (callIndexLift_eval _ _ _ _).trans h.2⟩

theorem twoCallGraph_calls_admitted (reference : ℝ) (rightOp : BoundedAnalyticOperation (segmentCount S))
    (z : Space (a + ((7 + bDim S) + segmentCount S)))
    (hz : z ∈ (twoCallGraph C k T hT leftOp pc pr reference rightOp).ambient) :
    ∀ j, (twoCallFamily (a := a) (S := S) pc pr j).arguments z ∈
      (twoCallFamily (a := a) (S := S) pc pr j).primitive.kernel.domain := by
  intro j
  fin_cases j
  · change (terminalExtendCall (segmentCount S) (argumentBlockCall a 7 pc)).arguments z ∈ pc.kernel.domain
    rw [terminalExtendCall_arguments]
    exact hz.1.2
  · exact hz.2.1

theorem twoCallGraph_expression_regular (reference : ℝ)
    (rightOp : BoundedAnalyticOperation (segmentCount S))
    (z : Space (a + ((7 + bDim S) + segmentCount S)))
    (hz : z ∈ (twoCallGraph C k T hT leftOp pc pr reference rightOp).ambient) :
    (lastStripExpression C k T pc pr reference rightOp).RegularAt z := hz.2.2

theorem twoCallGraph_old_domain (reference : ℝ) (rightOp : BoundedAnalyticOperation (segmentCount S)) :
    (twoCallGraph C k T hT leftOp pc pr reference rightOp).base ⊆ K.domain :=
  fun _ hx => hx.1.1.1.1

end Hilbert16.RawPackets.AdditiveBActionNormalization

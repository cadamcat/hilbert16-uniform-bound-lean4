import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
/-! # Every later finite jet order on the same one-scale source contours -/

namespace Hilbert16.Blueprint

/-- Higher-order requests keep the original source contours and chosen
join epsilon. Only the finite jet order, larger side weight and numerical
constant change. Each fixed later order has its own constant, bounded by the
old constant and the order alone (so a family of completions at one order has
a common constant).
Source: 03-separation.tex:78–112; 04-calculus.tex:34–77. -/
def OneScaleGeometryCompletionStatement : Prop :=
  ∀ (P : FreePath singleFreeSignature) (G : AngularGeometry P),
    (∀ sign z, z ∈ (G.room sign 0).domain → P.freeLog z 0 = Complex.exp z) →
    ∀ (N : ℕ) (weight : ℝ), G.sideWeight ≤ weight → ∃ Q : AngularGeometry P,
      Q.jetOrder = N ∧ Q.sideWeight = weight ∧
      (G.constant ≤ Q.constant ∧
        Q.constant ≤ max G.constant (Real.exp 1 + (N.factorial : ℝ) + 1)) ∧
      Q.room = G.room ∧ Q.commonStart = G.commonStart ∧
      Q.determination = G.determination ∧ Q.sideDefining = G.sideDefining ∧
      Q.sidePower = G.sidePower ∧ Q.epsilon = G.epsilon ∧ Q.error = G.error ∧
      Q.polylogPower = G.polylogPower ∧ Q.bufferPower = G.bufferPower

end Hilbert16.Blueprint

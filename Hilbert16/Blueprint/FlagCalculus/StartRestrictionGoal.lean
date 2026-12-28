import Hilbert16.Blueprint.FlagGeometry
/-! # Moving an original angular source start farther out -/

namespace Hilbert16.Blueprint

/-- Increasing the common start changes only the left boundary of each
original angular band. Functions, determinations and quantitative constants
remain exactly the original ones. Source: 03-separation.tex:91–112;
04-calculus.tex:46–77. -/
def AngularStartRestrictionStatement : Prop :=
  ∀ (m k : ℕ) (F : FlagSignature m k) (P : FreePath F) (G : AngularGeometry P) (s : ℝ),
    G.commonStart ≤ s → ∃ Q : AngularGeometry P,
      Q.commonStart = s ∧ Q.determination = G.determination ∧
      Q.sideDefining = G.sideDefining ∧ Q.sideWeight = G.sideWeight ∧
      Q.sidePower = G.sidePower ∧ Q.epsilon = G.epsilon ∧ Q.constant = G.constant ∧
      Q.error = G.error ∧ Q.jetOrder = G.jetOrder ∧
      Q.polylogPower = G.polylogPower ∧ Q.bufferPower = G.bufferPower ∧
      (∀ sign j, (Q.room sign j).start = s ∧
        (Q.room sign j).lower = (G.room sign j).lower ∧
        (Q.room sign j).good = (G.room sign j).good ∧
        (Q.room sign j).side = (G.room sign j).side ∧
        (Q.room sign j).upper = (G.room sign j).upper ∧
        (Q.room sign j).collarWidth = (G.room sign j).collarWidth ∧
        (Q.room sign j).sideWidth = (G.room sign j).sideWidth) ∧
      (∀ sign j, (Q.room sign j).domain = (G.room sign j).domain ∩ {z | s < z.re}) ∧
      (∀ sign j, (Q.room sign j).collar = (G.room sign j).collar ∩ {z | s < z.re}) ∧
      (∀ sign j, (Q.room sign j).fringe = (G.room sign j).fringe ∩ {z | s < z.re})

end Hilbert16.Blueprint

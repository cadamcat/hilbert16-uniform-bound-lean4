import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Common jets of replies with the same independent inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Set Filter Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d} {D U : Set ℂ}
  {input target : ℂ → ComplexSpace d}

/-- Two returned determinations read the same independent jet when they use
the same lift and the same independent input at the comparison point.
Source: 04-calculus.tex:90–109,223–241. -/
theorem LiftedEvaluation.sameSourceJetAt (E : LiftedEvaluation g D input)
    (V : LiftedEvaluation g U target) (lift : E.lift = V.lift) {z : ℂ}
    (same : input z = target z) (hz : z ∈ D) (hw : z ∈ U)
    (word : List (ComplexDerivativeSlot d)) : E.jet word z = V.jet word z := by
  obtain ⟨W, r, _, lives, tag, localJet⟩ := E.locally_represented z hz
  obtain ⟨point, jets⟩ := localJet z ⟨lives, hz⟩
  let rep : RepresentativeAt g V.lift (target z) :=
    ⟨r, same ▸ point, tag.trans lift⟩
  exact (jets word).trans (by
    rw [same]
    exact (evaluation_jet_at_representative V hw rep word).symm)

#print axioms LiftedEvaluation.sameSourceJetAt
end Hilbert16.Blueprint

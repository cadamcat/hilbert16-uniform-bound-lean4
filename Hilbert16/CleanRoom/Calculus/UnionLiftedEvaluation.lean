import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Tools.JointLawReplyJets
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawAgreement
/-! # The common lifted evaluation on the union of two open rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.LiftedEvaluation

open Set Hilbert16.FramePolynomial

variable {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d} {D U : Set ℂ}
  {input : ℂ → ComplexSpace d}

open Classical in
/-- The selected common lift reads all jets on the union of the open
coverage sets. Each original evaluation supplies its local value there.
Source: 04-calculus.tex:90–109,223–241,407–429. -/
def unionAtSameLift (E : LiftedEvaluation g D input) (V : LiftedEvaluation g U input)
    (openD : IsOpen D) (openU : IsOpen U) (same : E.lift = V.lift) :
    LiftedEvaluation g (D ∪ U) input where
  lift := E.lift
  jet := fun word z => if z ∈ D then E.jet word z else V.jet word z
  locally_represented := by
    intro z hz
    rcases hz with hD | hU
    · obtain ⟨W, r, room, lives, tag, evaluate⟩ := E.locally_represented z hD
      refine ⟨W ∩ D, r, room.inter openD, ⟨lives, hD⟩, tag, fun w hw => ?_⟩
      obtain ⟨domain, jets⟩ := evaluate w hw.1
      exact ⟨domain, fun word => (ite_eq_left hw.1.2).trans (jets word)⟩
    · obtain ⟨W, r, room, lives, tag, evaluate⟩ := V.locally_represented z hU
      refine ⟨W ∩ U, r, room.inter openU, ⟨lives, hU⟩, tag.trans same.symm, fun w hw => ?_⟩
      obtain ⟨domain, jets⟩ := evaluate w hw.1
      refine ⟨domain, fun word => ?_⟩
      by_cases h : w ∈ D
      · rw [ite_eq_left h]
        exact (E.sameSourceJetAt V same rfl h hw.1.2 word).trans (jets word)
      · rw [ite_eq_right h]
        exact jets word

/-- On each point of the left coverage set, the union keeps its jets. -/
theorem unionAtSameLift_left (E : LiftedEvaluation g D input) (V : LiftedEvaluation g U input)
    (openD : IsOpen D) (openU : IsOpen U) (same : E.lift = V.lift) {z : ℂ} (h : z ∈ D)
    (word : List (ComplexDerivativeSlot d)) :
    (E.unionAtSameLift V openD openU same).jet word z = E.jet word z := by
  simp [unionAtSameLift, h]

#print axioms unionAtSameLift
end Hilbert16.Blueprint.LiftedEvaluation

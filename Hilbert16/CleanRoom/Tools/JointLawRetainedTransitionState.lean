import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawRetainedTransitionExtension
import Hilbert16.InversePackets.ImplicitTrial.OriginalRawChildTail.Loss
/-! # Selected states with a retained transition inventory -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A subinventory of paid transitions has exactly the state's numerical
controls. Source: 03-separation.tex:91–112,132–147;
04-calculus.tex:34–77,141–158. -/
theorem retainedTransitionRequest_refines (request : PacketRequest m n k b)
    {ts : List (TransitionRequest m)} (paid : ∀ t ∈ ts, t ∈ request.transitions) :
    ({ request with transitions := ts } : PacketRequest m n k b).Refines request :=
  ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl, paid, Subset.rfl,
    le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩

/-- The state's packet bounds are read at the same backward cut with the
requested transition inventory. The actual tests and atom evaluations
supply every retained source. Source: 03-separation.tex:91–112,132–147,191–205;
04-calculus.tex:34–77,95–127. -/
def retainTransitionState (S : PacketPathState C) (ts : List (TransitionRequest m))
    (paid : ∀ t ∈ ts, t ∈ S.request.transitions) : PacketPathState C :=
  let fit := retainedTransitionRequest_refines S.request paid
  { request := { S.request with transitions := ts }
    family := S.family.weaken fit rfl
    evaluation := fun i => (S.evaluation i).weaken fit
    bounds := Hilbert16.InversePackets.DifferentiatedPacketBounds.weaken S.bounds fit rfl rfl rfl }

#print axioms retainedTransitionRequest_refines
#print axioms retainTransitionState
end Hilbert16.CleanRoom.JointGrowth

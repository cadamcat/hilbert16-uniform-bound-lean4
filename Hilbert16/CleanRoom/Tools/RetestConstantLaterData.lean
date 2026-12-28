import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.HeldPreparationLists
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.ElementaryBackstep
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailAtlas
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Bounds
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Carrier
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.History
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Projection
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Requests
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.Pending.TailKeepsHeldDemands
import Hilbert16.OwningSymbols.Tails
/-! # Actual later data for the constant coefficients of a linear square -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets
open Set Filter Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives
open OperationalLaterTailData
open private constTailTrunc constTailTransition constTailBounds from Hilbert16.OwningSymbols.Pending.TailConst

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem truncation_eq_of_cutoff_eq {T : PacketTree m n b} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ} {P Q : PrefixTruncation T sign j α M}
    (same : P.cutoff = Q.cutoff) : P = Q := by
  obtain ⟨cp,dp,tp,ep⟩ := P
  obtain ⟨cq,dq,tq,eq⟩ := Q
  change cp = cq at same
  subst cq
  have terms : tp = tq := by
    apply Finset.ext
    intro a
    rw [ep a,eq a]
  subst tq
  rfl

/-- The selected constant tail uses the canonical finite cutoffs and no
supported defects. Its retained evaluations already give every operational
history needed for the nonterminal later coefficient. -/
theorem constantTail_supportedChoices (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (c : ℂ) :
    History.SupportedChoices (constTail_backstep C D p (0 : Space p.val) c) := by
  intro h _ _ _
  let stable := constTail_backstep C D p (0 : Space p.val) c
  have back : h.aligned.backstep ≤ (D.availability.state h.base).request.backstep :=
    (h.aligned_refines stable).2.2.2.2.2.2.2.2.2.2.1
  let TB := constTailBoundsOf C p 0 c h.aligned (laterPart_prefix p h.preparation.plan.working)
    (D.availability.state h.base).family (D.availability.state h.base).evaluation
    (D.availability.state h.base).bounds back
  refine ⟨TB,?_,?_⟩
  · intro t ht
    apply truncation_eq_of_cutoff_eq
    rfl
  · intro i sign j α htail ha word hw direction
    dsimp only
    intro q
    exact Fin.elim0 q

/-- The original constant coefficient carries full later data at any
nonterminal owning depth, using the same actual source context. -/
theorem exists_constantOperationalLaterData (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (c : ℂ) (laws : (constTailCoreOf C D p 0 c).KeepsHeldDemands) (planHeld : PlanKeepsHeld D) :
    Nonempty (LaterTailData C (operationalLaterTailAtlas (constTailCoreOf C D p 0 c))) :=
  exists_source_truncated_later_tail_data C D p _ _ laws (fun _ _ sub => sub) planHeld
    (constTail_backstep C D p 0 c)
    (constantTail_supportedChoices C D p c)

#print axioms constantTail_supportedChoices
#print axioms exists_constantOperationalLaterData

end Hilbert16.InversePackets

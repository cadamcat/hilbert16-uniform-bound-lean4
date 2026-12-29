import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.OwningSymbols.Pending.PreparedNextHeld
import Hilbert16.Blueprint.FlagCalculus.SourcePlanKeepsHeld
/-! # The held demands of the next derivative request

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313,356–402.
-/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C} {slot : ComplexDerivativeSlot (n + k)}
  {D : PacketData C} {K : DerivativeConstruction C S slot}

/-- The source plans of two requests keep the held demands. -/
theorem derivativeMonotoneSrc_held {R L : PacketRequest m n k b} (kept : HeldDemandsKept R L) :
    HeldDemandsKept (derivativeMonotoneSrc K R) (derivativeMonotoneSrc K L) := by
  obtain ⟨words, items, entries⟩ := buildInitialSourcePlan_heldDemandsKept K.core kept
  exact ⟨words, ⟨items.labels, items.uses, items.normalizations, items.transitions,
    items.earlierTransitions⟩, entries⟩

/-- A native answer which pays the prepared request of the reached derivative
request pays the next one at every held join. -/
theorem derivativeMonotoneNextRequest_held {Q R L : PacketRequest m n k b}
    (reads : PreparationReadsWords K.evaluationMap.prepare)
    (refines : (K.evaluationMap.prepare (derivativeMonotoneRaised D K R)).Refines Q)
    (kept : HeldDemandsKept ((derivativeMonotoneRaised D K R).overlay Q) L) :
    HeldDemandsKept Q (derivativeMonotoneNextRequest D K Q L) := by
  have listed := (listsFixedZeros_buildInitialSourcePlan K.core
    ((derivativeMonotoneRaised D K R).overlay Q)).of_core C
  have zeros : ListsFixedZeros C (derivativeMonotoneSrc K ((derivativeMonotoneRaised D K R).overlay Q)) :=
    ⟨listed.1, listed.2⟩
  have items := (K.evaluationMap.nextHeld refines
    (derivativeMonotoneSourcePlan_overlay_sameShape K.core R Q (derivativeMonotoneRaise D K R))
    rfl Finset.Subset.rfl zeros (derivativeMonotoneSrc_held (K := K) kept)).raiseSideWeight
      (derivativeMonotoneRaise D K L)
  exact ⟨derivativeMonotoneNextRequest_wordsKept reads refines kept.words, items.1, items.2⟩

end Hilbert16.InversePackets.DatumEstimates

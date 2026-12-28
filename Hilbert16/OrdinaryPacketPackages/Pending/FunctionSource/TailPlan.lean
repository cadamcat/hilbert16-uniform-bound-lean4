import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.HeldPreparationLists
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourcePlanKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Map
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.TailEvaluation
import Hilbert16.OrdinaryPacketPackages.Pending.PlannedBackgroundTerms
/-! # Finite plans retaining the original background-tail demands -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {start : Fin (m + 1)} {V : LaterTailAtlas Tag F n b start}

def tailDemand {C : PacketCore Tag F n b} (D : LaterTailData C V)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with labels := (D.plan R).working.labels
           domainUses := (D.plan R).working.domainUses }

def tailDemandRefines {C : PacketCore Tag F n b} (D : LaterTailData C V)
    (R : PacketRequest m n k b) : R.Refines (tailDemand D R) :=
  ⟨(D.plan R).refines.1, Subset.rfl, Subset.rfl,
    (D.plan R).refines.2.2.2.1, le_rfl, fun _ => le_rfl, fun _ h => h,
    Subset.rfl, le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩

/-- The labels and uses of the selected tail plan keep the held demands of the
request itself. Source: 03-separation.tex:132–147; 04-calculus.tex:101–127. -/
theorem tailDemand_held {C : PacketCore Tag F n b} (D : LaterTailData C V)
    {L R : PacketRequest m n k b} (zeros : ListsFixedZeros C L) (kept : HeldDemandsKept L R) :
    HeldDemandsKept (tailDemand D L) (tailDemand D R) := by
  obtain ⟨items, entries⟩ := D.plan_held zeros kept
  have joins : (D.plan L).working.retainedJoins = L.retainedJoins := D.availability.initial_joins L
  have labels := (D.plan L).refines.1
  refine ⟨kept.words, ⟨?_, ?_, kept.items.normalizations, ?_, kept.items.earlierTransitions⟩, ?_⟩
  · intro j joined x listed near
    exact items.labels j (joins.symm ▸ joined) x listed near
  · intro j joined u listed near
    exact items.uses j (joins.symm ▸ joined) u listed near
  · intro j joined t listed near fresh
    exact labels (kept.items.transitions j joined t listed near fresh)
  · intro j joined
    obtain ⟨labelEntries, useEntries, _⟩ := entries j (joins.symm ▸ joined)
    exact ⟨labelEntries, useEntries, fun t listed fresh deeper =>
      labels ((kept.entries j joined).2.2 t listed fresh deeper)⟩

def tailPreplan (P : RealPacketField Tag F n b) (I : Input n b)
    (D : LaterTailData P.core V) (R : PacketRequest m n k b) :
    PlannedPacketRequest (I.core P) R :=
  { (buildInitialSourcePlan (I.core P)
      (tailDemand D R)).toPlannedPacketRequest with
    refines := (tailDemandRefines D R).trans
      (buildInitialSourcePlan (I.core P) (tailDemand D R)).refines }

/-- The finite function plan of an arbitrary request over the selected tail's
plan. Its lists are those of the source plan of the request itself.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158. -/
def demandPlan (P : RealPacketField Tag F n b) (I : Input n b)
    (D : LaterTailData P.core V) (S : PacketRequest m n k b) :
    PlannedPacketRequest (I.core P) S :=
  let source := buildInitialSourcePlan (I.core P) S
  let base := D.plan ((I.map P).prepare source.working)
  have refines : source.working.Refines base.working := ((I.map P).refines _).trans base.refines
  { source.toPlannedPacketRequest.ofOverlay base refines
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ with
    backgroundTruncation := fun l sign i t ht matchAt =>
      base.backgroundTruncation l sign i t (refines.2.2.2.2.2.2.1 t ht) matchAt
    backgroundTruncation_terms := fun l sign i t ht matchAt =>
      base.backgroundTruncation_terms l sign i t (refines.2.2.2.2.2.2.1 t ht) matchAt
    background_child_use := fun l sign i t ht matchAt a ha =>
      source.background_child_use l sign i t ht matchAt a
        (plannedBackgroundTerm_mem_source base l sign i t (refines.2.2.2.2.2.2.1 t ht) matchAt
          (base.backgroundTruncation_terms _ _ _ _ _ _) ha) }

/-- The function plan retaining the tail's own demands: the plan of the
request with the labels and uses of the tail plan added. -/
def tailPlan (P : RealPacketField Tag F n b) (I : Input n b)
    (D : LaterTailData P.core V) (R : PacketRequest m n k b) :
    PlannedPacketRequest (I.core P) R :=
  { demandPlan P I D (tailDemand D R) with
    refines := (tailDemandRefines D R).trans (demandPlan P I D (tailDemand D R)).refines }

def tailPlanOriginalLabels (P : RealPacketField Tag F n b) (I : Input n b)
    (D : LaterTailData P.core V) (R : PacketRequest m n k b) :
    (D.plan R).working.labels ⊆ (tailPlan P I D R).working.labels :=
  (buildInitialSourcePlan (I.core P) (tailDemand D R)).refines.1

def tailPlanOriginalUses (P : RealPacketField Tag F n b) (I : Input n b)
    (D : LaterTailData P.core V) (R : PacketRequest m n k b) :
    ∀ u ∈ (D.plan R).working.domainUses, u ∈ (tailPlan P I D R).working.domainUses :=
  (buildInitialSourcePlan (I.core P) (tailDemand D R)).refines.2.2.2.1

def tailPlanWorking (P : RealPacketField Tag F n b) (I : Input n b)
    (D : LaterTailData P.core V) (R : PacketRequest m n k b) :
    (tailPlan P I D R).working =
      (tailPreplan P I D R).working.overlay
        (D.plan ((I.map P).prepare (tailPreplan P I D R).working)).working :=
  rfl

/-- The function plan of a selected tail pays the held items and entering
prefixes. Its lists are those of the finite source plan, and its normalizations
are chosen by the tail's own plan.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:101–127,280–304. -/
theorem tailPlan_held (P : RealPacketField Tag F n b) (I : Input n b)
    (D : LaterTailData P.core V) :
    PreparationKeepsHeld (I.core P) (fun R => (tailPlan P I D R).working) := by
  intro L R zeros kept
  have source : HeldDemandsKept (tailPreplan P I D L).working (tailPreplan P I D R).working :=
    buildInitialSourcePlan_heldDemandsKept (I.core P) (tailDemand_held D (zeros.of_core P.core) kept)
  have listed : ListsFixedZeros P.core (tailPreplan P I D L).working :=
    (zeros.mono (tailPreplan P I D L).refines).of_core P.core
  have prepared := (I.map P).prepare_held listed source
  have demand : HeldDemandsKept ((I.map P).prepare (tailPreplan P I D L).working)
      ((I.map P).prepare (tailPreplan P I D R).working) :=
    ⟨fun held => source.words held, prepared.1, prepared.2⟩
  have base := D.plan_held (listed.mono ((I.map P).refines _)) demand
  have joins : (tailPlan P I D L).working.retainedJoins = (tailPreplan P I D L).working.retainedJoins :=
    (D.availability.initial_joins _).trans ((I.map P).controlsSame _).retainedJoins
  refine ⟨⟨?_, ?_, base.1.normalizations, ?_, ?_⟩, ?_⟩
  · intro j joined x asked near
    exact source.items.labels j (joins ▸ joined) x asked near
  · intro j joined u asked near
    exact source.items.uses j (joins ▸ joined) u asked near
  · intro j joined t asked near fresh
    exact source.items.transitions j (joins ▸ joined) t asked near fresh
  · intro j joined t asked near
    exact source.items.earlierTransitions j (joins ▸ joined) t asked near
  · intro j joined
    exact source.entries j (joins ▸ joined)

#print axioms tailPlan_held

def tailPlanComparisons (P : RealPacketField Tag F n b) (I : Input n b)
    (D : LaterTailData P.core V) (R : PacketRequest m n k b) :
    (tailPlan P I D R).comparisons = (D.plan ((I.map P).prepare (tailPreplan P I D R).working)).comparisons :=
  rfl

end Hilbert16.OrdinaryPacketPackages.FunctionSource

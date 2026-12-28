import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.HeldPreparationLists
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailAtlas
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Carrier
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.History
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Initial
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Next
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Plan
import Hilbert16.OwningSymbols.Pending.TailKeepsHeldDemands
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
/-! # Complete data of a source-truncated operational tail at its own band -/

noncomputable section

namespace Hilbert16.InversePackets.OperationalLaterTailData

open Hilbert16.Blueprint Hilbert16.OwningSymbols Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {g : Bool → LiftedFunction Tag (n + k)}
  (T : PacketTailCore C D p 0 g)

private theorem history_room (h : History T) (sign : Bool) (j : Fin m) :
    (h.state.family.test ()).geometry.room sign j =
      ((D.availability.state h.base).family.test ()).geometry.room sign j :=
  ((D.availability.state h.base).family.test ()).weaken_room_of_backstep
    h.working_refines rfl sign j

def availability (laws : T.KeepsHeldDemands) (reads : TailDemandReadsWords T) : PacketAvailability C (tailPlan T) where
  History := History T
  state := History.state
  free_rules := fun h => D.availability.free_rules h.base
  next := fun h R hr kept => History.next h R hr laws reads kept
  requested := fun h R hr kept => History.next_requested h R hr laws reads kept
  compatible := fun h R hr kept => History.next_compatible h R hr laws reads kept
  initial_joins := fun R => sourcePlan_joins T (finitePreparation (C := C) p T.atlas R)
  extension_joins := fun h R hr kept => History.next_joins h R hr laws reads kept
  clock_expression := fun h => D.availability.clock_expression h.base
  gap_expressions := fun h => D.availability.gap_expressions h.base
  same_path := fun h R' hr kept =>
    D.availability.same_path h.base _ (h.next_base_extension R' hr) (History.next_held laws reads h kept)
  anchor := fun h R' hr kept =>
    D.availability.anchor h.base _ (h.next_base_extension R' hr) (History.next_held laws reads h kept)
  lifts := fun h R' hr kept =>
    D.availability.lifts h.base _ (h.next_base_extension R' hr) (History.next_held laws reads h kept)
  joins := fun h R' hr kept sign j hj => by
    rw [history_room T, history_room T]
    exact D.availability.joins h.base _ (h.next_base_extension R' hr) (History.next_held laws reads h kept) sign j hj
  join_collars := fun h R' hr kept sign j hj => by
    rw [history_room T, history_room T]
    exact D.availability.join_collars h.base _ (h.next_base_extension R' hr) (History.next_held laws reads h kept) sign j hj
  collar_window := fun h R hr kept => History.next_collar_window h R hr laws reads kept
  through_anchors := fun R targets => initial_histories T R targets

/-- Expose the jointly supported choice on the actual histories.
Source: 03-separation.tex:174–205 and 04-calculus.tex:356–402,407–429. -/
def tailData (laws : T.KeepsHeldDemands) (reads : TailDemandReadsWords T)
    (planHeld : PlanKeepsHeld D) (stable : Hilbert16.IndependentDerivatives.TailBackstepStable T)
    (hsrc : History.SupportedChoices stable) : LaterTailData C (operationalLaterTailAtlas T) where
  plan := tailPlan T
  plan_held := tailPlan_keepsHeld T laws reads planHeld
  root_requested := fun R sign => (finitePreparation (C := C) p T.atlas R).roots sign
  root_fringe_use := fun R sign j hj =>
    (finitePreparation (C := C) p T.atlas R).root_fringe sign j hj
  truncation := fun _ t _ _ =>
    sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues t.budget
  child_use := fun R t ht _ a ha => (finitePreparation (C := C) p T.atlas R).child_use t ht a ha
  availability := availability T laws reads
  history_tail := fun h => History.tail h stable
  history_bounds := History.bounds stable hsrc

end Hilbert16.InversePackets.OperationalLaterTailData

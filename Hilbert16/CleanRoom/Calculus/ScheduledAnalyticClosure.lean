import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticDemands
import Hilbert16.CleanRoom.Calculus.ScheduledCloseChildren
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # Closed analytic requests on the selected product

The parent and all matching main and background children used at
a transition are already uses of the closed output. Passing to the
joint demand of the arguments therefore preserves the held items,
the entering prefixes and the requested derivative words.
Source: `03-separation.tex:91–112,132–147,191–205`,
`04-calculus.tex:141–158,245–306,417–429,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.AnalyticOperations
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.CleanRoom.Series (ClosedItems)
open private mem_sourcePlanUses mainParent_mem from Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (A.core i)}
  {R Q : PacketRequest m n k b}
  (H : RegularOperation A coeff) (rm : Room A H.domain)

local notation "tree" => Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H

theorem childUses_covered (closed : ClosedDemands (core H rm) Q) :
    ∀ u ∈ (childUses C tree Q).domainUses, u ∈ Q.domainUses := by
  intro u mem
  rcases List.mem_append.mp mem with given | generated
  · exact given
  obtain ⟨t, used, asked⟩ := List.mem_flatMap.mp generated
  rcases List.mem_cons.mp asked with rfl | child
  · exact closed.uses _ ((mem_sourcePlanUses (core H rm) Q _).mpr (Or.inr
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (mainParent_mem (core H rm) Q t used))))))
  · have read : ClosedItems (core H rm) Q := ⟨closed.children.main, closed.children.background⟩
    exact read.coversChildUses used child

theorem memberRequest_items_held (closed : ClosedDemands (core H rm) Q)
    (held : HeldItemsCovered R Q) (entries : HeldEntryPrefixes R Q) :
    HeldItemsCovered (memberRequest A tree R) (memberRequest A tree Q) ∧
      HeldEntryPrefixes (memberRequest A tree R) (memberRequest A tree Q) := by
  have keep : HeldItemsCovered (childUses C tree R) (childUses C tree Q) :=
    ⟨held.labels, fun j hj u mem early => List.mem_append_left _
      (held.uses j hj u (childUses_covered H rm closed u mem) early),
      held.normalizations, held.transitions, held.earlierTransitions⟩
  have prefixes : HeldEntryPrefixes (childUses C tree R) (childUses C tree Q) := by
    intro j hj
    obtain ⟨labels, uses, transitions⟩ := entries j hj
    exact ⟨labels, fun u mem fresh => uses u (childUses_covered H rm closed u mem)
      (fun old => fresh (List.mem_append_left _ old)), transitions⟩
  exact memberRequest_of_childUses A tree keep prefixes

theorem memberRequest_held (closed : ClosedDemands (core H rm) Q)
    (held : HeldDemandsKept R Q) (entries : HeldEntryPrefixes R Q) :
    HeldDemandsKept (memberRequest A tree R) (memberRequest A tree Q) ∧
      HeldEntryPrefixes (memberRequest A tree R) (memberRequest A tree Q) := by
  obtain ⟨items, entry⟩ := memberRequest_items_held H rm closed held.2 entries
  exact ⟨⟨memberRequest_wordsKept A tree held.words, items, entry⟩, entry⟩

#print axioms childUses_covered
#print axioms memberRequest_items_held
#print axioms memberRequest_held

end Hilbert16.CleanRoom.PositiveAnalytic

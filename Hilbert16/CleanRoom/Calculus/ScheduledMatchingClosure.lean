import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledCloseChildren
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DerivItemLists
import Hilbert16.Retest.FormalArray
/-! # Operand demands closed only under the matching truncations

At a later transition the rule needs the children of the requested
truncation on its own fringe, including matching background uses.
The transition's list of domains pays for these uses. The room of
the earlier requests is therefore unchanged when the new items fit.
Source: `03-separation.tex:91–112,132–147,191–205,1146–1162`;
`04-calculus.tex:34–77,141–158,223–241,291–313,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.OwningSymbols
open Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b}

def ListsChildDomains (C : PacketCore Tag F n b) : Prop :=
  ∀ t w, w ∈ childUses C t → ∀ U ∈ C.useDomains w, U ∈ C.transitionDomains t

theorem ordinaryRoomFits_closeChildren {O : OrdinaryRoom n b}
    (listed : ListsChildDomains C) (closed : ClosedItems C R)
    (fit : OrdinaryRoomFits C (R.withRoom O) Q) :
    OrdinaryRoomFits C (R.withRoom O) (closeChildren C Q) := by
  refine ⟨fun sign label last added => fit.1 sign label last ?_, fit.2.1, fun U added => fit.2.2 U ?_⟩
  · rcases added with label | ⟨u, member, fresh, side, same⟩ | tr
    · exact Or.inl label
    · rcases List.mem_append.mp member with used | generated
      · exact Or.inr (Or.inl ⟨u, used, fresh, side, same⟩)
      obtain ⟨t, asked, child⟩ := List.mem_flatMap.mp generated
      refine Or.inr (Or.inr ⟨t, asked, fun old => fresh (closed.coversChildUses old child), ?_⟩)
      rcases childUses_cases child with ⟨a, ha, lt, rfl⟩ | ⟨l, s, j, a, _, ha, lt, rfl⟩
      · subst sign
        exact ⟨a, lt, Or.inl ⟨rfl, ha, same.symm⟩⟩
      · subst sign
        exact ⟨a, lt, Or.inr ⟨j, l, ha, same.symm⟩⟩
    · exact Or.inr (Or.inr tr)
  · rcases added with tr | label | ⟨u, member, fresh, domain⟩
    · exact Or.inl tr
    · exact Or.inr (Or.inl label)
    rcases List.mem_append.mp member with used | generated
    · exact Or.inr (Or.inr ⟨u, used, fresh, domain⟩)
    obtain ⟨t, asked, child⟩ := List.mem_flatMap.mp generated
    exact Or.inl ⟨t, asked, fun old => fresh (closed.coversChildUses old child), listed t u child U domain⟩

/-- Request all the cuts used by the reply, with the same words,
powers, ordinary names and controls. -/
def matchingClosure (C : PacketCore Tag F n b) (listed : ListsChildDomains C) : DemandClosure C where
  next := closeChildren C
  Closed := ClosedItems C
  next_pays R := ⟨refines_iff.mpr ⟨⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl,
    subset_rfl, subset_rfl⟩, demands_closeChildren C R⟩, fun _ h => h, le_rfl, le_rfl⟩
  next_transitions _ := rfl
  next_normalizations _ := rfl
  next_ordinary _ := rfl
  next_joins _ := rfl
  next_ceilings _ := rfl
  next_keeps _ := ⟨subset_rfl, le_rfl, le_rfl⟩
  next_words h := h
  next_items h := ⟨h.labels, h.retainedJoins, by simp only [closeChildren, h.domainUses, h.transitions],
    h.transitions, h.normalizations, h.ordinary, h.ordinaryDomainRequirements⟩
  next_listItems h := ⟨h.labels, h.retainedJoins, by simp only [closeChildren, h.domainUses, h.transitions],
    h.transitions, h.normalizations, h.ordinaryDomainRequirements⟩
  next_before h := ⟨h.labels, h.retainedJoins, by simp only [closeChildren, h.domainUses, h.transitions],
    h.derivatives, h.transitions, h.normalizations, h.jetOrder, h.taylorOrder, h.angularBufferPowers,
    h.safeIntervalLength, h.collarWindowConstant, h.ordinary, h.ordinaryDomainRequirements⟩
  next_closed R _ := ⟨(closeChildren_closed C R).main, (closeChildren_closed C R).background⟩
  children closed := ⟨closed.main, closed.background⟩
  next_fits closed fit := ordinaryRoomFits_closeChildren listed closed fit

theorem derivativeListsChildDomains {S : OwningDerivativeSymbols C} {slot : ComplexDerivativeSlot (n + k)}
    (K : DerivativeConstruction C S slot) : ListsChildDomains K.core := by
  obtain ⟨X, transitions, _, uses⟩ := K.itemLists
  intro t w child U domain
  rw [transitions]
  rw [uses] at domain
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨w, ?_, domain⟩
  simp only [derivSourceUses, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, Finset.mem_toList]
  rcases childUses_cases child with ⟨a, ha, lt, rfl⟩ | ⟨l, s, j, a, _, ha, lt, rfl⟩
  · exact Or.inl (Or.inr ⟨a, mem_sourcePrefixTruncation.mpr ⟨ha, lt⟩, rfl⟩)
  · rw [K.restriction.backgroundAtlas] at ha
    exact Or.inr ⟨l, by simp, s, by cases s <;> simp, j, by simp, a, mem_sourcePrefixTruncation.mpr ⟨ha, lt⟩, rfl⟩

#print axioms ordinaryRoomFits_closeChildren
#print axioms matchingClosure
#print axioms derivativeListsChildDomains

end Hilbert16.CleanRoom.JointGrowth

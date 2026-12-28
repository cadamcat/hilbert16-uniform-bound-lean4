import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedEarlierReservations
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Origins of earlier reads of a displayed subtree

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,315–354.
-/

set_option autoImplicit false

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (γ : Space m) {p : Fin m} {π : Space p.val}
  (scale : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  {R : PacketRequest m n k b}

theorem displayedSourceLabels_earlierReserved (hR : PrefixTailRequest p π R)
    (zero : ∀ j : Fin m, j.val < p.val → γ j = 0)
    {x : Bool × PacketLabel m} (asked : x ∈ displayedSourceLabels F C γ scale R)
    (early : x.2.1.val < p.val) : x ∈ fixedZeroLabels m := by
  classical
  obtain ⟨v, fixed, rfl⟩ := displayedSourceLabels_earlierFixed C γ p scale hR zero asked early
  exact List.mem_toFinset.mpr (List.mem_map_of_mem fixed)

/-- At an earlier owner the displayed source has an input at that actual
region or uses one of the core's fixed zero items. -/
theorem displayedSourceUses_earlierOrigin (hR : PrefixTailRequest p π R)
    (zero : ∀ j : Fin m, j.val < p.val → γ j = 0)
    {u : PacketDomainUse m} (asked : u ∈ displayedSourceUses F C γ scale R)
    (early : u.owner < p) :
    u ∈ fixedZeroUses C ∨ ∃ v ∈ R.domainUses, v.owner = u.owner ∧ v.region = u.region := by
  classical
  by_cases origin : ∃ v ∈ R.domainUses, v.owner = u.owner ∧ v.region = u.region
  · exact Or.inr origin
  · apply Or.inl
    have absent (v : PacketDomainUse m) (used : v ∈ R.domainUses)
        (owner : v.owner = u.owner) : v.region ≠ u.region :=
      fun region => origin ⟨v, used, owner, region⟩
    rcases displayedSourceUses_earlierFixed C γ p scale hR zero asked early absent with main | band | leaf
    · exact (mem_fixedZeroUses C u).mpr (Or.inl main)
    · exact (mem_fixedZeroUses C u).mpr (Or.inr (Or.inl band))
    · obtain ⟨l, _, signed⟩ := List.mem_flatMap.mp leaf
      obtain ⟨sign, _, rfl⟩ := List.mem_map.mp signed
      exact (mem_fixedZeroUses C _).mpr (Or.inr (Or.inr ⟨l, sign, rfl⟩))

/-- The native factors listed by a displayed preparation have nonterminal
depth. Every listed terminal source label is an original input label. -/
theorem displayedSourceLabels_terminalOrigin {x : Bool × PacketLabel m}
    (asked : x ∈ displayedSourceLabels F C γ scale R) (terminal : x.2.1.val = m) : x ∈ R.labels := by
  classical
  rcases Finset.mem_union.mp asked with output | factor
  · rcases Finset.mem_union.mp output with input | parent
    · rcases Finset.mem_union.mp input with given | fixed
      · exact given
      · obtain ⟨u, member, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp fixed)
        obtain ⟨sign, _, item⟩ := List.mem_flatMap.mp member
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp item
        exact (j.isLt.ne terminal).elim
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp parent)
      exact (t.band.isLt.ne terminal).elim
  · obtain ⟨y, _, member⟩ := Finset.mem_biUnion.mp factor
    have equal := (displayedNativeFactorLabels_sameBand C γ member).2
    have sourceTerminal : y.2.1.val = m := (congrArg Fin.val equal).symm.trans terminal
    unfold displayedNativeFactorLabels at member
    rw [dite_eq_right (not_lt_of_ge sourceTerminal.ge)] at member
    exact (Finset.notMem_empty _ member).elim

#print axioms displayedSourceLabels_earlierReserved
#print axioms displayedSourceUses_earlierOrigin
#print axioms displayedSourceLabels_terminalOrigin

end Hilbert16.ExponentialMonomial

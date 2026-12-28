import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # The items of the initial source plan, one generating item at a time

The selected plan adds the zero-prefix and parent labels, their band uses
and the finite transition fringes. The original items and controls are kept.
Source: 03-separation.tex:62–76,91–112; 04-calculus.tex:46–77,101–158. -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The own-band use of a use whose label lies below the last band: the same sign, label and
background node, owned by the band of its label, in the band region. -/
def sourceOwnBandUse (u : PacketDomainUse m) (h : u.label.1.val < m) : PacketDomainUse m :=
  { u with owner := ⟨u.label.1.val, h⟩, region := .band }

/-- A list of uses followed by the own-band use of each of its uses below the last band. -/
def sourceCompleteUses (uses : List (PacketDomainUse m)) : List (PacketDomainUse m) :=
  uses ++ uses.flatMap fun u => if h : u.label.1.val < m then [sourceOwnBandUse u h] else []

/-- The zero-prefix uses of every band and sign. -/
def sourceZeroUses (m : ℕ) : List (PacketDomainUse m) :=
  [true, false].flatMap fun sign => (List.finRange m).map fun j =>
    { sign := sign, label := ⟨j.castSucc, 0⟩, backgroundNode := none,
      owner := j, region := .band }

/-- The parent use and the child uses below the budget of one transition, on the tree of `C`. -/
def sourceMainUses (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    List (PacketDomainUse m) :=
  { sign := t.sign, label := ⟨t.band.castSucc, t.prefixValues⟩,
      backgroundNode := none, owner := t.band, region := .band } ::
    ((sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms.toList).map fun a =>
      { sign := t.sign, label := PacketLabel.child t.band t.prefixValues a,
        backgroundNode := none, owner := t.band, region := .fringe }

/-- The background child uses below the budget of one transition, on the background trees of
`C`. -/
def sourceBackgroundUses (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    List (PacketDomainUse m) :=
  (List.finRange m).flatMap fun l => [true, false].flatMap fun sign =>
    (List.finRange m).flatMap fun j =>
      sourceMatchingBackgroundUsesAt C t l sign j

open private mem_sourcePlanLabels
  from Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans

open Classical in
/-- The selected source list appends generated uses not already requested. -/
theorem buildInitialSourcePlan_domainUses (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    (buildInitialSourcePlan C R).working.domainUses =
      R.domainUses ++ (((fixedZeroUses C ++ R.transitions.flatMap (sourceMainUses C)) ++
        (List.finRange m).flatMap (fun l => [true, false].flatMap fun sign =>
          (List.finRange m).flatMap fun j => R.transitions.flatMap fun t =>
            sourceMatchingBackgroundUsesAt C t l sign j)) ++ R.mainBandUses).filter
              (fun u => decide (u ∉ R.domainUses)) := rfl

/-- Each label stands in the original request or is a zero prefix or
transition parent. -/
theorem mem_buildInitialSourcePlan_labels (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (x : Bool × PacketLabel m) :
    x ∈ (buildInitialSourcePlan C R).working.labels ↔
      (x ∈ R.labels ∨ ∃ u ∈ sourceZeroUses m, (u.sign, u.label) = x) ∨
      ∃ t ∈ R.transitions, (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) = x :=
  mem_sourcePlanLabels

/-- The global terminal labels are exactly the ones listed by the request. -/
theorem buildInitialSourcePlan_terminalLabel_iff (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    {x : Bool × PacketLabel m} (last : x.2.1 = Fin.last m) :
    x ∈ (buildInitialSourcePlan C R).working.labels ↔ x ∈ R.labels := by
  rw [mem_buildInitialSourcePlan_labels]
  constructor
  · rintro ((listed | ⟨u, zero, rfl⟩) | ⟨t, _, rfl⟩)
    · exact listed
    · simp only [sourceZeroUses, List.mem_flatMap, List.mem_map] at zero
      obtain ⟨_, _, j, _, rfl⟩ := zero
      exact ((Fin.castSucc_lt_last j).ne last).elim
    · exact ((Fin.castSucc_lt_last t.band).ne last).elim
  · exact fun h => Or.inl (Or.inl h)

/-- The source plan keeps the transitions of the request. -/
theorem buildInitialSourcePlan_transitions (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    (buildInitialSourcePlan C R).working.transitions = R.transitions := rfl

/-- The source plan keeps the ordinary domain requirements of the request. -/
theorem buildInitialSourcePlan_requirements (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    (buildInitialSourcePlan C R).working.ordinaryDomainRequirements =
      R.ordinaryDomainRequirements := rfl

end Hilbert16.OrdinaryPacketPackages

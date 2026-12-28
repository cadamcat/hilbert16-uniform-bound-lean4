import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Held demands of a selected child request

Source: 03-separation.tex:132–147 and 04-calculus.tex:280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private transInChild from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {m n k : ℕ} {b : Space n}

theorem childReq_onlyMainUses (i : Fin m) (π : Space i.val) (a : ℝ)
    (R : PacketRequest m n k b) :
    ∀ u ∈ (childReq i π a R).domainUses, u.backgroundNode = none := by
  classical
  intro u asked
  exact ((of_decide_eq_true (List.mem_filter.mp asked).2) :
    u.backgroundNode = none ∧ InChild i π a u.label).1

/-- Child selection retains the held item coverage of the original request.
The parent of a selected transition is inside the same child. -/
theorem childReq_heldDemandsKept (i : Fin m) (π : Space i.val) (a : ℝ)
    {L R : PacketRequest m n k b} (kept : WordsItemsKept L R) :
    WordsItemsKept (childReq i π a L) (childReq i π a R) := by
  classical
  refine ⟨kept.1, ?_, ?_, kept.2.normalizations, ?_, ?_⟩
  · intro j join l asked depth
    obtain ⟨selected, inside⟩ := Finset.mem_filter.mp asked
    exact Finset.mem_filter.mpr ⟨kept.2.labels j join l selected depth, inside⟩
  · intro j join u asked touches
    obtain ⟨selected, inside⟩ := List.mem_filter.mp asked
    exact List.mem_filter.mpr ⟨kept.2.uses j join u selected touches, inside⟩
  · intro j join t asked before fresh
    obtain ⟨selected, inside⟩ := List.mem_filter.mp asked
    have old := kept.2.transitions j join t selected before
      (fun mem => fresh (List.mem_filter.mpr ⟨mem, inside⟩))
    exact Finset.mem_filter.mpr ⟨old, show transInChild i π a t from of_decide_eq_true inside⟩
  · intro j join t asked before
    obtain ⟨selected, inside⟩ := List.mem_filter.mp asked
    exact List.mem_filter.mpr ⟨kept.2.earlierTransitions j join t selected before, inside⟩

theorem childReq_keepsMainEntryPrefixesAt {L R : PacketRequest m n k b}
    (i j : Fin m) (π : Space i.val) (a : ℝ) (before : i ≤ j)
    (paid : HeldMainEntryPrefixesAt j L R) :
    HeldMainEntryPrefixesAt j (childReq i π a L) (childReq i π a R) := by
  intro k join
  have eq : k = j := Finset.mem_singleton.mp join
  subst k
  exact childReq_keepsHeldEntryPrefixesAt (L := { L with retainedJoins := {j} })
    (R := R) paid i π a (Finset.mem_singleton_self j) before

#print axioms childReq_heldDemandsKept
#print axioms childReq_keepsMainEntryPrefixesAt

end Hilbert16.OwningSymbols

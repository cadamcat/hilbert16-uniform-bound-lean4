import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledCloseChildren
import Hilbert16.CleanRoom.Calculus.ScheduledGuardTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledListReservations
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.PacketCalculus.ArithmeticCore
/-! # The later request of a solved list preserves the held conditions

The new uses of a truncation lie on the fringe of its own band.
For a main child the entry comes from the signed parent of the
transition. A matching background child has zero prefix at entry.
The union with the old request and the finite estimate demands
retains these conditions.
Source: `03-separation.tex:132–147,191–205,1207–1255`,
`04-calculus.tex:95–109,141–158,280–304,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b}

variable {O : ListRequest m (n + q) k v (Fin.append b u)} {W : ListRequest m n k v b}
  {items : Fin v → PacketRequest m n k b} {part : Set (Fin v)}
  {kept : KeptItems m v} {need : Fin v → PacketRequest m (n + q) k (Fin.append b u)}

local notation "OldRequest" => PacketRequest m (n + q) k (Fin.append b u)

def KeptItems.laterItems (kept : KeptItems m v) (O : ListRequest m (n + q) k v (Fin.append b u))
    (items : Fin v → PacketRequest m n k b) (part : Set (Fin v)) (need : Fin v → OldRequest)
    (x : Fin v) : OldRequest :=
  joinDemands (need x) (joinDemands
    { PacketRequest.empty O.controls.ordinary with
      labels := kept.askedLabels items part x
      domainUses := kept.askedUses items part x
      transitions := kept.askedTransitions items part x
      ordinaryDomainRequirements := (kept.askedRadii items part x).map (Metric.ball (germPoint b u)) }
    (O.items x))

theorem KeptItems.PreservesEntry.oldDemand (preserve : kept.PreservesEntry k b)
    (joins : O.controls.retainedJoins = W.controls.retainedJoins)
    (before : ∀ x I, kept.Asked W.items part x I → I.In (O.items x))
    (held : ∀ e ∈ part, HeldItemsCovered (W.member e) (items e))
    (prefixes : ∀ e ∈ part, HeldEntryPrefixes (W.member e) (items e))
    (holds : ∀ x, kept.Holds items part x (need x)) (x : Fin v) :
    HeldItemsCovered (O.member x) (kept.laterItems O items part need x) ∧
      HeldEntryPrefixes (O.member x) (kept.laterItems O items part need x) := by
  have paid (I : ItemSet m) (used : kept.Asked W.member part x I) : I.In (O.member x) := by
    have old : kept.Asked W.items part x I := by
      cases used with
      | base => exact .base
      | transition he ht => exact .transition he ht
      | label he hl => exact .label he hl
      | use he hu => exact .use he hu
    have h := before x I old
    exact ⟨h.labels, h.uses, h.transitions, h.radii⟩
  refine preserve.transfer paid (fun _ _ => joins.subset) held prefixes ?_ ?_ ?_ ?_
  · intro y mem fresh
    rcases Finset.mem_union.mp mem with old | new
    · rcases Finset.mem_union.mp old with old | active
      · exact (fresh old).elim
      · exact KeptItems.mem_askedLabels active
    · exact (holds x).labels _ new
  · intro w mem fresh
    rcases List.mem_append.mp mem with old | new
    · rcases List.mem_append.mp old with old | active
      · exact (fresh old).elim
      · exact KeptItems.mem_askedUses active
    · exact (holds x).uses _ new
  · intro t mem fresh
    rcases List.mem_append.mp mem with old | new
    · rcases List.mem_append.mp old with old | active
      · exact (fresh old).elim
      · exact KeptItems.mem_askedTransitions active
    · exact (holds x).transitions _ new
  · intro j hj z mem
    rcases Finset.mem_union.mp mem with old | new
    · rcases Finset.mem_union.mp old with old | empty
      · exact Or.inl old
      · exact (Finset.notMem_empty _ empty).elim
    · rw [(holds x).normalizations] at new
      exact (Finset.notMem_empty _ new).elim

#print axioms entry_closeChildren
#print axioms KeptItems.PreservesEntry.oldDemand

end Hilbert16.CleanRoom.Series

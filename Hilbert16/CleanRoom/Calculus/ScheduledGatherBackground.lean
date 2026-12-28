import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.Retest.FormalArray
/-! # The common ordinary room of the background demands

A member can serve several occurrences in the same expression. A
new transition comes with one of those requests. A transition that
acquires another background use may already belong to the old list,
in which case its own prefix is covered on the previous room.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,141–158,223–241,291–313`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q W : PacketRequest m n k b}

theorem BackgroundRoomFits.over (fit : BackgroundRoomFits C R Q)
    (old : DemandsIn R W) (room : W.ordinary.larger ⊆ R.ordinary.larger) :
    BackgroundRoomFits C W Q := by
  intro l sign α h new
  refine (closure_mono room).trans (fit l sign α h ?_)
  rcases new with ⟨t, ht, fresh, rest⟩ | ⟨u, hu, fresh, rest⟩ | ⟨t, ht, fresh, rest⟩ |
    ⟨t, ht, ⟨side, u, hu, fresh, act⟩, rest⟩
  · exact Or.inl ⟨t, ht, fun held => fresh (old.transitions t held), rest⟩
  · exact Or.inr (Or.inl ⟨u, hu, fun held => fresh (old.uses u held), rest⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, fun held => fresh (old.transitions t held), rest⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨t, ht, ⟨side, u, hu, fun held => fresh (old.uses u held), act⟩, rest⟩))

theorem BackgroundRoomFits.join (left : BackgroundRoomFits C R Q) (right : BackgroundRoomFits C R W)
    (earlier : BackgroundRoomFits C (PacketRequest.empty R.ordinary) R) :
    BackgroundRoomFits C R (joinDemands Q W) := by
  intro l sign α h new
  rcases new with ⟨t, ht, rest⟩ | ⟨u, hu, rest⟩ | ⟨t, ht, rest⟩ | ⟨t, ht, ⟨side, _⟩, rest⟩
  · exact (List.mem_append.mp ht).elim (fun old => right l sign α h (Or.inl ⟨t, old, rest⟩))
      fun added => left l sign α h (Or.inl ⟨t, added, rest⟩)
  · exact (List.mem_append.mp hu).elim (fun old => right l sign α h (Or.inr (Or.inl ⟨u, old, rest⟩)))
      fun added => left l sign α h (Or.inr (Or.inl ⟨u, added, rest⟩))
  · exact (List.mem_append.mp ht).elim (fun old => right l sign α h (Or.inr (Or.inr (Or.inl ⟨t, old, rest⟩))))
      fun added => left l sign α h (Or.inr (Or.inr (Or.inl ⟨t, added, rest⟩)))
  · by_cases present : t ∈ R.transitions
    · exact earlier l sign α h (Or.inr (Or.inr (Or.inl ⟨t, present, List.not_mem_nil, side, rest⟩)))
    exact (List.mem_append.mp ht).elim
      (fun hw => right l sign α h (Or.inr (Or.inr (Or.inl ⟨t, hw, present, side, rest⟩))))
      fun hq => left l sign α h (Or.inr (Or.inr (Or.inl ⟨t, hq, present, side, rest⟩)))

theorem BackgroundRoomFits.gather {α : Type} (base : PacketRequest m n k b)
    (need : α → PacketRequest m n k b) (readers : List α) (old : DemandsIn base R)
    (earlier : BackgroundRoomFits C (PacketRequest.empty R.ordinary) R)
    (fits : ∀ i ∈ readers, BackgroundRoomFits C R (need i)) :
    BackgroundRoomFits C R (gatherDemands base need readers) := by
  induction readers with
  | nil =>
    intro l sign α h new
    rcases new with ⟨t, ht, fresh, _⟩ | ⟨u, hu, fresh, _⟩ | ⟨t, ht, fresh, _⟩ |
      ⟨_, _, ⟨_, u, hu, fresh, _⟩, _⟩
    · exact (fresh (old.transitions t ht)).elim
    · exact (fresh (old.uses u hu)).elim
    · exact (fresh (old.transitions t ht)).elim
    · exact (fresh (old.uses u hu)).elim
  | cons i rest ih =>
    exact BackgroundRoomFits.join (fits i List.mem_cons_self) (ih fun j hj => fits j (List.mem_cons_of_mem _ hj)) earlier

/-- The extra background uses of the actual operand closure must
fit in the selected room whenever the scalar and background demands
of the new occurrence fit there. -/
def ListRule.KeepsBackground {V : ServedChart C} {Y : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}
    (rule : ListRule V Y G Z g) : Prop :=
  ∀ (o : rule.Slot) {R Q : PacketRequest m n k b} {room : OrdinaryRoom n b},
    rule.Closed R → R.Refines (rule.next Q) →
    OrdinaryRoomFits Z.core (R.withRoom room) Q → BackgroundRoomFits Z.core (R.withRoom room) Q →
    BackgroundRoomFits (Y (rule.operand o)).core ((rule.need (rule.operand o) R).withRoom room)
      (rule.need (rule.operand o) (rule.next Q))

#print axioms BackgroundRoomFits.over
#print axioms BackgroundRoomFits.gather

end Hilbert16.CleanRoom.JointGrowth

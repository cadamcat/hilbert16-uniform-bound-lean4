import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # Background fits of prepared later requests

A transported family reads its certified source family on the prepared requests.
The background fit of a later output request follows from that of the prepared
one: an item which the source state already had is paid by the certificate of
the source room, and every other item is new for the prepared request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158,280–304.
-/

set_option autoImplicit false

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The background fit of a prepared request pays that of the output request on
the state's room. `R` is the output state's request, `Y` the source state's
request, `Q` the later output request and `B` its prepared request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158,280–304. -/
theorem backgroundRoomFits_of_prepared {P : PacketCore Tag F n b}
    (atlas : P.backgroundAtlas = C.backgroundAtlas) {R Y Q B : PacketRequest m n k b}
    (room : closure R.ordinary.larger ⊆ closure Y.ordinary.larger)
    (certified : BackgroundRoomFits C (PacketRequest.empty Y.ordinary) Y)
    (prepared : BackgroundRoomFits C (Y.withRoom R.ordinary) B)
    (transitionsKept : ∀ t ∈ Q.transitions, t ∈ B.transitions)
    (usesKept : ∀ u ∈ Q.domainUses, u ∈ B.domainUses) :
    BackgroundRoomFits P R Q := by
  intro l sign α last added
  rw [atlas]
  have old (demand : NewBackgroundLabel C (PacketRequest.empty Y.ordinary) Y l sign α) :
      closure R.ordinary.larger ⊆ ((C.backgroundAtlas l).coefficient sign (α.terminalExponent last)).domain :=
    room.trans (certified l sign α last demand)
  have new (demand : NewBackgroundLabel C (Y.withRoom R.ordinary) B l sign α) :
      closure R.ordinary.larger ⊆ ((C.backgroundAtlas l).coefficient sign (α.terminalExponent last)).domain :=
    prepared l sign α last demand
  unfold NewBackgroundLabel at added
  rw [atlas] at added
  rcases added with ⟨t, ht, _, terms⟩ | ⟨u, hu, _, demand⟩ | ⟨t, ht, _, terms⟩ |
      ⟨t, ht, active, terms⟩
  · by_cases listed : t ∈ Y.transitions
    · exact old (Or.inl ⟨t, listed, List.not_mem_nil, terms⟩)
    · exact new (Or.inl ⟨t, transitionsKept t ht, listed, terms⟩)
  · by_cases listed : u ∈ Y.domainUses
    · exact old (Or.inr (Or.inl ⟨u, listed, List.not_mem_nil, demand⟩))
    · exact new (Or.inr (Or.inl ⟨u, usesKept u hu, listed, demand⟩))
  · by_cases listed : t ∈ Y.transitions
    · exact old (Or.inr (Or.inr (Or.inl ⟨t, listed, List.not_mem_nil, terms⟩)))
    · exact new (Or.inr (Or.inr (Or.inl ⟨t, transitionsKept t ht, listed, terms⟩)))
  · by_cases listed : t ∈ Y.transitions
    · exact old (Or.inr (Or.inr (Or.inl ⟨t, listed, List.not_mem_nil, active.1, terms⟩)))
    · exact new (Or.inr (Or.inr (Or.inl ⟨t, transitionsKept t ht, listed, active.1, terms⟩)))

/-- The background certificate of a source state passes to an output state on
its room whose transitions and uses the source state lists.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158. -/
theorem backgroundRoomFits_of_source {P : PacketCore Tag F n b}
    (atlas : P.backgroundAtlas = C.backgroundAtlas) {R Y : PacketRequest m n k b}
    (room : closure R.ordinary.larger ⊆ closure Y.ordinary.larger)
    (certified : BackgroundRoomFits C (PacketRequest.empty Y.ordinary) Y)
    (transitions : ∀ t ∈ R.transitions, t ∈ Y.transitions)
    (uses : ∀ u ∈ R.domainUses, u ∈ Y.domainUses) :
    BackgroundRoomFits P (PacketRequest.empty R.ordinary) R := by
  intro l sign α last added
  rw [atlas]
  refine room.trans (certified l sign α last ?_)
  unfold NewBackgroundLabel at added ⊢
  rw [atlas] at added
  rcases added with ⟨t, ht, _, terms⟩ | ⟨u, hu, _, demand⟩ | ⟨t, ht, _, terms⟩ |
      ⟨t, ht, active, terms⟩
  · exact Or.inl ⟨t, transitions t ht, List.not_mem_nil, terms⟩
  · exact Or.inr (Or.inl ⟨u, uses u hu, List.not_mem_nil, demand⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, transitions t ht, List.not_mem_nil, terms⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t, transitions t ht, List.not_mem_nil, active.1, terms⟩))

#print axioms backgroundRoomFits_of_prepared
#print axioms backgroundRoomFits_of_source

end Hilbert16.Blueprint

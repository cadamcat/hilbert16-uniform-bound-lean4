import Hilbert16.CleanRoom.Calculus.SolvedBackgroundDomains
/-! # Background room law of certified families

Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158.
-/

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A full background room fit restricts to a smaller room with fewer transition and use items. -/
theorem backgroundRoomFits_empty_of_reads {R Q : PacketRequest m n k b}
    (fit : BackgroundRoomFits C (PacketRequest.empty Q.ordinary) Q)
    (inside : R.ordinary.larger ⊆ Q.ordinary.larger)
    (transitions : ∀ t ∈ R.transitions, t ∈ Q.transitions)
    (uses : ∀ u ∈ R.domainUses, u ∈ Q.domainUses) :
    BackgroundRoomFits C (PacketRequest.empty R.ordinary) R := by
  intro l sign α last added
  apply (closure_mono inside).trans
  apply fit l sign α last
  rcases added with ⟨t, ht, _, terms⟩ | ⟨u, hu, _, demand⟩ |
      ⟨t, ht, _, terms⟩ | ⟨t, ht, active, terms⟩
  · exact Or.inl ⟨t, transitions t ht, List.not_mem_nil, terms⟩
  · exact Or.inr (Or.inl ⟨u, uses u hu, List.not_mem_nil, demand⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, transitions t ht, List.not_mem_nil, terms⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t, transitions t ht, List.not_mem_nil, active.1, terms⟩))

/-- The background room fit reads the background atlas. -/
theorem backgroundRoomFits_of_atlas {D : PacketCore Tag F n b} {R Q : PacketRequest m n k b}
    (atlas : D.backgroundAtlas = C.backgroundAtlas) (fit : BackgroundRoomFits C R Q) :
    BackgroundRoomFits D R Q := by
  intro l sign α last added
  rw [atlas]
  apply fit l sign α last
  simpa only [NewBackgroundLabel, atlas] using added

end Hilbert16.Blueprint

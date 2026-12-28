import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SolvedBackgroundDomains
import Hilbert16.Retest.FormalArray
/-! # Background room law of certified families

Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158.
-/

set_option autoImplicit false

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

open Hilbert16.CleanRoom.Series in
/-- The selected transition windows and new terminal uses pay the new
background demands. An activation of an old transition reads its prior room fit. -/
theorem backgroundRoomFits_of_selectedDomains (O B : PacketRequest m n k b)
    (prior : BackgroundRoomFits C (PacketRequest.empty O.ordinary) O)
    (payTransition : ∀ t ∈ B.transitions, t ∉ O.transitions →
      ∀ U ∈ backgroundChildDomains C t, closure O.ordinary.larger ⊆ U)
    (payUse : ∀ u ∈ B.domainUses, u ∉ O.domainUses →
      ∀ l : Fin m, u.backgroundNode = some l → ∀ last : u.label.1 = Fin.last m,
        closure O.ordinary.larger ⊆ ((C.backgroundAtlas l).coefficient u.sign (u.label.terminalExponent last)).domain) :
    BackgroundRoomFits C O B := by
  have prefixChild (t : TransitionRequest m) (ht : t ∈ B.transitions) (fresh : t ∉ O.transitions)
      (l : Fin m) (a : ℝ) (small : a < max 0 t.budget + 1)
      (child : a ∈ (C.backgroundAtlas l).tree.children t.sign t.band t.prefixValues)
      (last : (PacketLabel.child t.band t.prefixValues a).1 = Fin.last m) :
      closure O.ordinary.larger ⊆ ((C.backgroundAtlas l).coefficient t.sign
        ((PacketLabel.child t.band t.prefixValues a).terminalExponent last)).domain := by
    apply payTransition t ht fresh
    unfold backgroundChildDomains
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩)
    have depth : t.band.val + 1 = m := congrArg Fin.val last
    rw [dite_eq_left depth]
    exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (mem_terms_iff.mpr ⟨child, small⟩), rfl⟩
  intro l sign label last added
  rcases added with ⟨t, ht, fresh, a, small, j, child, rfl⟩ | ⟨u, hu, fresh, node, side, rfl⟩ |
    ⟨t, ht, fresh, side, a, small, child, rfl⟩ | ⟨t, ht, active, a, small, child, rfl⟩
  · apply payTransition t ht fresh
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_finRange l,
      List.mem_flatMap.mpr ⟨sign, ?_, List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩⟩⟩)
    · cases sign <;> simp
    · have depth : j.val + 1 = m := congrArg Fin.val last
      rw [dite_eq_left depth]
      exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (mem_terms_iff.mpr ⟨child, small⟩), rfl⟩
  · subst sign
    exact payUse u hu fresh l node last
  · subst sign
    exact prefixChild t ht fresh l a small child last
  · by_cases old : t ∈ O.transitions
    · exact prior l sign _ last (Or.inr (Or.inr (Or.inl
        ⟨t, old, List.not_mem_nil, active.1, a, small, child, rfl⟩)))
    · have side := active.1
      subst sign
      exact prefixChild t ht old l a small child last

#print axioms backgroundRoomFits_empty_of_reads
#print axioms backgroundRoomFits_of_atlas
#print axioms backgroundRoomFits_of_selectedDomains

end Hilbert16.Blueprint

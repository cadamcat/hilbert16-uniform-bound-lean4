import Hilbert16.CleanRoom.Calculus.PreparedNegativeRate
/-! # Prepared cleanup with nonnegative raw children -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- If the original nonterminal zero prefixes have only nonnegative raw
children, one rate and one angle serve the negative-child cleanup for all
ordinary derivative requests. Source: `04-calculus.tex:494–537`. -/
theorem negativeRateBelowLastAfter_of_nonnegativeChildren
    (children : ∀ sign (j : Fin m), j.val + 1 < m → ∀ a ∈ C.tree.children sign j 0, 0 ≤ a) :
    NegativeRateBelowLastAfter D S mark := by
  intro _ _ _ _ _
  refine ⟨0, [], univ, 0, isOpen_univ, mem_univ _, le_rfl,
    fun _ _ _ _ _ => ⟨1, 1, 0, one_pos, one_pos, ?_⟩⟩
  intro c _ _ _ _ _ _ p earlier _ _ _
  refine ⟨id, strictMono_id, 1, one_pos, Eventually.of_forall fun q a ha negative => ?_⟩
  exfalso
  have child := (((D.plan c.Q).truncation (p q).t (p q).ht).exact_terms a).mp ha
  have member : a ∈ C.tree.children (p q).t.sign (p q).t.band 0 := (p q).zero ▸ child.1
  exact (not_lt_of_ge (children (p q).t.sign (p q).t.band (earlier q) a member)) negative

end Hilbert16.CleanRoom

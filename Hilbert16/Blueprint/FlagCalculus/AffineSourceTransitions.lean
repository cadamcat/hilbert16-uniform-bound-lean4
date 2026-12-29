import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
/-! # Exact original transitions for an affine source -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A child prefix is zero exactly when its original prefix and extracted
coordinate are both zero. -/
theorem PacketLabel.child_prefix_zero {m : ℕ} (j : Fin m) (α : Space j.val) (a : ℝ) :
    (PacketLabel.child j α a).2 = 0 ↔ α = 0 ∧ a = 0 := by
  change (Fin.snoc α a : Space (j.val + 1)) = 0 ↔ α = 0 ∧ a = 0
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h i.castSucc
      simpa using hi
    · have hi := congrFun h (Fin.last j.val)
      simpa using hi
  · rintro ⟨rfl, rfl⟩
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp

theorem PacketFormula.mem_atoms_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (a : PacketAtom C) (fs : List (PacketFormula C)) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ _
    simp only [List.mem_append, ih, List.mem_cons]
    aesop

theorem PacketFormula.regular_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).RegularAt v x ↔ ∀ f ∈ fs, f.RegularAt v x := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.RegularAt]
  | cons f fs ih =>
    change f.RegularAt v x ∧ (PacketFormula.sum fs).RegularAt v x ↔ _
    simp only [ih, List.mem_cons, forall_eq_or_imp]

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Unit F n b) (i₀ : Fin n)
  (coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
  (actual : ∀ sign α r x, x ∈ (C.raw sign α).domain r →
    (C.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd k i₀) else 0)

include coverage actual

end Hilbert16.Blueprint

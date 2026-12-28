import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.PacketCalculus.OutputEstimates
namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {d : ℕ}

private theorem expJetSplit_length_eq (s₀ : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) :
    (expJetSplit s₀ us).length = us.length := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [expJetSplit, ih]

private theorem expJetSplit_mem_length_eq (s₀ : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) (vs : List (List (ComplexDerivativeSlot d)))
    (hvs : vs ∈ expJetSplit s₀ us) : vs.length = us.length := by
  revert vs hvs
  induction us with
  | nil =>
    intro vs hvs
    simp [expJetSplit] at hvs
  | cons u us ih =>
    intro vs hvs
    simp only [expJetSplit, List.mem_cons, List.mem_map] at hvs
    rcases hvs with h | ⟨rest, hrest, rfl⟩
    · rw [h]
      simp
    · simp only [List.length_cons]
      simpa using ih rest hrest

private theorem expJetForm_piece_length_le (w : List (ComplexDerivativeSlot d)) :
    ∀ p ∈ expJetForm w, p.2.length ≤ w.length := by
  induction w with
  | nil =>
    intro p hp
    simp only [expJetForm, List.mem_singleton] at hp
    subst p
    simp
  | cons s₀ ss ih =>
    intro p hp
    simp only [expJetForm, List.mem_flatMap] at hp
    obtain ⟨⟨c, us⟩, hmem, hp⟩ := hp
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨vs, hvs, hpair⟩ | hpair
    · have hlen := expJetSplit_mem_length_eq s₀ us vs hvs
      subst p
      rw [hlen]
      exact le_trans (ih (c, us) hmem) (Nat.le_succ _)
    · subst p
      simp only [List.length_append, List.length_cons, List.length_nil]
      exact Nat.succ_le_succ (ih (c, us) hmem)

/-- The number of Faà terms is at most `w.length !`.
Sketch: induction on `w`. Each term `(c, us)` of `expJetForm ss` produces
`(expJetSplit s₀ us).length + 1 = us.length + 1 ≤ ss.length + 1` terms
(the length of `expJetSplit` is `us.length`, and `us.length ≤ ss.length` as in
`expJetForm_shape`); sum with `List.length_flatMap` and `Nat.factorial_succ`. -/
theorem expJetForm_length_le_factorial (w : List (ComplexDerivativeSlot d)) :
    (expJetForm w).length ≤ w.length.factorial := by
  induction w with
  | nil => simp [expJetForm]
  | cons s₀ ss ih =>
    let f : ℂ × List (List (ComplexDerivativeSlot d)) →
        List (ℂ × List (List (ComplexDerivativeSlot d))) := fun (c, us) =>
      ((expJetSplit s₀ us).map fun vs => (c, vs)) ++ [(c, us ++ [[s₀]])]
    have hblock : ∀ p ∈ expJetForm ss, (f p).length ≤ ss.length + 1 := by
      intro ⟨c, us⟩ hp
      simp only [f, List.length_append, List.length_map, List.length_singleton,
        expJetSplit_length_eq]
      exact Nat.succ_le_succ (expJetForm_piece_length_le ss (c, us) hp)
    have hflat :
        ((expJetForm ss).flatMap f).length ≤ (expJetForm ss).length * (ss.length + 1) := by
      rw [List.length_flatMap]
      calc
        ((expJetForm ss).map fun p => (f p).length).sum ≤
            ((expJetForm ss).map fun _ => ss.length + 1).sum := by
          apply List.sum_le_sum
          intro p hp
          exact hblock p hp
        _ = (expJetForm ss).length * (ss.length + 1) := by simp
    change ((expJetForm ss).flatMap f).length ≤ (ss.length + 1).factorial
    rw [Nat.factorial_succ]
    calc
      _ ≤ (expJetForm ss).length * (ss.length + 1) := hflat
      _ ≤ ss.length.factorial * (ss.length + 1) :=
        Nat.mul_le_mul_right (ss.length + 1) ih
      _ = (ss.length + 1) * ss.length.factorial := Nat.mul_comm _ _

end Hilbert16.ExponentialMonomial

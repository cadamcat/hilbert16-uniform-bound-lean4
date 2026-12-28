import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.PacketCalculus.OutputEstimates
namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {d : ℕ}

private theorem expJetSplit_length_eq (s₀ : ComplexDerivativeSlot d)
    (us : List (List (ComplexDerivativeSlot d))) :
    ∀ vs ∈ expJetSplit s₀ us, vs.length = us.length := by
  induction us with
  | nil =>
    intro vs hvs
    simp [expJetSplit] at hvs
  | cons u us ih =>
    intro vs hvs
    simp only [expJetSplit, List.mem_cons] at hvs
    rcases hvs with hvs | hvs
    · rw [hvs]
      simp
    · rcases List.mem_map.mp hvs with ⟨rest, hrest, rfl⟩
      simp only [List.length_cons, ih rest hrest]

/-- Every Faà term has coefficient one and at most as many pieces as letters.
Sketch: induction on `w` following `expJetForm`: the base term is `(1, [])`;
`expJetSplit s₀ us` keeps the number of pieces (`List.length`), and the extra
term appends one piece `[s₀]`, while `us.length ≤ ss.length` by induction. -/
theorem expJetForm_shape (w : List (ComplexDerivativeSlot d)) :
    ∀ p ∈ expJetForm w, p.1 = 1 ∧ p.2.length ≤ w.length := by
  induction w with
  | nil =>
    intro p hp
    simp only [expJetForm, List.mem_singleton] at hp
    obtain rfl := hp
    simp
  | cons s₀ ss ih =>
    intro p hp
    simp only [expJetForm] at hp
    rw [List.mem_flatMap] at hp
    obtain ⟨⟨c, us⟩, hmem, hp⟩ := hp
    simp only [List.mem_append, List.mem_map] at hp
    rcases hp with ⟨vs, hvs, rfl⟩ | hp
    · have hshape := ih (c, us) hmem
      constructor
      · exact hshape.1
      · rw [expJetSplit_length_eq s₀ us vs hvs]
        exact le_trans hshape.2 (Nat.le_succ _)
    · simp only [List.mem_singleton] at hp
      obtain rfl := hp
      have hshape := ih (c, us) hmem
      constructor
      · exact hshape.1
      · have hlen : (us ++ [[s₀]]).length = us.length + 1 := by simp
        rw [hlen]
        exact Nat.add_le_add_right hshape.2 1

end Hilbert16.ExponentialMonomial

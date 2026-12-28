import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedAffine
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.ThicknessMap
/-! # The interchange of the last two independent coordinates

The affine extension fixes the extra initial inputs. The
extension of the last interchange is therefore precisely
the last interchange in the larger space, with the two
corresponding origins exchanged.
Source: `05-elimination.tex:254–269,319–332,710–724`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n l e : ℕ}

theorem Replacement.swap_append (b : Space n) (z u : Space 1) :
    swap n (Fin.append (Fin.append b z) u : Space (n + 1 + 1)) =
      (Fin.append (Fin.append b u) z : Space (n + 1 + 1)) := by
  funext i
  rw [swap_apply]
  induction i using Fin.lastCases with
  | last =>
    rw [Equiv.swap_apply_left]
    change Fin.append (Fin.append b z) u (Fin.castAdd 1 (Fin.last n)) =
      Fin.append (Fin.append b u) z (Fin.natAdd (n + 1) (0 : Fin 1))
    rw [Fin.append_left, Fin.append_right,
      show (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) from rfl, Fin.append_right]
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Equiv.swap_apply_right]
      change Fin.append (Fin.append b z) u (Fin.natAdd (n + 1) (0 : Fin 1)) =
        Fin.append (Fin.append b u) z (Fin.castAdd 1 (Fin.last n))
      rw [Fin.append_right, Fin.append_left,
        show (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) from rfl, Fin.append_right]
    | cast i =>
      have ne₁ : i.castSucc.castSucc ≠ Fin.last (n + 1) := by
        intro h
        have eq : i.val = n + 1 := congrArg Fin.val h
        omega
      have ne₂ : i.castSucc.castSucc ≠ (Fin.last n).castSucc := by
        intro h
        have eq : i.val = n := congrArg Fin.val h
        omega
      rw [Equiv.swap_apply_of_ne_of_ne ne₁ ne₂]
      simp only [Fin.castSucc, Fin.append_left]

theorem RetainedAffine.exchange {σ : Fin (n + 1 + 1) ↪ Fin (l + 1 + 1)}
    {b : Space n} {b' : Space l} {z u : Space 1} {c : Space (l + 1 + 1)}
    {A : Space (l + 1 + 1) ≃L[ℝ] Space (l + 1 + 1)}
    (keep : ∀ i, (σ i).val = e + i.val) (size : l + 1 + 1 = n + 1 + 1 + e)
    (h : RetainedAffine σ (Fin.append (Fin.append b z) u) (Fin.append (Fin.append b u) z)
      (Replacement.swap n) (Fin.append (Fin.append b' z) u) c A) :
    c = Fin.append (Fin.append b' u) z ∧ A = Replacement.swap l := by
  have last : σ (Fin.last (n + 1)) = Fin.last (l + 1) := Fin.ext (by rw [keep]; simp; omega)
  have prev : σ (Fin.last n).castSucc = (Fin.last l).castSucc :=
    Fin.ext (by rw [keep]; simp; omega)
  have eq : A = Replacement.swap l := by
    ext x j
    rw [Replacement.swap_apply]
    by_cases inRange : j ∈ range σ
    · obtain ⟨i, rfl⟩ := inRange
      rw [h.2.1, Replacement.swap_apply, Function.comp_apply, ← last, ← prev]
      by_cases end₁ : i = Fin.last (n + 1)
      · rw [end₁, Equiv.swap_apply_left, Equiv.swap_apply_left]
      by_cases end₂ : i = (Fin.last n).castSucc
      · rw [end₂, Equiv.swap_apply_right, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne end₁ end₂,
        Equiv.swap_apply_of_ne_of_ne (σ.injective.ne end₁) (σ.injective.ne end₂)]
    · rw [(h.2.2 _ inRange).2, Equiv.swap_apply_of_ne_of_ne
        (fun hj => inRange ⟨_, last.trans hj.symm⟩)
        (fun hj => inRange ⟨_, prev.trans hj.symm⟩)]
  refine ⟨?_, eq⟩
  rw [← Replacement.swap_append b' z u, ← eq]
  funext j
  by_cases inRange : j ∈ range σ
  · obtain ⟨i, rfl⟩ := inRange
    rw [(h.1 i).2, h.2.1, show Fin.append (Fin.append b' z) u ∘ σ =
      Fin.append (Fin.append b z) u from funext fun a => (h.1 a).1, Replacement.swap_append]
  · rw [(h.2.2 _ inRange).2, (h.2.2 _ inRange).1]

#print axioms Replacement.swap_append
#print axioms RetainedAffine.exchange

end Hilbert16.CleanRoom

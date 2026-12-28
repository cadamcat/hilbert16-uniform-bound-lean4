import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
/-!
# A uniform floor over the room data of residual additive specs
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. The index type `I = Σ r : Fin (R + 1), Fin (K + 1) × (Fin r → Q) × Bool`
(`Q` coerced to a type) is a nonempty `Fintype`. Put `G ⟨r, k, pw, t⟩ = g ⟨residSlow a b hnc,
residCharges (leftSide κ b) b D, residCharges (rightSide κ b) b D, a, a, k, β⟩` with
`a j = (pw j).1.1`, `b j = (pw j).1.2`, `κ = if t then 1 else -1`, when
`hnc : ∀ j, a j ≠ 0 ∨ b j ≠ 0` holds (`dite`), and `G = 1` otherwise. Take
`c = Finset.univ.inf' _ G > 0` (`Finset.lt_inf'_iff`). For given data use the index
`⟨⟨r, _⟩, ⟨k, _⟩, fun j => ⟨(a j, b j), hQ j⟩, decide (κ = 1)⟩`; the proof argument `hnc` is
irrelevant (`Subsingleton`), and `κ = -1` when `κ ≠ 1`. -/
/-- A positive function of room data has a positive floor over the room data
of all residual additive specs with bounded profile count and ordinary
dimension, profile powers in a finite set, a sign `±1`, a fixed charge unit
and a fixed bound ratio. -/
theorem residual_room_floor (g : AdditiveBRoomData → ℝ) (hg : ∀ D, 0 < g D) (R K D : ℕ)
    (Q : Finset (ℚ × ℚ)) (β : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r k : ℕ), r ≤ R → k ≤ K → ∀ (a b : Fin r → ℚ)
      (hnc : ∀ j, a j ≠ 0 ∨ b j ≠ 0), (∀ j, (a j, b j) ∈ Q) → ∀ κ : ℝ, κ = 1 ∨ κ = -1 →
      c ≤ g ⟨residSlow a b hnc, residCharges (leftSide κ b) b D,
        residCharges (rightSide κ b) b D, a, a, k, β⟩ := by
  classical
  let I : Type := Σ r : Fin (R + 1), Fin (K + 1) × ((Fin r → Q) × Bool)
  let G : I → ℝ := fun i =>
    if hnc : ∀ j, (i.2.2.1 j).1.1 ≠ 0 ∨ (i.2.2.1 j).1.2 ≠ 0 then
      g ⟨residSlow (fun j => (i.2.2.1 j).1.1) (fun j => (i.2.2.1 j).1.2) hnc,
        residCharges (leftSide (if i.2.2.2 then 1 else -1)
          (fun j => (i.2.2.1 j).1.2)) (fun j => (i.2.2.1 j).1.2) D,
        residCharges (rightSide (if i.2.2.2 then 1 else -1)
          (fun j => (i.2.2.1 j).1.2)) (fun j => (i.2.2.1 j).1.2) D,
        (fun j => (i.2.2.1 j).1.1), (fun j => (i.2.2.1 j).1.1), i.2.1, β⟩
    else 1
  letI : Fintype I := inferInstance
  letI : Nonempty I := ⟨⟨⟨0, by omega⟩,
    ⟨⟨0, by omega⟩, ⟨fun j => j.elim0, false⟩⟩⟩⟩
  have hG : ∀ i, 0 < G i := by
    intro i
    dsimp [G]
    by_cases hnc : ∀ j, (i.2.2.1 j).1.1 ≠ 0 ∨ (i.2.2.1 j).1.2 ≠ 0
    · simp only [dif_pos hnc]
      exact hg _
    · simp only [dif_neg hnc]
      norm_num
  have hfloor : 0 < (Finset.univ : Finset I).inf' Finset.univ_nonempty G := by
    rw [Finset.lt_inf'_iff]
    exact fun i _ => hG i
  refine ⟨(Finset.univ : Finset I).inf' Finset.univ_nonempty G, hfloor, ?_⟩
  intro r k hr hk a b hnc hQ κ hκ
  let pw : Fin r → Q := fun j => ⟨(a j, b j), hQ j⟩
  let i : I := ⟨⟨r, by omega⟩, ⟨⟨k, by omega⟩, ⟨pw, decide (κ = 1)⟩⟩⟩
  have hi : i ∈ (Finset.univ : Finset I) := Finset.mem_univ _
  have hle : (Finset.univ : Finset I).inf' Finset.univ_nonempty G ≤ G i :=
    Finset.inf'_le G hi
  have hGeq : G i = g ⟨residSlow a b hnc, residCharges (leftSide κ b) b D,
      residCharges (rightSide κ b) b D, a, a, k, β⟩ := by
    rcases hκ with hκ | hκ
    · subst κ
      simp [G, i, pw, hnc]
    · subst κ
      have hdec : decide ((-1 : ℝ) = 1) = false := by norm_num
      simp [G, i, pw, hnc, hdec]
  calc
    (Finset.univ : Finset I).inf' Finset.univ_nonempty G ≤ G i := hle
    _ = g ⟨residSlow a b hnc, residCharges (leftSide κ b) b D,
        residCharges (rightSide κ b) b D, a, a, k, β⟩ := hGeq

end Hilbert16.PowerAnnuli

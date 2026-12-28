import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Literal Taylor occurrences below a common cutoff -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial.TaylorSeries

variable {m d : ℕ}

/-- Every individual exponent and term pair below the cutoff occurs on both
sides. No coefficients are evaluated or collected. -/
def MembersEqBelow (N : ℝ) (X Y : TaylorSeries m d) : Prop :=
  ∀ p, p.1 < N → (p ∈ X ↔ p ∈ Y)

theorem mem_coeffAt_iff (X : TaylorSeries m d) (a : ℝ) (τ : TaylorTerm m d) :
    τ ∈ coeffAt a X ↔ (a, τ) ∈ X := by
  constructor
  · intro h
    obtain ⟨⟨e, σ⟩, hq, rfl⟩ := List.mem_map.mp h
    have he : e = a := of_decide_eq_true (List.mem_filter.mp hq).2
    subst e
    exact (List.mem_filter.mp hq).1
  · intro h
    exact List.mem_map.mpr ⟨(a, τ), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

theorem membersEqBelow_of_coeffAt_eq {N : ℝ} {X Y : TaylorSeries m d}
    (h : ∀ a < N, coeffAt a X = coeffAt a Y) : MembersEqBelow N X Y := by
  rintro ⟨a, τ⟩ ha
  rw [← mem_coeffAt_iff, ← mem_coeffAt_iff, h a ha]

namespace MembersEqBelow

theorem refl (N : ℝ) (X : TaylorSeries m d) : MembersEqBelow N X X :=
  fun _ _ => Iff.rfl

theorem symm {N : ℝ} {X Y : TaylorSeries m d} (h : MembersEqBelow N X Y) :
    MembersEqBelow N Y X := fun p hp => (h p hp).symm

theorem mono {N M : ℝ} {X Y : TaylorSeries m d} (h : MembersEqBelow M X Y)
    (hNM : N ≤ M) : MembersEqBelow N X Y :=
  fun p hp => h p (lt_of_lt_of_le hp hNM)

theorem append {N : ℝ} {X X' Y Y' : TaylorSeries m d}
    (hX : MembersEqBelow N X X') (hY : MembersEqBelow N Y Y') :
    MembersEqBelow N (X ++ Y) (X' ++ Y') := by
  intro p hp
  simp only [List.mem_append, hX p hp, hY p hp]

theorem flatMap {α : Type*} {N : ℝ} (xs : List α)
    (f g : α → TaylorSeries m d) (h : ∀ a ∈ xs, MembersEqBelow N (f a) (g a)) :
    MembersEqBelow N (xs.flatMap f) (xs.flatMap g) := by
  intro p hp
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hpa⟩
    exact ⟨a, ha, (h a ha p hp).mp hpa⟩
  · rintro ⟨a, ha, hpa⟩
    exact ⟨a, ha, (h a ha p hp).mpr hpa⟩

theorem smul {N : ℝ} {X Y : TaylorSeries m d} (h : MembersEqBelow N X Y) (c : ℂ) :
    MembersEqBelow N (TaylorSeries.smul c X) (TaylorSeries.smul c Y) := by
  intro p hp
  constructor
  · intro hmem
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
    exact List.mem_map.mpr ⟨q, (h q hp).mp hq, rfl⟩
  · intro hmem
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
    exact List.mem_map.mpr ⟨q, (h q hp).mpr hq, rfl⟩

theorem truncate {N M1 M2 : ℝ} {X Y : TaylorSeries m d}
    (h : MembersEqBelow N X Y) (h1 : N ≤ M1) (h2 : N ≤ M2) :
    MembersEqBelow N (TaylorSeries.truncate M1 X) (TaylorSeries.truncate M2 Y) := by
  intro p hp
  simp only [TaylorSeries.truncate, List.mem_filter, decide_eq_true_eq,
    lt_of_lt_of_le hp h1, lt_of_lt_of_le hp h2, and_true]
  exact h p hp

private theorem mul_forward {N : ℝ} {X X' Y Y' : TaylorSeries m d}
    (hX : MembersEqBelow N X X') (hY : MembersEqBelow N Y Y')
    (hLX : LowerBound 0 X) (hLY : LowerBound 0 Y)
    (p : ℝ × TaylorTerm m d) (hp : p.1 < N) (hmem : p ∈ TaylorSeries.mul X Y) :
    p ∈ TaylorSeries.mul X' Y' := by
  obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hmem
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmem
  have haN : a.1 < N := by have := hLY b hb; dsimp at hp; linarith
  have hbN : b.1 < N := by have := hLX a ha; dsimp at hp; linarith
  exact List.mem_flatMap.mpr ⟨a, (hX a haN).mp ha,
    List.mem_map.mpr ⟨b, (hY b hbN).mp hb, rfl⟩⟩

/-- Nonnegative exponents prevent a high input occurrence from contributing
to a lower output exponent. -/
theorem mul {N : ℝ} {X X' Y Y' : TaylorSeries m d}
    (hX : MembersEqBelow N X X') (hY : MembersEqBelow N Y Y')
    (hLX : LowerBound 0 X) (hLX' : LowerBound 0 X')
    (hLY : LowerBound 0 Y) (hLY' : LowerBound 0 Y') :
    MembersEqBelow N (TaylorSeries.mul X Y) (TaylorSeries.mul X' Y') := by
  intro p hp
  exact ⟨mul_forward hX hY hLX hLY p hp,
    mul_forward hX.symm hY.symm hLX' hLY' p hp⟩

theorem mulTrunc {N M1 M2 : ℝ} {X X' Y Y' : TaylorSeries m d}
    (hX : MembersEqBelow N X X') (hY : MembersEqBelow N Y Y')
    (h1 : N ≤ M1) (h2 : N ≤ M2)
    (hLX : LowerBound 0 X) (hLX' : LowerBound 0 X')
    (hLY : LowerBound 0 Y) (hLY' : LowerBound 0 Y') :
    MembersEqBelow N (TaylorSeries.mulTrunc M1 X Y) (TaylorSeries.mulTrunc M2 X' Y') :=
  (hX.mul hY hLX hLX' hLY hLY').truncate h1 h2

theorem powTrunc {N M1 M2 : ℝ} {X Y : TaylorSeries m d}
    (h : MembersEqBelow N X Y) (h1 : N ≤ M1) (h2 : N ≤ M2)
    (hX : LowerBound 0 X) (hY : LowerBound 0 Y) (n : ℕ) :
    MembersEqBelow N (TaylorSeries.powTrunc M1 X n) (TaylorSeries.powTrunc M2 Y n) := by
  induction n with
  | zero => exact refl _ _
  | succ n ih =>
      exact ih.mulTrunc h h1 h2 (lowerBound_powTrunc hX n) (lowerBound_powTrunc hY n) hX hY

end MembersEqBelow

end Hilbert16.ExponentialMonomial.TaylorSeries

import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorTerms
/-!
# The on-path terms of the Taylor tree

Along the exponent `γ` itself every prefix carries exactly the single tail
monomial: in the band expansion all correction series have strictly positive
exponents, so the exponent `γ_d` receives only the product of the constant
terms. Every other child of an on-path prefix is strictly larger than `γ_d`.
Source: 04-calculus.tex:337–346.
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m : ℕ}

namespace TaylorTerm

variable {d : ℕ}

theorem one_mul (τ : TaylorTerm m d) : one.mul τ = τ := by
  cases τ
  simp [one, mul]

theorem mul_one (τ : TaylorTerm m d) : τ.mul one = τ := by
  cases τ
  simp [one, mul]

end TaylorTerm

namespace TaylorSeries

variable {d : ℕ}

/-- Every exponent is strictly positive. -/
def Positive (x : TaylorSeries m d) : Prop := ∀ p ∈ x, 0 < p.1

theorem positive_nil : Positive ([] : TaylorSeries m d) := fun _ h => by cases h

theorem positive_append {x y : TaylorSeries m d} (hx : Positive x) (hy : Positive y) :
    Positive (x ++ y) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hx p h
  · exact hy p h

theorem positive_flatMap {α : Type} (l : List α) (f : α → TaylorSeries m d)
    (hf : ∀ a ∈ l, Positive (f a)) : Positive (l.flatMap f) := by
  intro p hp
  obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
  exact hf a ha p hp

theorem positive_smul (c : ℂ) {x : TaylorSeries m d} (hx : Positive x) : Positive (smul c x) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact hx q hq

theorem positive_truncate (M : ℝ) {x : TaylorSeries m d} (hx : Positive x) :
    Positive (truncate M x) := fun p hp => hx p (List.mem_of_mem_filter hp)

theorem positive_mul_left {x y : TaylorSeries m d} (hx : Positive x) (hy : LowerBound 0 y) :
    Positive (mul x y) := by
  intro p hp
  obtain ⟨p₁, h₁, p₂, h₂, he⟩ := mem_mul hp
  rw [he]
  exact add_pos_of_pos_of_nonneg (hx p₁ h₁) (hy p₂ h₂)

theorem positive_mul_right {x y : TaylorSeries m d} (hx : LowerBound 0 x) (hy : Positive y) :
    Positive (mul x y) := by
  intro p hp
  obtain ⟨p₁, h₁, p₂, h₂, he⟩ := mem_mul hp
  rw [he]
  exact add_pos_of_nonneg_of_pos (hx p₁ h₁) (hy p₂ h₂)

theorem Positive.lowerBound {x : TaylorSeries m d} (hx : Positive x) : LowerBound 0 x :=
  fun p hp => (hx p hp).le

theorem positive_powTrunc_succ (M : ℝ) {x : TaylorSeries m d} (hx : Positive x) (n : ℕ) :
    Positive (powTrunc M x (n + 1)) :=
  positive_truncate M (positive_mul_right (lowerBound_powTrunc hx.lowerBound n) hx)

theorem positive_expSubOne (M : ℝ) {x : TaylorSeries m d} (hx : Positive x) :
    Positive (expSubOne M x) :=
  positive_flatMap _ _ fun n _ => positive_smul _ (positive_powTrunc_succ M hx n)

theorem coeffAt_append (c : ℝ) (x y : TaylorSeries m d) :
    coeffAt c (x ++ y) = coeffAt c x ++ coeffAt c y := by
  simp [coeffAt, List.filter_append]

theorem coeffAt_nil (c : ℝ) : coeffAt c ([] : TaylorSeries m d) = [] := rfl

theorem coeffAt_zero_of_positive {x : TaylorSeries m d} (hx : Positive x) : coeffAt 0 x = [] := by
  unfold coeffAt
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  · intro p hp
    simpa using (hx p hp).ne'

theorem coeffAt_zero_one : coeffAt 0 (one : TaylorSeries m d) = [TaylorTerm.one] := by
  simp [coeffAt, one]

theorem coeffAt_zero_expTrunc (M : ℝ) {x : TaylorSeries m d} (hx : Positive x) :
    coeffAt 0 (expTrunc M x) = [TaylorTerm.one] := by
  rw [expTrunc, coeffAt_append, coeffAt_zero_one, coeffAt_zero_of_positive (positive_expSubOne M hx),
    List.append_nil]

theorem coeffAt_truncate {c M : ℝ} (hc : c < M) (x : TaylorSeries m d) :
    coeffAt c (truncate M x) = coeffAt c x := by
  unfold coeffAt truncate
  rw [List.filter_filter]
  congr 2
  funext p
  by_cases h : p.1 = c
  · simp [h, hc]
  · simp [h]

theorem coeffAt_shift (c e : ℝ) (x : TaylorSeries m d) :
    coeffAt c (shift e x) = coeffAt (c - e) x := by
  unfold coeffAt shift
  rw [List.filter_map, List.map_map]
  have hpred : ((fun p : ℝ × TaylorTerm m d => decide (p.1 = c)) ∘
      fun p : ℝ × TaylorTerm m d => (p.1 + e, p.2)) =
      fun p : ℝ × TaylorTerm m d => decide (p.1 = c - e) := by
    funext p
    simp only [Function.comp_apply]
    exact decide_eq_decide.mpr ⟨fun h => by linarith, fun h => by linarith⟩
  rw [hpred]
  rfl

theorem coeffAt_zero_mul {x y : TaylorSeries m d} (hx : LowerBound 0 x) (hy : LowerBound 0 y) :
    coeffAt 0 (mul x y) =
      (coeffAt 0 x).flatMap fun s => (coeffAt 0 y).map fun t => s.mul t := by
  induction x with
  | nil => rfl
  | cons p x ih =>
    have hx' : LowerBound 0 x := fun q hq => hx q (List.mem_cons_of_mem _ hq)
    have hp : 0 ≤ p.1 := hx p List.mem_cons_self
    have hsplit : mul (p :: x) y = y.map (fun q => (p.1 + q.1, p.2.mul q.2)) ++ mul x y := rfl
    rw [hsplit, coeffAt_append, ih hx']
    by_cases h0 : p.1 = 0
    · have hhead : coeffAt 0 (p :: x) = p.2 :: coeffAt 0 x := by
        simp [coeffAt, h0]
      rw [hhead, List.flatMap_cons]
      congr 1
      simp only [coeffAt, List.filter_map, List.map_map, Function.comp_def, h0, zero_add]
    · have hpos : 0 < p.1 := lt_of_le_of_ne hp (Ne.symm h0)
      have hhead : coeffAt 0 (p :: x) = coeffAt 0 x := by
        simp [coeffAt, h0]
      have hnil : coeffAt 0 (y.map fun q => (p.1 + q.1, p.2.mul q.2)) = [] := by
        apply coeffAt_zero_of_positive
        intro r hr
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        exact add_pos_of_pos_of_nonneg hpos (hy q hq)
      rw [hhead, hnil, List.nil_append]

theorem coeffAt_zero_mulTrunc {M : ℝ} (hM : 0 < M) {x y : TaylorSeries m d}
    (hx : LowerBound 0 x) (hy : LowerBound 0 y) :
    coeffAt 0 (mulTrunc M x y) =
      (coeffAt 0 x).flatMap fun s => (coeffAt 0 y).map fun t => s.mul t := by
  rw [mulTrunc, coeffAt_truncate hM, coeffAt_zero_mul hx hy]

end TaylorSeries

end Hilbert16.ExponentialMonomial

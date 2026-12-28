import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
/-! # Induction on the derivative order

Jets of the members of a derivative family at a set of labels: the member reached by the derivative history `v` has at
a label `λ` and a word `w` the jet `J v λ w`. When the jet at an extended word `w ++ [s]` is bounded by the jet of the
derivative member `s :: v` at `w` plus `A 2^|w|` times a bound of the jets of `v` with at most `|w|` derivatives on the
labels of the set, the bound at the empty word for every member of history at most `T` gives bounds for all words of
length at most `T` minus the history, growing by the factor `1 + A 2^r` at each order `r`.
Source: `04-calculus.tex:513–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- The bound after `r` derivatives: `B` at order zero, multiplied by `1 + A 2^r` at order `r`. -/
def orderBound (B A : ℝ) : ℕ → ℝ
  | 0 => B
  | r + 1 => orderBound B A r * (1 + A * 2 ^ r)

theorem orderBound_nonneg {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) : ∀ r, 0 ≤ orderBound B A r
  | 0 => hB
  | r + 1 => mul_nonneg (orderBound_nonneg hB hA r) (by positivity)

theorem orderBound_le_succ {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (r : ℕ) :
    orderBound B A r ≤ orderBound B A (r + 1) := by
  have h := orderBound_nonneg hB hA r
  change orderBound B A r ≤ orderBound B A r * (1 + A * 2 ^ r)
  nlinarith [mul_nonneg h (mul_nonneg hA (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r))]

theorem orderBound_mono {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) {r s : ℕ} (h : r ≤ s) :
    orderBound B A r ≤ orderBound B A s := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (orderBound_le_succ hB hA _)

/-- The bound is the order-zero bound times a factor depending only on `A` and the order. -/
theorem orderBound_eq_mul (B A : ℝ) : ∀ r, orderBound B A r = B * orderBound 1 A r
  | 0 => by simp [orderBound]
  | r + 1 => by
    simp only [orderBound]
    rw [orderBound_eq_mul B A r]
    ring

/-- Induction on the derivative order. Members are indexed by their derivative histories; the order-zero bound holds
for every history of length at most `T`; the step relation bounds a jet at `w ++ [s]` by the jet of the derivative
member at `w` plus `A 2^|w|` times any bound of the jets with at most `|w|` derivatives on the labels of the set. Then
every jet at a word with history plus word length at most `T` is bounded by `orderBound B A |w|`.
Source: `04-calculus.tex:513–526`. -/
theorem jet_le_orderBound {Slot L : Type} (N : Set L) (J : List Slot → L → List Slot → ℂ) (T : ℕ) {B A : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (base : ∀ v, v.length ≤ T → ∀ l ∈ N, ‖J v l []‖ ≤ B)
    (step : ∀ v (s : Slot) (w : List Slot), v.length + w.length + 1 ≤ T → ∀ l ∈ N, ∀ X : ℝ, 0 ≤ X →
      (∀ l' ∈ N, ∀ u : List Slot, u.length ≤ w.length → ‖J v l' u‖ ≤ X) →
      ‖J v l (w ++ [s])‖ ≤ ‖J (s :: v) l w‖ + A * 2 ^ w.length * X) :
    ∀ v w, v.length + w.length ≤ T → ∀ l ∈ N, ‖J v l w‖ ≤ orderBound B A w.length := by
  have claim : ∀ r, ∀ v (w : List Slot), w.length ≤ r → v.length + w.length ≤ T → ∀ l ∈ N,
      ‖J v l w‖ ≤ orderBound B A r := by
    intro r
    induction r with
    | zero =>
      intro v w hw hT l hl
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
      subst hnil
      exact base v (by simpa using hT) l hl
    | succ r ih =>
      intro v w hw hT l hl
      rcases Nat.lt_or_ge w.length (r + 1) with hlt | hge
      · exact (ih v w (Nat.lt_succ_iff.mp hlt) hT l hl).trans (orderBound_le_succ hB hA r)
      · have hlen : w.length = r + 1 := le_antisymm hw hge
        obtain ⟨w', s, rfl⟩ : ∃ w' s, w = w' ++ [s] := by
          rcases List.eq_nil_or_concat w with h | ⟨w', s, h⟩
          · subst h
            simp at hlen
          · exact ⟨w', s, by rw [h, List.concat_eq_append]⟩
        have hw' : w'.length = r := by
          simp only [List.length_append, List.length_singleton] at hlen
          omega
        have hT' : v.length + w'.length + 1 ≤ T := by
          simp only [List.length_append, List.length_singleton] at hT
          omega
        have hX := orderBound_nonneg hB hA r
        have hlow : ∀ l' ∈ N, ∀ u : List Slot, u.length ≤ w'.length → ‖J v l' u‖ ≤ orderBound B A r :=
          fun l' hl' u hu => ih v u (hu.trans hw'.le) (by omega) l' hl'
        have hder : ‖J (s :: v) l w'‖ ≤ orderBound B A r :=
          ih (s :: v) w' hw'.le (by simp only [List.length_cons]; omega) l hl
        have hrel := step v s w' hT' l hl _ hX hlow
        rw [hw'] at hrel
        calc ‖J v l (w' ++ [s])‖ ≤ orderBound B A r + A * 2 ^ r * orderBound B A r := by linarith
          _ = orderBound B A (r + 1) := by simp only [orderBound]; ring
  intro v w hT l hl
  exact claim w.length v w le_rfl hT l hl

#print axioms orderBound_le_succ
#print axioms orderBound_mono
#print axioms orderBound_eq_mul
#print axioms jet_le_orderBound

/-- The order bound is at most the order-zero bound times `(1 + A 2^r)^r`. -/
theorem orderBound_le_pow {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∀ r, orderBound B A r ≤ B * (1 + A * 2 ^ r) ^ r
  | 0 => by simp [orderBound]
  | r + 1 => by
    have ih := orderBound_le_pow hB hA r
    have h2 : (1 + A * 2 ^ r) ≤ (1 + A * 2 ^ (r + 1)) := by
      have : (2 : ℝ) ^ r ≤ 2 ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ r)
      nlinarith
    have h1 : 0 ≤ 1 + A * 2 ^ r := by positivity
    calc orderBound B A (r + 1) = orderBound B A r * (1 + A * 2 ^ r) := rfl
      _ ≤ (B * (1 + A * 2 ^ r) ^ r) * (1 + A * 2 ^ r) := mul_le_mul_of_nonneg_right ih h1
      _ ≤ (B * (1 + A * 2 ^ (r + 1)) ^ r) * (1 + A * 2 ^ (r + 1)) := by
        apply mul_le_mul _ h2 h1 (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 r) hB
      _ = B * (1 + A * 2 ^ (r + 1)) ^ (r + 1) := by ring

/-- With a growing factor `A ≤ a exp(δ V)`, `exp(δ V) ≥ 1`, the order bound loses at most `exp(r δ V)` against the
order-zero bound. Source: `04-calculus.tex:520–526`. -/
theorem orderBound_le_exp {B A a δ V : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (ha : 0 ≤ a) (hδV : 0 ≤ δ * V)
    (hAa : A ≤ a * Real.exp (δ * V)) (r : ℕ) :
    orderBound B A r ≤ B * (1 + a * 2 ^ r) ^ r * Real.exp (r * (δ * V)) := by
  have hE : 1 ≤ Real.exp (δ * V) := Real.one_le_exp hδV
  have hbase : 1 + A * 2 ^ r ≤ (1 + a * 2 ^ r) * Real.exp (δ * V) := by
    have h2 : (0 : ℝ) ≤ 2 ^ r := by positivity
    have := mul_le_mul_of_nonneg_right hAa h2
    nlinarith [mul_nonneg ha h2]
  calc orderBound B A r ≤ B * (1 + A * 2 ^ r) ^ r := orderBound_le_pow hB hA r
    _ ≤ B * ((1 + a * 2 ^ r) * Real.exp (δ * V)) ^ r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase r) hB
    _ = B * (1 + a * 2 ^ r) ^ r * Real.exp (r * (δ * V)) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring

#print axioms orderBound_le_pow
#print axioms orderBound_le_exp

/-- The induction on the words with graded label sets: the labels of grade `r` need jets of order at most `r`, the
grades decrease, and one step of the relation at a label of grade `r + 1` reads only labels of grade `r`. Then every
label of a grade has its jets of that order bounded. Source: `04-calculus.tex:356–402,513–520`. -/
theorem jet_le_orderBound_graded {Slot L : Type} (G : ℕ → Set L) (anti : ∀ r, G (r + 1) ⊆ G r)
    (J : List Slot → L → List Slot → ℂ) (T : ℕ) {B A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (base : ∀ v, v.length ≤ T → ∀ r, ∀ l ∈ G r, ‖J v l []‖ ≤ B)
    (step : ∀ v (s : Slot) (w : List Slot), v.length + w.length + 1 ≤ T → ∀ l ∈ G (w.length + 1), ∀ X : ℝ, 0 ≤ X →
      (∀ l' ∈ G w.length, ∀ u : List Slot, u.length ≤ w.length → ‖J v l' u‖ ≤ X) →
      ‖J v l (w ++ [s])‖ ≤ ‖J (s :: v) l w‖ + A * 2 ^ w.length * X) :
    ∀ v w, v.length + w.length ≤ T → ∀ l ∈ G w.length, ‖J v l w‖ ≤ orderBound B A w.length := by
  have claim : ∀ r, ∀ v (w : List Slot), w.length ≤ r → v.length + w.length ≤ T → ∀ l ∈ G r,
      ‖J v l w‖ ≤ orderBound B A r := by
    intro r
    induction r with
    | zero =>
      intro v w hw hT l hl
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
      subst hnil
      exact base v (by simpa using hT) 0 l hl
    | succ r ih =>
      intro v w hw hT l hl
      rcases Nat.lt_or_ge w.length (r + 1) with hlt | hge
      · exact (ih v w (Nat.lt_succ_iff.mp hlt) hT l (anti r hl)).trans (orderBound_le_succ hB hA r)
      · have hlen : w.length = r + 1 := le_antisymm hw hge
        obtain ⟨w', s, rfl⟩ : ∃ w' s, w = w' ++ [s] := by
          rcases List.eq_nil_or_concat w with h | ⟨w', s, h⟩
          · subst h
            simp at hlen
          · exact ⟨w', s, by rw [h, List.concat_eq_append]⟩
        have hw' : w'.length = r := by
          simp only [List.length_append, List.length_singleton] at hlen
          omega
        have hT' : v.length + w'.length + 1 ≤ T := by
          simp only [List.length_append, List.length_singleton] at hT
          omega
        have hX := orderBound_nonneg hB hA r
        have hder : ‖J (s :: v) l w'‖ ≤ orderBound B A r :=
          ih (s :: v) w' hw'.le (by simp only [List.length_cons]; omega) l (anti r hl)
        have hrel := step v s w' hT' l (by rw [hw']; exact hl) (orderBound B A r) hX (by
          intro l' hl' u hu
          rw [hw'] at hl' hu
          exact ih v u hu (by omega) l' hl')
        rw [hw'] at hrel
        calc ‖J v l (w' ++ [s])‖ ≤ orderBound B A r + A * 2 ^ r * orderBound B A r := by linarith
          _ = orderBound B A (r + 1) := by simp only [orderBound]; ring
  intro v w hT l hl
  exact claim w.length v w le_rfl hT l hl

#print axioms jet_le_orderBound_graded

end Hilbert16.CleanRoom

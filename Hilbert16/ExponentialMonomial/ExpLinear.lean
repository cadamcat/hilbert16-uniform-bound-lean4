import Hilbert16.Blueprint.PacketBounds
/-!
# Exponentially linear bounds

A quantity depending on a situation `x` is exponentially linear in a size
`Λ x ≥ 1` when it is at most `exp (a Λ x)` for one constant `a ≥ 0` common
to all situations. Constants, products, powers, finite sums and exponentials
of linearly bounded exponents keep this form, and a logarithmic norm bounded
this way grows linearly in `Λ`.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/-- Bounded by `exp (a Λ x)` with one constant `a ≥ 0` over all situations. -/
def ExpLin {X : Type*} (Λ f : X → ℝ) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ∀ x, f x ≤ Real.exp (a * Λ x)

namespace ExpLin

variable {X : Type*} {Λ f g : X → ℝ}

theorem of_le (hΛ : ∀ x, 0 ≤ Λ x) {a : ℝ} (ha : 0 ≤ a) (h : ∀ x, f x ≤ Real.exp (a * Λ x)) :
    ExpLin Λ f :=
  ⟨a, ha, h⟩

theorem mono (hfg : ∀ x, f x ≤ g x) (hg : ExpLin Λ g) : ExpLin Λ f := by
  obtain ⟨a, ha, h⟩ := hg
  exact ⟨a, ha, fun x => (hfg x).trans (h x)⟩

theorem const (hΛ : ∀ x, 1 ≤ Λ x) (c : ℝ) : ExpLin Λ (fun _ => c) := by
  refine ⟨|c|, abs_nonneg c, fun x => ?_⟩
  have h1 : |c| ≤ |c| * Λ x := le_mul_of_one_le_right (abs_nonneg c) (hΛ x)
  have h2 := Real.add_one_le_exp (|c| * Λ x)
  have h3 := le_abs_self c
  linarith

theorem self (hΛ : ∀ x, 0 ≤ Λ x) : ExpLin Λ Λ := by
  refine ⟨1, zero_le_one, fun x => ?_⟩
  rw [one_mul]
  linarith [Real.add_one_le_exp (Λ x)]

theorem exp_of_le (hΛ : ∀ x, 0 ≤ Λ x) {a : ℝ} (ha : 0 ≤ a) (h : ∀ x, g x ≤ a * Λ x) :
    ExpLin Λ (fun x => Real.exp (g x)) :=
  ⟨a, ha, fun x => Real.exp_le_exp.mpr (h x)⟩

theorem mul (hΛ : ∀ x, 0 ≤ Λ x) (hf0 : ∀ x, 0 ≤ f x) (hf : ExpLin Λ f) (hg : ExpLin Λ g) :
    ExpLin Λ (fun x => f x * g x) := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨c, hc, hgc⟩ := hg
  refine ⟨a + c, add_nonneg ha hc, fun x => ?_⟩
  calc f x * g x ≤ f x * Real.exp (c * Λ x) := mul_le_mul_of_nonneg_left (hgc x) (hf0 x)
    _ ≤ Real.exp (a * Λ x) * Real.exp (c * Λ x) :=
        mul_le_mul_of_nonneg_right (hfa x) (Real.exp_pos _).le
    _ = Real.exp ((a + c) * Λ x) := by rw [← Real.exp_add]; ring_nf

theorem pow (hΛ : ∀ x, 0 ≤ Λ x) (hf0 : ∀ x, 0 ≤ f x) (hf : ExpLin Λ f) (N : ℕ) :
    ExpLin Λ (fun x => f x ^ N) := by
  obtain ⟨a, ha, hfa⟩ := hf
  refine ⟨N * a, mul_nonneg (Nat.cast_nonneg N) ha, fun x => ?_⟩
  calc f x ^ N ≤ Real.exp (a * Λ x) ^ N := pow_le_pow_left₀ (hf0 x) (hfa x) N
    _ = Real.exp (N * a * Λ x) := by rw [← Real.exp_nat_mul]; ring_nf

theorem add (hΛ : ∀ x, 1 ≤ Λ x) (hf : ExpLin Λ f) (hg : ExpLin Λ g) :
    ExpLin Λ (fun x => f x + g x) := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨c, hc, hgc⟩ := hg
  refine ⟨a + c + 1, by positivity, fun x => ?_⟩
  have hΛ0 : 0 ≤ Λ x := le_trans zero_le_one (hΛ x)
  have h1 : Real.exp (a * Λ x) ≤ Real.exp ((a + c) * Λ x) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (c * Λ x) ≤ Real.exp ((a + c) * Λ x) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2' : (2 : ℝ) ≤ Real.exp (Λ x) := by
    have := Real.add_one_le_exp (Λ x)
    linarith [hΛ x]
  calc f x + g x ≤ 2 * Real.exp ((a + c) * Λ x) := by linarith [hfa x, hgc x]
    _ ≤ Real.exp (Λ x) * Real.exp ((a + c) * Λ x) :=
        mul_le_mul_of_nonneg_right h2' (Real.exp_pos _).le
    _ = Real.exp ((a + c + 1) * Λ x) := by rw [← Real.exp_add]; ring_nf

theorem list_sum {ι : Type*} (hΛ : ∀ x, 1 ≤ Λ x) (L : List ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ L, ExpLin Λ (f i)) : ExpLin Λ (fun x => (L.map fun i => f i x).sum) := by
  induction L with
  | nil => simpa using const hΛ 0
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add hΛ (hf i List.mem_cons_self) (ih fun j hj => hf j (List.mem_cons_of_mem _ hj))

theorem finset_sum {ι : Type*} (hΛ : ∀ x, 1 ≤ Λ x) (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, ExpLin Λ (f i)) : ExpLin Λ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const hΛ 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact add hΛ (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Restriction to a smaller set of situations. -/
theorem comp {Y : Type*} (φ : Y → X) (hf : ExpLin Λ f) : ExpLin (Λ ∘ φ) (f ∘ φ) := by
  obtain ⟨a, ha, h⟩ := hf
  exact ⟨a, ha, fun y => h (φ y)⟩

/-- A larger size keeps the bound. -/
theorem size_mono {Λ' : X → ℝ} (hΛ : ∀ x, 0 ≤ Λ x) (hΛΛ' : ∀ x, Λ x ≤ Λ' x)
    (hf : ExpLin Λ f) : ExpLin Λ' f := by
  obtain ⟨a, ha, h⟩ := hf
  exact ⟨a, ha, fun x => (h x).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hΛΛ' x) ha))⟩

/-- A size dominated by a multiple keeps the bound. -/
theorem size_le_mul {Λ' : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (hΛΛ' : ∀ x, Λ x ≤ c * Λ' x)
    (hf : ExpLin Λ f) : ExpLin Λ' f := by
  obtain ⟨a, ha, h⟩ := hf
  refine ⟨a * c, mul_nonneg ha hc, fun x => (h x).trans (Real.exp_le_exp.mpr ?_)⟩
  calc a * Λ x ≤ a * (c * Λ' x) := mul_le_mul_of_nonneg_left (hΛΛ' x) ha
    _ = a * c * Λ' x := by ring

/-- The logarithmic norm of an exponentially linear norm grows linearly. -/
theorem logPlusNorm_le {v : X → ℂ} (hΛ : ∀ x, 0 ≤ Λ x) (hv : ExpLin Λ (fun x => ‖v x‖)) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x, logPlusNorm (v x) ≤ a * Λ x := by
  obtain ⟨a, ha, h⟩ := hv
  refine ⟨a, ha, fun x => ?_⟩
  unfold logPlusNorm
  have h1 : max 1 ‖v x‖ ≤ Real.exp (a * Λ x) :=
    max_le (Real.one_le_exp (mul_nonneg ha (hΛ x))) (h x)
  calc Real.log (max 1 ‖v x‖) ≤ Real.log (Real.exp (a * Λ x)) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h1
    _ = a * Λ x := Real.log_exp _

end ExpLin

/-- A norm whose logarithmic norm is at most `G` is at most `exp G`. -/
theorem norm_le_exp_of_logPlusNorm {z : ℂ} {G : ℝ} (h : logPlusNorm z ≤ G) : ‖z‖ ≤ Real.exp G := by
  unfold logPlusNorm at h
  have hpos : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
    _ = Real.exp (Real.log (max 1 ‖z‖)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp G := Real.exp_le_exp.mpr h

end Hilbert16.ExponentialMonomial

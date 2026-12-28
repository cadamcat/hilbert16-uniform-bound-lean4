import Mathlib
/-! # Fast decay and exponential growth along a sequence

Along a sequence with a real scale `Z`, a complex sequence decays fast when it is eventually at most `M exp (-a Z)`
for every `a`, with `M` depending on `a`, and grows exponentially when it is eventually at most `M exp (a Z)` for one
`a`. Fast decay is closed under sums, finite sums, constant multiples and products with exponentially growing
sequences, and passes to sequences eventually dominated by fast decaying ones; with a scale tending to infinity a fast
decaying sequence tends to zero. These are the estimates of the derivatives of the deleted coefficients at negative
prefixes. Source: `04-calculus.tex:504–534`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Topology

/-- Fast decay along a sequence with scale `Z`: for every `a`, eventually at most `M exp (-a Z)`. -/
def FastDecay (f : ℕ → ℂ) (Z : ℕ → ℝ) : Prop :=
  ∀ a : ℝ, ∃ M : ℝ, ∀ᶠ q in atTop, ‖f q‖ ≤ M * Real.exp (-a * Z q)

/-- Exponential growth along a sequence with scale `Z`: for one `a`, eventually at most `M exp (a Z)`. -/
def ExpGrowth (g : ℕ → ℂ) (Z : ℕ → ℝ) : Prop :=
  ∃ a M : ℝ, ∀ᶠ q in atTop, ‖g q‖ ≤ M * Real.exp (a * Z q)

namespace FastDecay

variable {f g : ℕ → ℂ} {Z : ℕ → ℝ}

theorem zero : FastDecay (fun _ => 0) Z := fun _ =>
  ⟨0, Eventually.of_forall fun q => by simp⟩

theorem of_le (hg : FastDecay g Z) (le : ∀ᶠ q in atTop, ‖f q‖ ≤ ‖g q‖) : FastDecay f Z := fun a => by
  obtain ⟨M, hM⟩ := hg a
  exact ⟨M, by filter_upwards [hM, le] with q h1 h2 using h2.trans h1⟩

theorem congr (hf : FastDecay f Z) (eq : ∀ᶠ q in atTop, g q = f q) : FastDecay g Z :=
  hf.of_le (by filter_upwards [eq] with q h using by rw [h])

theorem add (hf : FastDecay f Z) (hg : FastDecay g Z) : FastDecay (fun q => f q + g q) Z := fun a => by
  obtain ⟨M₁, h₁⟩ := hf a
  obtain ⟨M₂, h₂⟩ := hg a
  refine ⟨M₁ + M₂, ?_⟩
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  calc ‖f q + g q‖ ≤ ‖f q‖ + ‖g q‖ := norm_add_le _ _
    _ ≤ M₁ * Real.exp (-a * Z q) + M₂ * Real.exp (-a * Z q) := add_le_add hq₁ hq₂
    _ = (M₁ + M₂) * Real.exp (-a * Z q) := by ring

theorem neg (hf : FastDecay f Z) : FastDecay (fun q => -f q) Z :=
  hf.of_le (Eventually.of_forall fun q => by rw [norm_neg])

theorem sub (hf : FastDecay f Z) (hg : FastDecay g Z) : FastDecay (fun q => f q - g q) Z := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem const_mul (hf : FastDecay f Z) (c : ℂ) : FastDecay (fun q => c * f q) Z := fun a => by
  obtain ⟨M, hM⟩ := hf a
  refine ⟨‖c‖ * M, ?_⟩
  filter_upwards [hM] with q hq
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hq (norm_nonneg c)

theorem finset_sum {ι : Type} (s : Finset ι) {F : ι → ℕ → ℂ} (hF : ∀ i ∈ s, FastDecay (F i) Z) :
    FastDecay (fun q => ∑ i ∈ s, F i q) Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : FastDecay (fun _ => 0) Z)
  | insert i s hi ih =>
    have h := (hF i (Finset.mem_insert_self i s)).add (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
    refine h.congr (Eventually.of_forall fun q => ?_)
    simp only [Finset.sum_insert hi]

theorem list_sum {ι : Type} (l : List ι) {F : ι → ℕ → ℂ} (hF : ∀ i ∈ l, FastDecay (F i) Z) :
    FastDecay (fun q => (l.map fun i => F i q).sum) Z := by
  induction l with
  | nil => simpa using (zero : FastDecay (fun _ => 0) Z)
  | cons i l ih =>
    have h := (hF i (List.mem_cons_self)).add (ih fun j hj => hF j (List.mem_cons_of_mem i hj))
    refine h.congr (Eventually.of_forall fun q => ?_)
    simp only [List.map_cons, List.sum_cons]

theorem mul_growth (hf : FastDecay f Z) (hg : ExpGrowth g Z) : FastDecay (fun q => f q * g q) Z := fun a => by
  obtain ⟨b, N, hN⟩ := hg
  obtain ⟨M, hM⟩ := hf (a + b)
  refine ⟨|M| * |N|, ?_⟩
  filter_upwards [hM, hN] with q hq hgq
  have hM' : ‖f q‖ ≤ |M| * Real.exp (-(a + b) * Z q) :=
    hq.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (Real.exp_pos _).le)
  have hN' : ‖g q‖ ≤ |N| * Real.exp (b * Z q) :=
    hgq.trans (mul_le_mul_of_nonneg_right (le_abs_self N) (Real.exp_pos _).le)
  rw [norm_mul]
  calc ‖f q‖ * ‖g q‖ ≤ (|M| * Real.exp (-(a + b) * Z q)) * (|N| * Real.exp (b * Z q)) :=
        mul_le_mul hM' hN' (norm_nonneg _) (by positivity)
    _ = |M| * |N| * Real.exp (-a * Z q) := by
        rw [show |M| * Real.exp (-(a + b) * Z q) * (|N| * Real.exp (b * Z q)) =
          |M| * |N| * (Real.exp (-(a + b) * Z q) * Real.exp (b * Z q)) by ring, ← Real.exp_add]
        congr 2
        ring

theorem growth_mul (hg : ExpGrowth g Z) (hf : FastDecay f Z) : FastDecay (fun q => g q * f q) Z :=
  (hf.mul_growth hg).congr (Eventually.of_forall fun q => mul_comm _ _)

/-- With a scale tending to infinity, a fast decaying sequence tends to zero. -/
theorem tendsto_zero (hf : FastDecay f Z) (hZ : Tendsto Z atTop atTop) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hf 1
  have hexp : Tendsto (fun q => M * Real.exp (-1 * Z q)) atTop (𝓝 0) := by
    have h : Tendsto (fun q => Real.exp (-1 * Z q)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun q => -1 * Z q) atTop atBot :=
        Tendsto.congr (fun q => by simp [Function.comp]) (tendsto_neg_atTop_atBot.comp hZ)
      exact Real.tendsto_exp_atBot.comp h1
    simpa using h.const_mul M
  refine squeeze_zero_norm' hM hexp

/-- A fast decaying sequence is eventually bounded. -/
theorem bounded (hf : FastDecay f Z) : ∃ M : ℝ, ∀ᶠ q in atTop, ‖f q‖ ≤ M := by
  obtain ⟨M, hM⟩ := hf 0
  exact ⟨M, by filter_upwards [hM] with q hq using by simpa using hq⟩

/-- Fast decay along a sequence follows when, for every `a`, every subsequence has a further subsequence along which
the sequence is eventually at most `M exp (-a Z)` for some `M`. -/
theorem of_subseq (h : ∀ a : ℝ, ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ M : ℝ,
    ∀ᶠ q in atTop, ‖f (φ (ψ q))‖ ≤ M * Real.exp (-a * Z (φ (ψ q)))) : FastDecay f Z := by
  intro a
  by_contra hne
  push Not at hne
  obtain ⟨φ, hφ, big⟩ := Filter.extraction_forall_of_frequently (fun r : ℕ => hne r)
  obtain ⟨ψ, hψ, M, hM⟩ := h a φ hφ
  obtain ⟨q, hq, hqM⟩ := (hM.and (eventually_gt_atTop ⌈M⌉₊)).exists
  have hb := big (ψ q)
  have hE := Real.exp_pos (-a * Z (φ (ψ q)))
  have h1 : (q : ℝ) ≤ (ψ q : ℝ) := by exact_mod_cast hψ.id_le q
  have h2 : M < (q : ℝ) := lt_of_le_of_lt (Nat.le_ceil M) (by exact_mod_cast hqM)
  nlinarith [mul_pos (show (0 : ℝ) < (ψ q : ℝ) - M by linarith) hE]

end FastDecay

namespace ExpGrowth

variable {f g : ℕ → ℂ} {Z : ℕ → ℝ}

theorem mul (hf : ExpGrowth f Z) (hg : ExpGrowth g Z) : ExpGrowth (fun q => f q * g q) Z := by
  obtain ⟨a, M, hM⟩ := hf
  obtain ⟨b, N, hN⟩ := hg
  refine ⟨a + b, |M| * |N|, ?_⟩
  filter_upwards [hM, hN] with q hq hgq
  have hM' : ‖f q‖ ≤ |M| * Real.exp (a * Z q) :=
    hq.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (Real.exp_pos _).le)
  have hN' : ‖g q‖ ≤ |N| * Real.exp (b * Z q) :=
    hgq.trans (mul_le_mul_of_nonneg_right (le_abs_self N) (Real.exp_pos _).le)
  rw [norm_mul]
  calc ‖f q‖ * ‖g q‖ ≤ (|M| * Real.exp (a * Z q)) * (|N| * Real.exp (b * Z q)) :=
        mul_le_mul hM' hN' (norm_nonneg _) (by positivity)
    _ = |M| * |N| * Real.exp ((a + b) * Z q) := by
        rw [show (|M| * Real.exp (a * Z q)) * (|N| * Real.exp (b * Z q)) =
          |M| * |N| * (Real.exp (a * Z q) * Real.exp (b * Z q)) by ring, ← Real.exp_add]
        congr 2
        ring

theorem const (c : ℂ) : ExpGrowth (fun _ => c) Z :=
  ⟨0, ‖c‖, Eventually.of_forall fun q => by simp⟩

end ExpGrowth

#print axioms FastDecay.add
#print axioms FastDecay.finset_sum
#print axioms FastDecay.list_sum
#print axioms FastDecay.mul_growth
#print axioms FastDecay.tendsto_zero
#print axioms FastDecay.bounded
#print axioms FastDecay.of_subseq
#print axioms ExpGrowth.mul

end Hilbert16.CleanRoom

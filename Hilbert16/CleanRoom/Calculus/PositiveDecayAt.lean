import Mathlib
/-! # Decay at one exponent along a sequence

Along a sequence with a real scale `Z`, a complex sequence decays at the exponent `a` when it is eventually at most
`M exp (-a Z)`, and grows at the exponent `b` when it is eventually at most `M exp (b Z)`. Decay at one exponent is
closed under sums, finite sums and constant multiples; a sequence decaying at `a + b` times one growing at `b` decays at
`a`; with a scale eventually nonnegative, decay at an exponent gives decay at every smaller one and growth at an exponent
growth at every larger one. Fast decay is decay at every exponent, and exponential growth is growth at one exponent.
Finitely many exponents suffice for finitely many products, so finitely many estimates are read along a sequence.
Source: `04-calculus.tex:504–534`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Topology

/-- Decay at the exponent `a` along a sequence with scale `Z`: eventually at most `M exp (-a Z)`. -/
def DecayAt (a : ℝ) (f : ℕ → ℂ) (Z : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ᶠ q in atTop, ‖f q‖ ≤ M * Real.exp (-a * Z q)

/-- Growth at the exponent `b` along a sequence with scale `Z`: eventually at most `M exp (b Z)`. -/
def ExpGrowthAt (b : ℝ) (g : ℕ → ℂ) (Z : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ᶠ q in atTop, ‖g q‖ ≤ M * Real.exp (b * Z q)

namespace DecayAt

variable {f g : ℕ → ℂ} {Z : ℕ → ℝ} {a : ℝ}

theorem zero : DecayAt a (fun _ => 0) Z :=
  ⟨0, Eventually.of_forall fun q => by simp⟩

theorem of_le (hg : DecayAt a g Z) (le : ∀ᶠ q in atTop, ‖f q‖ ≤ ‖g q‖) : DecayAt a f Z := by
  obtain ⟨M, hM⟩ := hg
  exact ⟨M, by filter_upwards [hM, le] with q h1 h2 using h2.trans h1⟩

theorem congr (hf : DecayAt a f Z) (eq : ∀ᶠ q in atTop, g q = f q) : DecayAt a g Z :=
  hf.of_le (by filter_upwards [eq] with q h using by rw [h])

theorem add (hf : DecayAt a f Z) (hg : DecayAt a g Z) : DecayAt a (fun q => f q + g q) Z := by
  obtain ⟨M₁, h₁⟩ := hf
  obtain ⟨M₂, h₂⟩ := hg
  refine ⟨M₁ + M₂, ?_⟩
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  calc ‖f q + g q‖ ≤ ‖f q‖ + ‖g q‖ := norm_add_le _ _
    _ ≤ M₁ * Real.exp (-a * Z q) + M₂ * Real.exp (-a * Z q) := add_le_add hq₁ hq₂
    _ = (M₁ + M₂) * Real.exp (-a * Z q) := by ring

theorem neg (hf : DecayAt a f Z) : DecayAt a (fun q => -f q) Z :=
  hf.of_le (Eventually.of_forall fun q => by rw [norm_neg])

theorem sub (hf : DecayAt a f Z) (hg : DecayAt a g Z) : DecayAt a (fun q => f q - g q) Z := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem const_mul (hf : DecayAt a f Z) (c : ℂ) : DecayAt a (fun q => c * f q) Z := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨‖c‖ * M, ?_⟩
  filter_upwards [hM] with q hq
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hq (norm_nonneg c)

theorem finset_sum {ι : Type} (s : Finset ι) {F : ι → ℕ → ℂ} (hF : ∀ i ∈ s, DecayAt a (F i) Z) :
    DecayAt a (fun q => ∑ i ∈ s, F i q) Z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : DecayAt a (fun _ => 0) Z)
  | insert i s hi ih =>
    have h := (hF i (Finset.mem_insert_self i s)).add (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
    refine h.congr (Eventually.of_forall fun q => ?_)
    simp only [Finset.sum_insert hi]

theorem list_sum {ι : Type} (l : List ι) {F : ι → ℕ → ℂ} (hF : ∀ i ∈ l, DecayAt a (F i) Z) :
    DecayAt a (fun q => (l.map fun i => F i q).sum) Z := by
  induction l with
  | nil => simpa using (zero : DecayAt a (fun _ => 0) Z)
  | cons i l ih =>
    have h := (hF i List.mem_cons_self).add (ih fun j hj => hF j (List.mem_cons_of_mem i hj))
    refine h.congr (Eventually.of_forall fun q => ?_)
    simp only [List.map_cons, List.sum_cons]

/-- With a scale eventually nonnegative, decay at an exponent gives decay at every smaller one. -/
theorem mono (hf : DecayAt a f Z) {a' : ℝ} (ha : a' ≤ a) (hZ : ∀ᶠ q in atTop, 0 ≤ Z q) : DecayAt a' f Z := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨|M|, ?_⟩
  filter_upwards [hM, hZ] with q hq hz
  have hexp : Real.exp (-a * Z q) ≤ Real.exp (-a' * Z q) := Real.exp_le_exp.mpr (by nlinarith)
  calc ‖f q‖ ≤ M * Real.exp (-a * Z q) := hq
    _ ≤ |M| * Real.exp (-a * Z q) := mul_le_mul_of_nonneg_right (le_abs_self M) (Real.exp_pos _).le
    _ ≤ |M| * Real.exp (-a' * Z q) := mul_le_mul_of_nonneg_left hexp (abs_nonneg M)

/-- A sequence decaying at `a + b` times one growing at `b` decays at `a`. -/
theorem mul_growth {b : ℝ} (hf : DecayAt (a + b) f Z) (hg : ExpGrowthAt b g Z) :
    DecayAt a (fun q => f q * g q) Z := by
  obtain ⟨N, hN⟩ := hg
  obtain ⟨M, hM⟩ := hf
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

end DecayAt

namespace ExpGrowthAt

variable {f g : ℕ → ℂ} {Z : ℕ → ℝ}

end ExpGrowthAt

end Hilbert16.CleanRoom

import Hilbert16.CleanRoom.Calculus.PositiveDecay
/-! # Decay at one exponent along a sequence

Along a sequence with a real scale `Z`, a complex sequence decays at the exponent `a` when it is eventually at most
`M exp (-a Z)`, and grows at the exponent `b` when it is eventually at most `M exp (b Z)`. Decay at one exponent is
closed under sums, finite sums and constant multiples; a sequence decaying at `a + b` times one growing at `b` decays at
`a`; with a scale eventually nonnegative, decay at an exponent gives decay at every smaller one and growth at an exponent
growth at every larger one. Fast decay is decay at every exponent, and exponential growth is growth at one exponent.
Finitely many exponents suffice for finitely many products, so finitely many estimates are read along a sequence.
Source: `04-calculus.tex:504–534`. -/

set_option autoImplicit false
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

/-- A sequence decaying at `a + b` times one growing at `b`, in the other order, decays at `a`. -/
theorem growth_mul {b : ℝ} (hg : ExpGrowthAt b g Z) (hf : DecayAt (a + b) f Z) :
    DecayAt a (fun q => g q * f q) Z :=
  (hf.mul_growth hg).congr (Eventually.of_forall fun q => mul_comm _ _)

/-- A sequence decaying at the exponent zero is eventually bounded. -/
theorem bounded (hf : DecayAt 0 f Z) : ∃ M : ℝ, ∀ᶠ q in atTop, ‖f q‖ ≤ M := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, by filter_upwards [hM] with q hq using by simpa using hq⟩

/-- Decay at one exponent along a sequence follows when every subsequence has a further subsequence along which the
sequence is eventually at most `M exp (-a Z)` for some `M`. -/
theorem of_subseq (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ M : ℝ,
    ∀ᶠ q in atTop, ‖f (φ (ψ q))‖ ≤ M * Real.exp (-a * Z (φ (ψ q)))) : DecayAt a f Z := by
  by_contra hne
  have hne' : ∀ M : ℝ, ∃ᶠ q in atTop, M * Real.exp (-a * Z q) < ‖f q‖ := by
    intro M
    by_contra hM
    exact hne ⟨M, by simpa [Filter.not_frequently, not_lt] using hM⟩
  obtain ⟨φ, hφ, big⟩ := Filter.extraction_forall_of_frequently (fun r : ℕ => hne' r)
  obtain ⟨ψ, hψ, M, hM⟩ := h φ hφ
  obtain ⟨q, hq, hqM⟩ := (hM.and (eventually_gt_atTop ⌈M⌉₊)).exists
  have hb := big (ψ q)
  have hE := Real.exp_pos (-a * Z (φ (ψ q)))
  have h1 : (q : ℝ) ≤ (ψ q : ℝ) := by exact_mod_cast hψ.id_le q
  have h2 : M < (q : ℝ) := lt_of_le_of_lt (Nat.le_ceil M) (by exact_mod_cast hqM)
  nlinarith [mul_pos (show (0 : ℝ) < (ψ q : ℝ) - M by linarith) hE]

end DecayAt

namespace ExpGrowthAt

variable {f g : ℕ → ℂ} {Z : ℕ → ℝ}

/-- With a scale eventually nonnegative, growth at an exponent gives growth at every larger one. -/
theorem mono {b : ℝ} (hg : ExpGrowthAt b g Z) {b' : ℝ} (hb : b ≤ b') (hZ : ∀ᶠ q in atTop, 0 ≤ Z q) :
    ExpGrowthAt b' g Z := by
  obtain ⟨M, hM⟩ := hg
  refine ⟨|M|, ?_⟩
  filter_upwards [hM, hZ] with q hq hz
  have hexp : Real.exp (b * Z q) ≤ Real.exp (b' * Z q) := Real.exp_le_exp.mpr (by nlinarith)
  calc ‖g q‖ ≤ M * Real.exp (b * Z q) := hq
    _ ≤ |M| * Real.exp (b * Z q) := mul_le_mul_of_nonneg_right (le_abs_self M) (Real.exp_pos _).le
    _ ≤ |M| * Real.exp (b' * Z q) := mul_le_mul_of_nonneg_left hexp (abs_nonneg M)

end ExpGrowthAt

/-- Fast decay is decay at every exponent. -/
theorem FastDecay.decayAt {f : ℕ → ℂ} {Z : ℕ → ℝ} (hf : FastDecay f Z) (a : ℝ) : DecayAt a f Z := hf a

/-- Exponential growth is growth at one exponent. -/
theorem ExpGrowth.exists_growthAt {g : ℕ → ℂ} {Z : ℕ → ℝ} (hg : ExpGrowth g Z) : ∃ b : ℝ, ExpGrowthAt b g Z := by
  obtain ⟨b, M, hM⟩ := hg
  exact ⟨b, M, hM⟩

/-- Finitely many exponentially growing sequences grow at one common exponent, with a scale eventually nonnegative. -/
theorem exists_common_growthAt {ι : Type} (s : Finset ι) {G : ι → ℕ → ℂ} {Z : ℕ → ℝ}
    (hG : ∀ i ∈ s, ExpGrowth (G i) Z) (hZ : ∀ᶠ q in atTop, 0 ≤ Z q) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ i ∈ s, ExpGrowthAt b (G i) Z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun i hi => by simp at hi⟩
  | insert i s _ ih =>
    obtain ⟨b₁, h₁⟩ := (hG i (Finset.mem_insert_self i s)).exists_growthAt
    obtain ⟨b₂, hb₂, h₂⟩ := ih fun j hj => hG j (Finset.mem_insert_of_mem hj)
    refine ⟨max b₁ b₂, le_max_of_le_right hb₂, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h₁.mono (le_max_left _ _) hZ
    · exact (h₂ j hj).mono (le_max_right _ _) hZ

#print axioms DecayAt.mono
#print axioms DecayAt.mul_growth
#print axioms DecayAt.finset_sum
#print axioms DecayAt.bounded
#print axioms DecayAt.of_subseq
#print axioms ExpGrowthAt.mono
#print axioms exists_common_growthAt

end Hilbert16.CleanRoom

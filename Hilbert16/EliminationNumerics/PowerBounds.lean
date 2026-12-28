import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Systems
/-!
# Power-bounded sequences

A real sequence is power bounded with exponent `P` in a numerical width `r`
if it is eventually at most a constant times `r^{-P}`. The exponent of a sum,
product or power is computed from the exponents of its parts, so it never
depends on the constants.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter
open scoped Topology
open Hilbert16.Blueprint.Elimination

/-- Eventual power bound with a fixed exponent. -/
def PowerBounded (r : NumericalWidth) (f : ℕ → ℝ) (P : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ q in atTop, |f q| ≤ C * (r.value q ^ P)⁻¹

namespace PowerBounded

variable {r : NumericalWidth} {f g : ℕ → ℝ} {P Q : ℕ}

theorem inv_pow_pos (r : NumericalWidth) (q P : ℕ) : 0 < (r.value q ^ P)⁻¹ :=
  inv_pos.2 (pow_pos (r.positive q) P)

theorem one_le_inv_pow (r : NumericalWidth) (q P : ℕ) : 1 ≤ (r.value q ^ P)⁻¹ :=
  (one_le_inv₀ (pow_pos (r.positive q) P)).2 (pow_le_one₀ (r.positive q).le (r.small q))

theorem inv_pow_mono (r : NumericalWidth) (q : ℕ) {P Q : ℕ} (h : P ≤ Q) :
    (r.value q ^ P)⁻¹ ≤ (r.value q ^ Q)⁻¹ :=
  inv_anti₀ (pow_pos (r.positive q) Q) (pow_le_pow_of_le_one (r.positive q).le (r.small q) h)

theorem const (r : NumericalWidth) (c : ℝ) : PowerBounded r (fun _ => c) 0 :=
  ⟨|c|, Eventually.of_forall fun q => by simp⟩

theorem invPow (r : NumericalWidth) (C : ℝ) (m : ℕ) :
    PowerBounded r (fun q => C * (r.value q ^ m)⁻¹) m :=
  ⟨|C|, Eventually.of_forall fun q => by
    rw [abs_mul, abs_of_pos (inv_pow_pos r q m)]⟩

theorem mulPow (r : NumericalWidth) (C : ℝ) (m : ℕ) :
    PowerBounded r (fun q => C * r.value q ^ m) 0 :=
  ⟨|C|, Eventually.of_forall fun q => by
    rw [abs_mul, abs_of_pos (pow_pos (r.positive q) m), pow_zero, inv_one, mul_one]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (r.positive q).le (r.small q))⟩

theorem nonneg_const (hf : PowerBounded r f P) : ∃ C, 0 ≤ C ∧
    ∀ᶠ q in atTop, |f q| ≤ C * (r.value q ^ P)⁻¹ := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|C|, abs_nonneg _, hC.mono fun q hq => hq.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (inv_pow_pos r q P).le

theorem mono (hf : PowerBounded r f P) (h : P ≤ Q) : PowerBounded r f Q := by
  obtain ⟨C, hC0, hC⟩ := hf.nonneg_const
  exact ⟨C, hC.mono fun q hq => hq.trans (mul_le_mul_of_nonneg_left (inv_pow_mono r q h) hC0)⟩

theorem of_le (hf : PowerBounded r f P) (h : ∀ᶠ q in atTop, |g q| ≤ |f q|) :
    PowerBounded r g P := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, (hC.and h).mono fun q hq => hq.2.trans hq.1⟩

theorem add (hf : PowerBounded r f P) (hg : PowerBounded r g P) :
    PowerBounded r (fun q => f q + g q) P := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, (hC.and hD).mono fun q hq => (abs_add_le _ _).trans (by linarith [hq.1, hq.2])⟩

theorem mul (hf : PowerBounded r f P) (hg : PowerBounded r g Q) :
    PowerBounded r (fun q => f q * g q) (P + Q) := by
  obtain ⟨C, hC0, hC⟩ := hf.nonneg_const
  obtain ⟨D, hD0, hD⟩ := hg.nonneg_const
  refine ⟨C * D, (hC.and hD).mono fun q hq => ?_⟩
  rw [abs_mul, pow_add, mul_inv]
  have h1 := inv_pow_pos r q P
  have h2 := inv_pow_pos r q Q
  calc |f q| * |g q| ≤ (C * (r.value q ^ P)⁻¹) * (D * (r.value q ^ Q)⁻¹) :=
        mul_le_mul hq.1 hq.2 (abs_nonneg _) (by positivity)
    _ = C * D * ((r.value q ^ P)⁻¹ * (r.value q ^ Q)⁻¹) := by ring

theorem pow (hf : PowerBounded r f P) (m : ℕ) :
    PowerBounded r (fun q => f q ^ m) (P * m) := by
  induction m with
  | zero => simpa using const r 1
  | succ m ih =>
    have := ih.mul hf
    simpa [pow_succ, Nat.mul_succ] using this

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℝ}
    (h : ∀ l ∈ s, PowerBounded r (F l) P) :
    PowerBounded r (fun q => ∑ l ∈ s, F l q) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const r 0).mono (Nat.zero_le P)
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
    simpa [Finset.sum_insert ha] using h1.add h2

theorem const_mul (hf : PowerBounded r f P) (c : ℝ) :
    PowerBounded r (fun q => c * f q) P := by
  simpa using (const r c).mul hf

/-- A positive power gap beats a power bound. -/
theorem tendsto_mul_pow (hf : PowerBounded r f P) {g : ℕ} (hg : P < g) :
    Tendsto (fun q => f q * r.value q ^ g) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := hf.nonneg_const
  have hr : Tendsto (fun q => C * r.value q ^ (g - P)) atTop (𝓝 0) := by
    have := (r.tends_zero.pow (g - P)).const_mul C
    rwa [zero_pow (by omega), mul_zero] at this
  refine squeeze_zero_norm' ?_ hr
  filter_upwards [hC] with q hq
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (r.positive q) g)]
  have hsplit : r.value q ^ g = r.value q ^ P * r.value q ^ (g - P) := by
    rw [← pow_add]; congr 1; omega
  have hpos := pow_pos (r.positive q) P
  calc |f q| * r.value q ^ g ≤ C * (r.value q ^ P)⁻¹ * r.value q ^ g :=
        mul_le_mul_of_nonneg_right hq (pow_pos (r.positive q) g).le
    _ = C * r.value q ^ (g - P) := by rw [hsplit]; field_simp

theorem eventually_mul_pow_le (hf : PowerBounded r f P) {g : ℕ} (hg : P < g) {M : ℝ}
    (hM : 0 < M) : ∀ᶠ q in atTop, f q * r.value q ^ g ≤ M :=
  ((hf.tendsto_mul_pow hg).eventually (gt_mem_nhds hM)).mono fun _ h => h.le

theorem eventually_mul_pow_lt (hf : PowerBounded r f P) {g : ℕ} (hg : P < g) {M : ℝ}
    (hM : 0 < M) : ∀ᶠ q in atTop, f q * r.value q ^ g < M :=
  (hf.tendsto_mul_pow hg).eventually (gt_mem_nhds hM)

end PowerBounded

end Hilbert16.EliminationNumerics

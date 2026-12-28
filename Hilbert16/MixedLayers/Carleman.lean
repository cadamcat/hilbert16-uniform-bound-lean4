import Hilbert16.MixedLayers.CarlemanBasic
import Hilbert16.MixedLayers.Pending.CarlemanMajorant
import Hilbert16.MixedLayers.Pending.CarlemanPowers
import Hilbert16.MixedLayers.Pending.CarlemanSystem
import Hilbert16.MixedLayers.Pending.CarlemanUnique
/-!
# Forest sums are the scalar solution

The summed forest values and the powers of the actual scalar solution solve the
same Carleman system with the same homogeneous terms and geometric bounds. The
difference vanishes by uniqueness, so the forests with one root slot sum to the
solution itself.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set MeasureTheory

theorem RateBound.mono {ι : Type} {arity : ι → ℕ} {rate : ι → ℝ → ℂ} {ℓ : ℝ → ℝ}
    {ρ ρ' : ℝ} (h : RateBound arity rate ℓ ρ') (hρ : 0 ≤ ρ) (hρρ' : ρ ≤ ρ') :
    RateBound arity rate ℓ ρ := by
  intro s hs
  obtain ⟨hsum, hle⟩ := h s hs
  have hpt : ∀ e, ‖rate e s‖ * ρ ^ arity e ≤ ‖rate e s‖ * ρ' ^ arity e := fun e =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρρ' _) (norm_nonneg _)
  have hsum' : Summable (fun e => ‖rate e s‖ * ρ ^ arity e) :=
    Summable.of_nonneg_of_le (fun e => by positivity) hpt hsum
  exact ⟨hsum', (Summable.tsum_le_tsum hpt hsum' hsum).trans hle⟩

theorem RateBound.summable_mul {ι : Type} {arity : ι → ℕ} {rate : ι → ℝ → ℂ} {ℓ : ℝ → ℝ}
    {ρ : ℝ} (h : RateBound arity rate ℓ ρ) (hρ : 0 ≤ ρ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (k : ℕ) (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ ρ ^ m) :
    Summable (fun e => rate e s * f (k + arity e)) := by
  obtain ⟨hsum, -⟩ := h s hs
  refine Summable.of_norm_bounded (hsum.mul_left (ρ ^ k)) (fun e => ?_)
  rw [norm_mul]
  calc ‖rate e s‖ * ‖f (k + arity e)‖ ≤ ‖rate e s‖ * (ρ ^ k * ρ ^ arity e) := by
        rw [← pow_add]; exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)
    _ = ρ ^ k * (‖rate e s‖ * ρ ^ arity e) := by ring

/-- The forests with one root slot sum to the actual scalar solution on `[0,1]`.
Source: `08-mixed.tex:306–325`. -/
theorem LatestEventValues.sum_one_eq {ι : Type} {arity : ι → ℕ} {inputs : Bool}
    {X : ℕ → Type} {D : LatestEventSplit ι arity inputs X} (V : LatestEventValues D)
    [Countable ι] [∀ k, Countable (X k)]
    {ℓ : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Icc 0 1)) {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hq : RateBound arity V.rate ℓ ρ')
    (hsmall : ‖V.start‖ + ∫ s in (0 : ℝ)..1, ℓ s ≤ ρ)
    (hsmall' : Real.exp 1 * ∫ s in (0 : ℝ)..1, ℓ s < ρ' - ρ)
    (y : ℝ → ℂ) (hy0 : y 0 = V.start) (hyb : ∀ t ∈ Icc (0 : ℝ) 1, ‖y t‖ ≤ ρ)
    (hyd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt y (-(V.damping : ℂ) * y t + ∑' e, V.rate e t * y t ^ arity e) t)
    (hcont : ContinuousOn (fun t => ∑' e, V.rate e t * y t ^ arity e) (Icc 0 1)) :
    ∀ t ∈ Icc (0 : ℝ) 1, V.sum 1 t = y t := by
  have hq' := hq.mono hρ.le hρρ'.le
  have hℓ0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ℓ s := fun s hs =>
    (tsum_nonneg fun e => by positivity).trans (hq' s hs).2
  have hΛ : ∀ t ∈ Icc (0 : ℝ) 1, ‖V.start‖ + ∫ s in (0 : ℝ)..t, ℓ s ≤ ρ := by
    intro t ht
    refine le_trans ?_ hsmall
    gcongr
    apply intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
      exact hℓ0 s ⟨hs.1.le, hs.2⟩
    · exact (hℓ.mono (Icc_subset_Icc le_rfl le_rfl)).intervalIntegrable_of_Icc zero_le_one
  have hsumb : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖V.sum k t‖ ≤ ρ ^ k := by
    intro k t ht
    obtain ⟨hs, hle⟩ := V.norm_sum_le hℓ hρ hq' hsmall k t ht
    have hZ0 : 0 ≤ ‖V.start‖ + ∫ s in (0 : ℝ)..t, ℓ s := by
      have : 0 ≤ ∫ s in (0 : ℝ)..t, ℓ s := intervalIntegral.integral_nonneg ht.1
        (fun s hs => hℓ0 s ⟨hs.1, hs.2.trans ht.2⟩)
      positivity
    calc ‖V.sum k t‖ ≤ ∑' F : X k, ‖V.value k F t‖ := norm_tsum_le_tsum_norm hs
      _ ≤ _ := hle
      _ ≤ ρ ^ k := pow_le_pow_left₀ hZ0 (hΛ t ht) k
  have hyb' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m, ‖y s ^ m‖ ≤ ρ ^ m := fun s hs m => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hyb s hs) m
  have hysum : ∀ t ∈ Icc (0 : ℝ) 1, Summable (fun e => V.rate e t * y t ^ arity e) := by
    intro t ht
    simpa using hq'.summable_mul hρ.le ht 0 (fun m => y t ^ m) (hyb' t ht)
  set Δ : ℕ → ℝ → ℂ := fun k t => V.sum k t - y t ^ k with hΔ
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, Δ 0 t = 0 := by
    intro t _
    simp only [hΔ, pow_zero, LatestEventValues.sum]
    rw [← Equiv.tsum_eq D.zero.symm]
    simp [V.value_zero]
  have hb : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖Δ k t‖ ≤ 2 * ρ ^ k := by
    intro k t ht
    calc ‖Δ k t‖ ≤ ‖V.sum k t‖ + ‖y t ^ k‖ := norm_sub_le _ _
      _ ≤ ρ ^ k + ρ ^ k := add_le_add (hsumb k t ht) (hyb' t ht k)
      _ = 2 * ρ ^ k := by ring
  have heq : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, Δ (k + 1) t =
      ∫ s in (0 : ℝ)..t, (Real.exp (-(((k : ℝ) + 1) * V.damping * (t - s))) : ℂ) *
        (((k : ℂ) + 1) * ∑' e, V.rate e s * Δ (k + arity e) s) := by
    intro k t ht
    obtain ⟨hiY, hY⟩ := V.sum_succ hℓ hρ hq' hsmall k t ht
    obtain ⟨hiy, hy⟩ := carleman_solution_pow arity V.rate V.damping y hyd hysum hcont k t ht
    simp only [hΔ]
    rw [hY, hy, hy0, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hiY hiy]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
    have h1 := hq'.summable_mul hρ.le hs' k (fun m => V.sum m s) (fun m => hsumb m s hs')
    have h2 := hq'.summable_mul hρ.le hs' k (fun m => y s ^ m) (hyb' s hs')
    simp only
    rw [← mul_sub, ← mul_sub, ← h1.tsum_sub h2]
    simp only [mul_sub]
  intro t ht
  have := carleman_difference_eq_zero arity V.rate V.damping_nonneg Δ hℓ hρ hρρ' hq hsmall'
    h0 hb heq 1 t ht
  simpa [hΔ, sub_eq_zero] using this

end Hilbert16.MixedLayers

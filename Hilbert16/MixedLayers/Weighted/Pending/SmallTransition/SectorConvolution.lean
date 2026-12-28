import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionCostValues
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionMultiplicity
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionOutsideProduct
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionResiduePolynomial
import Hilbert16.MixedLayers.Pending.PartialFractionCoeff
import Hilbert16.MixedLayers.Pending.PartialFractions
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SectorDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SectorPole
import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SectorPoleOff
/-!
# The residues of an exponential convolution in an annular sector
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex Hilbert16.Blueprint.Elimination

/-- The four side integrals of the sector boundary integral of `h` are interval integrable. -/
private abbrev sectorConv_SideIntegrable (h : ℂ → ℂ) (V : ℂ) (r₀ R θ₁ θ₂ : ℝ) : Prop :=
  IntervalIntegrable
      (fun x : ℝ => h (V + exp ((x : ℂ) + (θ₁ : ℂ) * I)) * exp ((x : ℂ) + (θ₁ : ℂ) * I))
      MeasureTheory.volume (Real.log r₀) (Real.log R) ∧
    IntervalIntegrable
      (fun x : ℝ => h (V + exp ((x : ℂ) + (θ₂ : ℂ) * I)) * exp ((x : ℂ) + (θ₂ : ℂ) * I))
      MeasureTheory.volume (Real.log r₀) (Real.log R) ∧
    IntervalIntegrable
      (fun y : ℝ => h (V + exp ((Real.log R : ℂ) + (y : ℂ) * I)) *
        exp ((Real.log R : ℂ) + (y : ℂ) * I))
      MeasureTheory.volume θ₁ θ₂ ∧
    IntervalIntegrable
      (fun y : ℝ => h (V + exp ((Real.log r₀ : ℂ) + (y : ℂ) * I)) *
        exp ((Real.log r₀ : ℂ) + (y : ℂ) * I))
      MeasureTheory.volume θ₁ θ₂

private theorem sectorConv_norm_exp_point (x y : ℝ) :
    ‖exp ((x : ℂ) + (y : ℂ) * I)‖ = Real.exp x := by
  rw [Complex.norm_exp]
  simp

private theorem sectorConv_norm_ofReal_mul_exp (ρ θ : ℝ) (hρ : 0 ≤ ρ) :
    ‖(ρ : ℂ) * exp ((θ : ℂ) * I)‖ = ρ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ]

/-- A point of the boundary of the sector is not a pole `-a` when `-a` lies in the open sector or
outside the closed sector. -/
private theorem sectorConv_ne_on_sides (V : ℂ) {r₀ R θ₁ θ₂ : ℝ} (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hθ : θ₁ < θ₂) (hθ₂ : θ₂ < θ₁ + 2 * Real.pi) (a : ℂ)
    (hpole : InSector V r₀ R θ₁ θ₂ (-a) ∨ OffSector V r₀ R θ₁ θ₂ (-a))
    {x y : ℝ} (hx : x ∈ Set.Icc (Real.log r₀) (Real.log R)) (hy : y ∈ Set.Icc θ₁ θ₂)
    (hb : x = Real.log r₀ ∨ x = Real.log R ∨ y = θ₁ ∨ y = θ₂) :
    V + exp ((x : ℂ) + (y : ℂ) * I) + a ≠ 0 := by
  intro h0
  have hneg : -a = V + exp ((x : ℂ) + (y : ℂ) * I) := by linear_combination -h0
  have hEx : exp ((x : ℂ) + (y : ℂ) * I) = ((Real.exp x : ℝ) : ℂ) * exp ((y : ℂ) * I) := by
    rw [Complex.exp_add, Complex.ofReal_exp]
  rcases hpole with ⟨ρ, hρ, θ, hθm, hρeq⟩ | hoff
  · have hE : exp ((x : ℂ) + (y : ℂ) * I) = (ρ : ℂ) * exp ((θ : ℂ) * I) :=
      add_left_cancel (hneg.symm.trans hρeq)
    have hρ0 : 0 < ρ := hr₀.trans hρ.1
    have hnorm : Real.exp x = ρ := by
      have h1 : ‖exp ((x : ℂ) + (y : ℂ) * I)‖ = ‖(ρ : ℂ) * exp ((θ : ℂ) * I)‖ := by rw [hE]
      rw [sectorConv_norm_exp_point, sectorConv_norm_ofReal_mul_exp ρ θ hρ0.le] at h1
      exact h1
    have hE2 : (ρ : ℂ) * exp ((y : ℂ) * I) = (ρ : ℂ) * exp ((θ : ℂ) * I) := by
      rw [← hE, hEx, hnorm]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ0.ne') hE2)
    have hyθ : (y : ℂ) = (θ : ℂ) + (n : ℂ) * (2 * Real.pi) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      linear_combination hn
    have hyreal : y = θ + n * (2 * Real.pi) := by exact_mod_cast hyθ
    have hn1 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos, hy.1, hy.2, hθm.1, hθm.2, hθ₂]
    have hn2 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos, hy.1, hy.2, hθm.1, hθm.2, hθ₂]
    have hn0 : n = 0 := by
      have h1 : n < 1 := by exact_mod_cast hn1
      have h2 : -1 < n := by exact_mod_cast hn2
      omega
    subst hn0
    have hyθ' : y = θ := by simpa using hyreal
    rcases hb with h | h | h | h
    · rw [h, Real.exp_log hr₀] at hnorm
      linarith [hρ.1]
    · rw [h, Real.exp_log (hr₀.trans hR)] at hnorm
      linarith [hρ.2]
    · linarith [hθm.1]
    · linarith [hθm.2]
  · apply hoff (Real.exp x) ⟨?_, ?_⟩ y ⟨hy.1, hy.2⟩ (hneg.trans (by rw [hEx]))
    · have h1 := Real.exp_le_exp.mpr hx.1
      rwa [Real.exp_log hr₀] at h1
    · have h1 := Real.exp_le_exp.mpr hx.2
      rwa [Real.exp_log (hr₀.trans hR)] at h1

private theorem sectorConv_offSector_not_inSector {V : ℂ} {r₀ R θ₁ θ₂ : ℝ} {z : ℂ}
    (hoff : OffSector V r₀ R θ₁ θ₂ z) : ¬ InSector V r₀ R θ₁ θ₂ z := by
  rintro ⟨ρ, hρ, θ, hθ, hz⟩
  exact hoff ρ ⟨hρ.1.le, hρ.2.le⟩ θ ⟨hθ.1.le, hθ.2.le⟩ hz

/-- A piece `c * (exp (z L) / (z + v) ^ k)` is continuous at each point off its pole. -/
private theorem sectorConv_piece_continuousAt (L v c : ℂ) (k : ℕ) (s : ℂ) (hs : s + v ≠ 0) :
    ContinuousAt (fun z : ℂ => c * (exp (z * L) * ((z + v) ^ k)⁻¹)) s := by
  refine continuousAt_const.mul (ContinuousAt.mul ?_ ?_)
  · fun_prop
  · exact ContinuousAt.inv₀ (by fun_prop) (pow_ne_zero k hs)

private theorem sectorConv_pathIntegrable (h : ℂ → ℂ) (V : ℂ) {p : ℝ → ℂ} (hp : Continuous p)
    {a b : ℝ} (hcont : ∀ t ∈ Set.uIcc a b, ContinuousAt h (V + exp (p t))) :
    IntervalIntegrable (fun t => h (V + exp (p t)) * exp (p t)) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have h1 : ContinuousAt (fun t => V + exp (p t)) t :=
    (continuous_const.add hp.cexp).continuousAt
  have h2 : ContinuousAt (fun t => exp (p t)) t := hp.cexp.continuousAt
  exact (ContinuousAt.comp (f := fun t => V + exp (p t)) (hcont t ht) h1).mul h2

private theorem sectorConv_sideIntegrable_of_continuousAt (h : ℂ → ℂ) (V : ℂ) (r₀ R θ₁ θ₂ : ℝ)
    (hr₀ : 0 < r₀) (hR : r₀ ≤ R) (hθ : θ₁ ≤ θ₂)
    (hcont : ∀ x y : ℝ, x ∈ Set.Icc (Real.log r₀) (Real.log R) → y ∈ Set.Icc θ₁ θ₂ →
      (x = Real.log r₀ ∨ x = Real.log R ∨ y = θ₁ ∨ y = θ₂) →
        ContinuousAt h (V + exp ((x : ℂ) + (y : ℂ) * I))) :
    sectorConv_SideIntegrable h V r₀ R θ₁ θ₂ := by
  have hlog : Real.log r₀ ≤ Real.log R := Real.log_le_log hr₀ hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply sectorConv_pathIntegrable h V (p := fun x : ℝ => (x : ℂ) + (θ₁ : ℂ) * I) (by fun_prop)
    intro t ht
    rw [Set.uIcc_of_le hlog] at ht
    exact hcont t θ₁ ht ⟨le_rfl, hθ⟩ (Or.inr (Or.inr (Or.inl rfl)))
  · apply sectorConv_pathIntegrable h V (p := fun x : ℝ => (x : ℂ) + (θ₂ : ℂ) * I) (by fun_prop)
    intro t ht
    rw [Set.uIcc_of_le hlog] at ht
    exact hcont t θ₂ ht ⟨hθ, le_rfl⟩ (Or.inr (Or.inr (Or.inr rfl)))
  · apply sectorConv_pathIntegrable h V
      (p := fun y : ℝ => ((Real.log R : ℝ) : ℂ) + (y : ℂ) * I) (by fun_prop)
    intro t ht
    rw [Set.uIcc_of_le hθ] at ht
    exact hcont (Real.log R) t ⟨hlog, le_rfl⟩ ht (Or.inr (Or.inl rfl))
  · apply sectorConv_pathIntegrable h V
      (p := fun y : ℝ => ((Real.log r₀ : ℝ) : ℂ) + (y : ℂ) * I) (by fun_prop)
    intro t ht
    rw [Set.uIcc_of_le hθ] at ht
    exact hcont (Real.log r₀) t ⟨le_rfl, hlog⟩ ht (Or.inl rfl)

private theorem sectorConv_sideIntegrable_finset_sum {ι : Type*} (s : Finset ι) (φ : ι → ℂ → ℂ)
    (V : ℂ) (r₀ R θ₁ θ₂ : ℝ) (hint : ∀ i ∈ s, sectorConv_SideIntegrable (φ i) V r₀ R θ₁ θ₂) :
    sectorConv_SideIntegrable (fun z => ∑ i ∈ s, φ i z) V r₀ R θ₁ θ₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Finset.sum_mul]
    rw [← Finset.sum_fn]
    exact IntervalIntegrable.sum s (fun i hi => (hint i hi).1)
  · simp only [Finset.sum_mul]
    rw [← Finset.sum_fn]
    exact IntervalIntegrable.sum s (fun i hi => (hint i hi).2.1)
  · simp only [Finset.sum_mul]
    rw [← Finset.sum_fn]
    exact IntervalIntegrable.sum s (fun i hi => (hint i hi).2.2.1)
  · simp only [Finset.sum_mul]
    rw [← Finset.sum_fn]
    exact IntervalIntegrable.sum s (fun i hi => (hint i hi).2.2.2)

private theorem sectorConv_sbi_finset_sum {ι : Type*} (s : Finset ι) (φ : ι → ℂ → ℂ) (V : ℂ)
    (r₀ R θ₁ θ₂ : ℝ) (hint : ∀ i ∈ s, sectorConv_SideIntegrable (φ i) V r₀ R θ₁ θ₂) :
    sectorBoundaryIntegral (fun z => ∑ i ∈ s, φ i z) V r₀ R θ₁ θ₂ =
      ∑ i ∈ s, sectorBoundaryIntegral (φ i) V r₀ R θ₁ θ₂ := by
  unfold sectorBoundaryIntegral
  dsimp only
  have e1 : (∫ x : ℝ in Real.log r₀..Real.log R,
      (∑ i ∈ s, φ i (V + exp ((x : ℂ) + (θ₁ : ℂ) * I))) * exp ((x : ℂ) + (θ₁ : ℂ) * I)) =
      ∑ i ∈ s, ∫ x : ℝ in Real.log r₀..Real.log R,
        φ i (V + exp ((x : ℂ) + (θ₁ : ℂ) * I)) * exp ((x : ℂ) + (θ₁ : ℂ) * I) := by
    simp only [Finset.sum_mul]
    exact intervalIntegral.integral_finsetSum (fun i hi => (hint i hi).1)
  have e2 : (∫ x : ℝ in Real.log r₀..Real.log R,
      (∑ i ∈ s, φ i (V + exp ((x : ℂ) + (θ₂ : ℂ) * I))) * exp ((x : ℂ) + (θ₂ : ℂ) * I)) =
      ∑ i ∈ s, ∫ x : ℝ in Real.log r₀..Real.log R,
        φ i (V + exp ((x : ℂ) + (θ₂ : ℂ) * I)) * exp ((x : ℂ) + (θ₂ : ℂ) * I) := by
    simp only [Finset.sum_mul]
    exact intervalIntegral.integral_finsetSum (fun i hi => (hint i hi).2.1)
  have e3 : (∫ y : ℝ in θ₁..θ₂,
      (∑ i ∈ s, φ i (V + exp ((Real.log R : ℂ) + (y : ℂ) * I))) *
        exp ((Real.log R : ℂ) + (y : ℂ) * I)) =
      ∑ i ∈ s, ∫ y : ℝ in θ₁..θ₂,
        φ i (V + exp ((Real.log R : ℂ) + (y : ℂ) * I)) * exp ((Real.log R : ℂ) + (y : ℂ) * I) := by
    simp only [Finset.sum_mul]
    exact intervalIntegral.integral_finsetSum (fun i hi => (hint i hi).2.2.1)
  have e4 : (∫ y : ℝ in θ₁..θ₂,
      (∑ i ∈ s, φ i (V + exp ((Real.log r₀ : ℂ) + (y : ℂ) * I))) *
        exp ((Real.log r₀ : ℂ) + (y : ℂ) * I)) =
      ∑ i ∈ s, ∫ y : ℝ in θ₁..θ₂,
        φ i (V + exp ((Real.log r₀ : ℂ) + (y : ℂ) * I)) * exp ((Real.log r₀ : ℂ) + (y : ℂ) * I) := by
    simp only [Finset.sum_mul]
    exact intervalIntegral.integral_finsetSum (fun i hi => (hint i hi).2.2.2)
  rw [e1, e2, e3, e4]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

private theorem sectorConv_sbi_const_mul (c : ℂ) (h : ℂ → ℂ) (V : ℂ) (r₀ R θ₁ θ₂ : ℝ) :
    sectorBoundaryIntegral (fun z => c * h z) V r₀ R θ₁ θ₂ =
      c * sectorBoundaryIntegral h V r₀ R θ₁ θ₂ := by
  unfold sectorBoundaryIntegral
  dsimp only
  simp only [mul_assoc, intervalIntegral.integral_const_mul]
  ring

private theorem sectorConv_sbi_congr (f h : ℂ → ℂ) (V : ℂ) {r₀ R θ₁ θ₂ : ℝ} (hr₀ : 0 < r₀)
    (hR : r₀ ≤ R) (hθ : θ₁ ≤ θ₂)
    (hfh : ∀ x y : ℝ, x ∈ Set.Icc (Real.log r₀) (Real.log R) → y ∈ Set.Icc θ₁ θ₂ →
      (x = Real.log r₀ ∨ x = Real.log R ∨ y = θ₁ ∨ y = θ₂) →
        f (V + exp ((x : ℂ) + (y : ℂ) * I)) = h (V + exp ((x : ℂ) + (y : ℂ) * I))) :
    sectorBoundaryIntegral f V r₀ R θ₁ θ₂ = sectorBoundaryIntegral h V r₀ R θ₁ θ₂ := by
  have hlog : Real.log r₀ ≤ Real.log R := Real.log_le_log hr₀ hR
  unfold sectorBoundaryIntegral
  have eA : (∫ x : ℝ in Real.log r₀..Real.log R,
      f (V + exp ((x : ℂ) + (θ₁ : ℂ) * I)) * exp ((x : ℂ) + (θ₁ : ℂ) * I)) =
      ∫ x : ℝ in Real.log r₀..Real.log R,
        h (V + exp ((x : ℂ) + (θ₁ : ℂ) * I)) * exp ((x : ℂ) + (θ₁ : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hlog] at hx
    exact congrArg (· * exp ((x : ℂ) + (θ₁ : ℂ) * I))
      (hfh x θ₁ hx ⟨le_rfl, hθ⟩ (Or.inr (Or.inr (Or.inl rfl))))
  have eB : (∫ x : ℝ in Real.log r₀..Real.log R,
      f (V + exp ((x : ℂ) + (θ₂ : ℂ) * I)) * exp ((x : ℂ) + (θ₂ : ℂ) * I)) =
      ∫ x : ℝ in Real.log r₀..Real.log R,
        h (V + exp ((x : ℂ) + (θ₂ : ℂ) * I)) * exp ((x : ℂ) + (θ₂ : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hlog] at hx
    exact congrArg (· * exp ((x : ℂ) + (θ₂ : ℂ) * I))
      (hfh x θ₂ hx ⟨hθ, le_rfl⟩ (Or.inr (Or.inr (Or.inr rfl))))
  have eC : (∫ y : ℝ in θ₁..θ₂,
      f (V + exp ((Real.log R : ℂ) + (y : ℂ) * I)) * exp ((Real.log R : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ in θ₁..θ₂,
        h (V + exp ((Real.log R : ℂ) + (y : ℂ) * I)) * exp ((Real.log R : ℂ) + (y : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hθ] at hy
    exact congrArg (· * exp ((Real.log R : ℂ) + (y : ℂ) * I))
      (hfh (Real.log R) y ⟨hlog, le_rfl⟩ hy (Or.inr (Or.inl rfl)))
  have eD : (∫ y : ℝ in θ₁..θ₂,
      f (V + exp ((Real.log r₀ : ℂ) + (y : ℂ) * I)) * exp ((Real.log r₀ : ℂ) + (y : ℂ) * I)) =
      ∫ y : ℝ in θ₁..θ₂,
        h (V + exp ((Real.log r₀ : ℂ) + (y : ℂ) * I)) * exp ((Real.log r₀ : ℂ) + (y : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hθ] at hy
    exact congrArg (· * exp ((Real.log r₀ : ℂ) + (y : ℂ) * I))
      (hfh (Real.log r₀) y ⟨le_rfl, hlog⟩ hy (Or.inl rfl))
  rw [eA, eB, eC, eD]

private theorem sectorConv_expand (r : ℕ) (a : Fin (r + 1) → ℂ) (c : ℂ → ℕ → ℂ)
    (hc : ∀ s : ℂ, (∀ j, s + a j ≠ 0) → ∏ j, (s + a j)⁻¹ = ∑ v ∈ convolutionCostValues a,
      ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v), c v k * ((s + v) ^ k)⁻¹)
    (L s : ℂ) (hs : ∀ j, s + a j ≠ 0) :
    exp (s * L) * ∏ j, (s + a j)⁻¹ = ∑ v ∈ convolutionCostValues a,
      ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
        c v k * (exp (s * L) * ((s + v) ^ k)⁻¹) := by
  rw [hc s hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem sectorConv_sum_Icc_one_eq_range {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : ℕ → α) : ∑ k ∈ Finset.Icc 1 m, f k = ∑ l ∈ Finset.range m, f (l + 1) := by
  classical
  apply Finset.sum_bij (fun k _ => k - 1)
  · intro k hk
    simp only [Finset.mem_range]
    have hk' := Finset.mem_Icc.mp hk
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    have hk₁' := (Finset.mem_Icc.mp hk₁).1
    have hk₂' := (Finset.mem_Icc.mp hk₂).1
    omega
  · intro l hl
    refine ⟨l + 1, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      have hl' := Finset.mem_range.mp hl
      omega
    · simp
  · intro k hk
    congr 1
    have hk' := Finset.mem_Icc.mp hk
    omega

private theorem sectorConv_residueCoeffSum (r : ℕ) (a : Fin (r + 1) → ℂ) (c : ℂ → ℕ → ℂ)
    (hc : ∀ s : ℂ, (∀ j, s + a j ≠ 0) → ∏ j, (s + a j)⁻¹ = ∑ v ∈ convolutionCostValues a,
      ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v), c v k * ((s + v) ^ k)⁻¹)
    (v : ℂ) (hv : v ∈ convolutionCostValues a) (L : ℂ) :
    ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
        c v k * (L ^ (k - 1) * exp (-v * L) / ((k - 1).factorial : ℂ)) =
      exp (-v * L) * convolutionResiduePolynomial a v L := by
  simp only [convolutionResiduePolynomial]
  rw [Finset.mul_sum, sectorConv_sum_Icc_one_eq_range]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l < convolutionMultiplicity a v := Finset.mem_range.mp hl
  have hk : l + 1 ∈ Finset.Icc 1 (convolutionMultiplicity a v) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [partialFraction_coeff_eq r a c hc v hv (l + 1) hk]
  have hsub : convolutionMultiplicity a v - (l + 1) = convolutionMultiplicity a v - 1 - l := by
    omega
  simp only [hsub, Nat.add_sub_cancel]
  ring

/- Proof sketch. Choose `c` by `exists_partialFractions r a`. On the boundary of the sector no `s + a j` vanishes
(each pole is in the open sector or off the closed one; a point of the boundary has angle `θ₁` or `θ₂` or radius `r₀` or
`R`, and `InSector` points have neither, using `Complex.exp_eq_exp_iff_exists_int` for the angle), so the integrand
equals `∑ v ∈ convolutionCostValues a, ∑ k ∈ Icc 1 (mult v), c v k * (exp (s L) * ((s + v) ^ k)⁻¹)` there. Each of the
four interval integrals in `sectorBoundaryIntegral` is linear over these finite sums (`intervalIntegral.integral_congr`
on the side, then `intervalIntegral.integral_finset_sum` and `integral_const_mul`; every summand is continuous on the
side, hence `IntervalIntegrable`). For `v = a j` use `sectorBoundaryIntegral_exp_mul_inv_pow_of_inSector` when
`InSector … (-v)` and `…_of_offSector` otherwise (`hpole j`). The surviving terms are
`2π I ∑_{v inside} ∑_k c v k L^(k-1) e^(-vL) / (k-1)!`; replace `c v k` by `partialFraction_coeff_eq` and reindex
`k = l + 1` (`Finset.sum_Icc_succ`-style shift, `m - (l + 1) = m - 1 - l`), exactly as in
`exponentialConvolution_separated` (`Hilbert16/MixedLayers/Pending/ConvolutionSeparated.lean`), to get
`exp (-v L) * convolutionResiduePolynomial a v L`. -/
open Classical in
/-- The sector boundary integral of `exp (s L) ∏ (s + a j)⁻¹` is `2π i` times the sum of the separated residue terms of
the costs whose poles `-v` lie in the open sector, provided every pole lies in the open sector or off the closed one. -/
theorem sectorBoundaryIntegral_convolution (r : ℕ) (a : Fin (r + 1) → ℂ) (L V : ℂ) {r₀ R θ₁ θ₂ : ℝ}
    (hr₀ : 0 < r₀) (hR : r₀ < R) (hθ : θ₁ < θ₂) (hθ₂ : θ₂ < θ₁ + 2 * Real.pi)
    (hpole : ∀ j, InSector V r₀ R θ₁ θ₂ (-a j) ∨ OffSector V r₀ R θ₁ θ₂ (-a j)) :
    sectorBoundaryIntegral (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) V r₀ R θ₁ θ₂ =
      2 * Real.pi * I * ∑ v ∈ (convolutionCostValues a).filter (fun v => InSector V r₀ R θ₁ θ₂ (-v)),
        exp (-v * L) * convolutionResiduePolynomial a v L := by
  obtain ⟨c, hc⟩ := exists_partialFractions r a
  have hsides : ∀ j : Fin (r + 1), ∀ x y : ℝ, x ∈ Set.Icc (Real.log r₀) (Real.log R) →
      y ∈ Set.Icc θ₁ θ₂ → (x = Real.log r₀ ∨ x = Real.log R ∨ y = θ₁ ∨ y = θ₂) →
        V + exp ((x : ℂ) + (y : ℂ) * I) + a j ≠ 0 :=
    fun j x y hx hy hb => sectorConv_ne_on_sides V hr₀ hR hθ hθ₂ (a j) (hpole j) hx hy hb
  have hsidesS : ∀ v ∈ convolutionCostValues a, ∀ x y : ℝ,
      x ∈ Set.Icc (Real.log r₀) (Real.log R) → y ∈ Set.Icc θ₁ θ₂ →
        (x = Real.log r₀ ∨ x = Real.log R ∨ y = θ₁ ∨ y = θ₂) →
          V + exp ((x : ℂ) + (y : ℂ) * I) + v ≠ 0 := by
    intro v hv x y hx hy hb
    obtain ⟨j, rfl⟩ : ∃ j, a j = v := by simpa [convolutionCostValues] using hv
    exact hsides j x y hx hy hb
  have hpiece : ∀ v ∈ convolutionCostValues a, ∀ k : ℕ,
      sectorConv_SideIntegrable (fun z => c v k * (exp (z * L) * ((z + v) ^ k)⁻¹))
        V r₀ R θ₁ θ₂ := by
    intro v hv k
    apply sectorConv_sideIntegrable_of_continuousAt _ V r₀ R θ₁ θ₂ hr₀ hR.le hθ.le
    intro x y hx hy hb
    exact sectorConv_piece_continuousAt L v (c v k) k _ (hsidesS v hv x y hx hy hb)
  have hint : ∀ v ∈ convolutionCostValues a, sectorConv_SideIntegrable
      (fun z => ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
        c v k * (exp (z * L) * ((z + v) ^ k)⁻¹)) V r₀ R θ₁ θ₂ := fun v hv =>
    sectorConv_sideIntegrable_finset_sum (Finset.Icc 1 (convolutionMultiplicity a v))
      (fun k z => c v k * (exp (z * L) * ((z + v) ^ k)⁻¹)) V r₀ R θ₁ θ₂
      (fun k _ => hpiece v hv k)
  have hstep1 : sectorBoundaryIntegral (fun s => exp (s * L) * ∏ j, (s + a j)⁻¹) V r₀ R θ₁ θ₂ =
      sectorBoundaryIntegral (fun z => ∑ v ∈ convolutionCostValues a,
        ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
          c v k * (exp (z * L) * ((z + v) ^ k)⁻¹)) V r₀ R θ₁ θ₂ :=
    sectorConv_sbi_congr _ _ V hr₀ hR.le hθ.le (fun x y hx hy hb =>
      sectorConv_expand r a c hc L _ (fun j => hsides j x y hx hy hb))
  have hterm : ∀ v ∈ convolutionCostValues a,
      sectorBoundaryIntegral (fun z => ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
          c v k * (exp (z * L) * ((z + v) ^ k)⁻¹)) V r₀ R θ₁ θ₂ =
        if InSector V r₀ R θ₁ θ₂ (-v) then
          2 * Real.pi * I * (exp (-v * L) * convolutionResiduePolynomial a v L) else 0 := by
    intro v hv
    rw [sectorConv_sbi_finset_sum (Finset.Icc 1 (convolutionMultiplicity a v))
      (fun k z => c v k * (exp (z * L) * ((z + v) ^ k)⁻¹)) V r₀ R θ₁ θ₂
      (fun k _ => hpiece v hv k)]
    obtain ⟨j, rfl⟩ : ∃ j, a j = v := by simpa [convolutionCostValues] using hv
    rcases hpole j with hin | hoff
    · rw [if_pos hin]
      have hk : ∀ k ∈ Finset.Icc 1 (convolutionMultiplicity a (a j)),
          sectorBoundaryIntegral (fun z => c (a j) k * (exp (z * L) * ((z + a j) ^ k)⁻¹))
              V r₀ R θ₁ θ₂ =
            c (a j) k * (2 * Real.pi * I * (L ^ (k - 1) * exp (-a j * L) /
              ((k - 1).factorial : ℂ))) := by
        intro k hk
        rw [sectorConv_sbi_const_mul, sectorBoundaryIntegral_exp_mul_inv_pow_of_inSector L (a j) V k
          (Finset.mem_Icc.mp hk).1 hr₀ hθ hθ₂ hin]
      rw [Finset.sum_congr rfl hk, ← sectorConv_residueCoeffSum r a c hc (a j) hv L,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    · rw [if_neg (sectorConv_offSector_not_inSector hoff)]
      apply Finset.sum_eq_zero
      intro k _
      rw [sectorConv_sbi_const_mul, sectorBoundaryIntegral_exp_mul_inv_pow_of_offSector L (a j) V k
        hr₀ hR.le hθ.le hoff, mul_zero]
  rw [hstep1, sectorConv_sbi_finset_sum (convolutionCostValues a)
      (fun v z => ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
        c v k * (exp (z * L) * ((z + v) ^ k)⁻¹)) V r₀ R θ₁ θ₂ hint,
    Finset.sum_congr rfl hterm, Finset.mul_sum, Finset.sum_filter]

end Hilbert16.MixedLayers

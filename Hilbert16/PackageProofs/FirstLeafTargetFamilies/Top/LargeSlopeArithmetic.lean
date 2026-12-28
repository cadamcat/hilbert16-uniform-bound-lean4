import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CentralWeightedOptimization
/-!
# Absorbing fixed growth in the large-slope exponential weight

Positive current and gap exponents make the weighted height dominate both
the fixed scale-growth coefficient and the additive constant. The resulting
bound has no multiplicative prefactor.
Source: 03-separation.tex:944–957,1396–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

/-- One common numerical threshold absorbs an additive constant and a
positive coefficient into a smaller exponential phase. -/
theorem leaf_exponential_phase_absorption (C₀ P c : ℝ)
    (hC₀ : 0 ≤ C₀) (hP : 0 < P) (hc : 0 < c) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ f g : ℝ, L ≤ f → 0 ≤ g →
      C₀ - P * Real.exp (f + c * g) ≤ -Real.exp (δ * (f + g)) := by
  let δ := min 1 c / 2
  have hδ : 0 < δ := div_pos (lt_min zero_lt_one hc) (by norm_num)
  have hδone : 2 * δ ≤ 1 := by dsimp only [δ]; linarith [min_le_left (1 : ℝ) c]
  have hδc : 2 * δ ≤ c := by dsimp only [δ]; linarith [min_le_right (1 : ℝ) c]
  let L := max 0 (max (Real.log (C₀ + 1) / δ) (Real.log (2 / P) / δ))
  refine ⟨δ, L, hδ, le_max_left _ _, ?_⟩
  intro f g hf hg
  have hf0 : 0 ≤ f := (le_max_left _ _).trans hf
  have hlog₀ : Real.log (C₀ + 1) ≤ δ * (f + g) := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hf)
    have h' := (div_le_iff₀ hδ).mp h
    nlinarith
  have hlogP : Real.log (2 / P) ≤ δ * (f + g) := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans hf)
    have h' := (div_le_iff₀ hδ).mp h
    nlinarith
  let e := Real.exp (δ * (f + g))
  have he₀ : C₀ + 1 ≤ e := by
    rw [← Real.exp_log (by linarith : 0 < C₀ + 1)]
    exact Real.exp_le_exp.mpr hlog₀
  have heP : 2 / P ≤ e := by
    rw [← Real.exp_log (div_pos (by norm_num) hP)]
    exact Real.exp_le_exp.mpr hlogP
  have hPe : 2 ≤ P * e := by nlinarith [(div_le_iff₀ hP).mp heP]
  have hphase : 2 * (δ * (f + g)) ≤ f + c * g := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hδone) hf0,
      mul_nonneg (sub_nonneg.mpr hδc) hg]
  have hee : e * e ≤ Real.exp (f + c * g) := by
    dsimp only [e]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpaid : 2 * e ≤ P * Real.exp (f + c * g) := by
    calc
      _ ≤ (P * e) * e := mul_le_mul_of_nonneg_right hPe (Real.exp_pos _).le
      _ = P * (e * e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hee hP.le
  change C₀ - P * Real.exp (f + c * g) ≤ -e
  linarith

/-- The actual large-slope weight pays the fixed growth term and then the
additive constant at thresholds independent of the member and target. -/
theorem leaf_large_weight_exponent (C₀ D K J precision c : ℝ)
    (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hK : 0 < K) (hJ : 0 < J)
    (hprecision : 0 < precision) (hc : 0 < c) :
    ∃ δ L U : ℝ, 0 < δ ∧ 0 ≤ L ∧ 0 ≤ U ∧
      ∀ f g x y : ℝ, L ≤ f → U ≤ g → Real.exp f / J ≤ x → y ≤ K * x →
        C₀ + D * y - (3 / 4 : ℝ) * (precision / 2 * Real.exp (c * g)) * x ≤
          -Real.exp (δ * (f + g)) := by
  let P := precision / (4 * J)
  have hP : 0 < P := div_pos hprecision (mul_pos (by norm_num) hJ)
  obtain ⟨δ, L, hδ, hL, hphase⟩ := leaf_exponential_phase_absorption C₀ P c hC₀ hP hc
  let q := precision / 2
  have hq : 0 < q := div_pos hprecision (by norm_num)
  let r := 4 * D * K / q + 1
  have hr : 0 < r := by dsimp only [r]; positivity
  let U := max 0 (Real.log r / c)
  refine ⟨δ, L, U, hδ, hL, le_max_left _ _, ?_⟩
  intro f g x y hf hg hx hy
  have hg0 : 0 ≤ g := (le_max_left _ _).trans hg
  have hexp : r ≤ Real.exp (c * g) := by
    rw [← Real.exp_log hr]
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hg)
    linarith
  let H := q * Real.exp (c * g)
  have hH : 0 < H := mul_pos hq (Real.exp_pos _)
  have hpay : 4 * D * K ≤ H := by
    have h : 4 * D * K / q ≤ Real.exp (c * g) := by dsimp only [r] at hexp; linarith
    have h' := (div_le_iff₀ hq).mp h
    dsimp only [H]
    nlinarith
  have hx0 : 0 ≤ x := (div_pos (Real.exp_pos _) hJ).le.trans hx
  have hDy : D * y ≤ H / 4 * x := by
    calc
      _ ≤ D * (K * x) := mul_le_mul_of_nonneg_left hy hD
      _ = (D * K) * x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hx0
  have hphaseX : P * Real.exp (f + c * g) ≤ H / 2 * x := by
    calc
      _ = H / 2 * (Real.exp f / J) := by
        dsimp only [P, H, q]
        rw [Real.exp_add]
        field_simp
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  have hlast := hphase f g hf hg0
  change C₀ + D * y - (3 / 4 : ℝ) * H * x ≤ _
  nlinarith

end Hilbert16.PackageProofs.FirstLeafTargetFamilies

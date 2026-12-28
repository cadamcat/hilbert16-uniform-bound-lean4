import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.OneRateLayers.Pending.CompactComplexExtension
/-! # Holomorphic extension preserving a regular direction on a compact set -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.ComplexExtension
open scoped Topology

/-- A real analytic scalar function with a nonvanishing directional
derivative on a compact set has a bounded holomorphic extension on one
common room where that derivative has a positive uniform lower bound.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–991. -/
theorem regular_complex_extension_near_compact {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) {f : (Fin n → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f U)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKne : K.Nonempty) (hKU : K ⊆ U)
    (e : Fin n → ℝ) (hregular : ∀ x ∈ K, fderiv ℝ f x e ≠ 0)
    (R : ℝ) (hbound : ∀ x ∈ K, |f x| < R) :
    ∃ (W : Set (Fin n → ℂ)) (V : (Fin n → ℂ) → ℂ) (d : ℝ),
      IsOpen W ∧ (∀ x ∈ K, realIntoComplex x ∈ W) ∧ AnalyticOnNhd ℂ V W ∧
      (∀ x : Fin n → ℝ, realIntoComplex x ∈ W → x ∈ U ∧ V (realIntoComplex x) = (f x : ℂ)) ∧
      0 < d ∧ (∀ x ∈ W, ‖V x‖ < R) ∧
      ∀ x ∈ W, d ≤ ‖fderiv ℂ V x (realIntoComplex e)‖ := by
  obtain ⟨W, V, hWo, hKW, hV, hreal⟩ :=
    Hilbert16.OneRateLayers.exists_complexExtension_near_compact hU hf hK hKU
  let E := realIntoComplex e
  let D : (Fin n → ℂ) → ℂ := fun x => fderiv ℂ V x E
  have hDc : ContinuousOn D W := hV.fderiv.continuousOn.clm_apply continuousOn_const
  have hrealD (x : Fin n → ℝ) (hx : x ∈ K) : D (realIntoComplex x) ≠ 0 := by
    have hpath : HasDerivAt (fun u : ℂ => realIntoComplex x + u • E) E 0 := by
      convert (hasDerivAt_const (0 : ℂ) (realIntoComplex x)).add
        ((hasDerivAt_id (0 : ℂ)).smul_const E) using 1 <;> first | rfl | simp only [zero_add, one_smul]
    have hVp : HasFDerivAt V (fderiv ℂ V (realIntoComplex x)) (realIntoComplex x + (0 : ℂ) • E) := by
      simpa only [zero_smul, add_zero] using (hV _ (hKW x hx)).differentiableAt.hasFDerivAt
    have hdV := (hVp.comp_hasDerivAt (0 : ℂ) hpath).comp_ofReal (z := (0 : ℝ))
    have heq : (fun u : ℝ => V (realIntoComplex x + (u : ℂ) • E)) =ᶠ[𝓝 0]
        (fun u : ℝ => (f (x + u • e) : ℂ)) := by
      have hc : ContinuousAt (fun u : ℝ => realIntoComplex x + (u : ℂ) • E) 0 := by fun_prop
      have hbase : realIntoComplex x + ((0 : ℝ) : ℂ) • E ∈ W := by simpa using hKW x hx
      filter_upwards [hc.eventually (hWo.mem_nhds hbase)] with u hu
      have hid : realIntoComplex (x + u • e) = realIntoComplex x + (u : ℂ) • E := by
        ext i
        simp [realIntoComplex, E, Complex.ofReal_add, Complex.ofReal_mul]
      rw [← hid] at hu ⊢
      exact (hreal _ hu).2
    have hdR : HasDerivAt (fun u : ℝ => f (x + u • e)) (fderiv ℝ f x e) 0 := by
      have hp : HasDerivAt (fun u : ℝ => x + u • e) e 0 := by
        convert (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const e) using 1 <;> first | rfl | simp only [zero_add, one_smul]
      have hfp : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by
        simpa only [zero_smul, add_zero] using (hf x (hKU hx)).differentiableAt.hasFDerivAt
      exact hfp.comp_hasDerivAt (0 : ℝ) hp
    have hdV' := hdV.congr_of_eventuallyEq heq.symm
    have hid := hdV'.unique hdR.ofReal_comp
    have hD : D (realIntoComplex x) = (fderiv ℝ f x e : ℂ) := by
      simpa [D] using hid
    rw [hD]
    exact Complex.ofReal_ne_zero.mpr (hregular x hx)
  let KC := realIntoComplex '' K
  have hRC : Continuous (realIntoComplex : (Fin n → ℝ) → (Fin n → ℂ)) := by
    exact continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hKC : IsCompact KC := hK.image hRC
  have hKCW : KC ⊆ W := by rintro _ ⟨x, hx, rfl⟩; exact hKW x hx
  obtain ⟨x₀, hx₀, hmin⟩ := hKC.exists_isMinOn (hKne.image realIntoComplex) ((hDc.mono hKCW).norm)
  let d := ‖D x₀‖ / 2
  have hd : 0 < d := by
    obtain ⟨x, hx, rfl⟩ := hx₀
    exact half_pos (norm_pos_iff.mpr (hrealD x hx))
  let O := (W ∩ V ⁻¹' {y | ‖y‖ < R}) ∩ D ⁻¹' {y | d < ‖y‖}
  have hO : IsOpen O :=
    (hDc.mono inter_subset_left).isOpen_inter_preimage
      (hV.continuousOn.isOpen_inter_preimage hWo (isOpen_lt continuous_norm continuous_const))
      (isOpen_lt continuous_const continuous_norm)
  have hKO : ∀ x ∈ K, realIntoComplex x ∈ O := by
    intro x hx
    refine ⟨⟨hKW x hx, ?_⟩, ?_⟩
    · change ‖V (realIntoComplex x)‖ < R
      rw [(hreal x (hKW x hx)).2, Complex.norm_real, Real.norm_eq_abs]
      exact hbound x hx
    · change d < ‖D (realIntoComplex x)‖
      have hm : ‖D x₀‖ ≤ ‖D (realIntoComplex x)‖ := hmin ⟨x, hx, rfl⟩
      dsimp [d] at hd ⊢
      linarith
  refine ⟨O, V, d, hO, hKO, hV.mono (inter_subset_left.trans inter_subset_left), ?_, hd,
    fun x hx => hx.1.2, ?_⟩
  · intro x hx
    exact hreal x hx.1.1
  · intro x hx
    exact hx.2.le

end Hilbert16.RawPackets

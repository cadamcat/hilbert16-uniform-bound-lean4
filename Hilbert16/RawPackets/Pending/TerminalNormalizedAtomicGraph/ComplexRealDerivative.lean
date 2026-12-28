import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ComplexRealDirection
/-! # Directional derivatives agree on the real locus of a holomorphic extension -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.ComplexExtension
open scoped Topology

/-- Equality on an open real locus identifies the actual directional
 derivative, including its value, at every admitted real point.
Source: 07-regular.tex:68–81. -/
theorem holomorphic_extension_direction {n : ℕ} {W : Set (Fin n → ℂ)}
    (hW : IsOpen W) {V : (Fin n → ℂ) → ℂ} (hV : AnalyticOnNhd ℂ V W)
    {O : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f O)
    (hreal : ∀ x : Fin n → ℝ, realIntoComplex x ∈ W →
      x ∈ O ∧ V (realIntoComplex x) = (f x : ℂ))
    (x e : Fin n → ℝ) (hx : realIntoComplex x ∈ W) :
    fderiv ℂ V (realIntoComplex x) (realIntoComplex e) = (fderiv ℝ f x e : ℂ) := by
  let E := realIntoComplex e
  have hp : HasDerivAt (fun u : ℂ => realIntoComplex x + u • E) E 0 := by
    convert (hasDerivAt_const (0 : ℂ) (realIntoComplex x)).add
      ((hasDerivAt_id (0 : ℂ)).smul_const E) using 1 <;>
      first | rfl | simp only [zero_add, one_smul]
  have hVp : HasFDerivAt V (fderiv ℂ V (realIntoComplex x))
      (realIntoComplex x + (0 : ℂ) • E) := by
    simpa only [zero_smul, add_zero] using (hV _ hx).differentiableAt.hasFDerivAt
  have hdV := (hVp.comp_hasDerivAt (0 : ℂ) hp).comp_ofReal (z := (0 : ℝ))
  have heq : (fun u : ℝ => V (realIntoComplex x + (u : ℂ) • E)) =ᶠ[𝓝 0]
      (fun u : ℝ => (f (x + u • e) : ℂ)) := by
    have hc : ContinuousAt (fun u : ℝ => realIntoComplex x + (u : ℂ) • E) 0 := by fun_prop
    have hbase : realIntoComplex x + ((0 : ℝ) : ℂ) • E ∈ W := by simpa using hx
    filter_upwards [hc.eventually (hW.mem_nhds hbase)] with u hu
    have hid : realIntoComplex (x + u • e) = realIntoComplex x + (u : ℂ) • E := by
      ext i
      simp [realIntoComplex, E, Complex.ofReal_add, Complex.ofReal_mul]
    rw [← hid] at hu ⊢
    exact (hreal _ hu).2
  have hdR : HasDerivAt (fun u : ℝ => f (x + u • e)) (fderiv ℝ f x e) 0 := by
    have hpR : HasDerivAt (fun u : ℝ => x + u • e) e 0 := by
      convert (hasDerivAt_const (0 : ℝ) x).add
        ((hasDerivAt_id (0 : ℝ)).smul_const e) using 1 <;>
        first | rfl | simp only [zero_add, one_smul]
    have hfp : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using (hf x (hreal x hx).1).differentiableAt.hasFDerivAt
    exact hfp.comp_hasDerivAt (0 : ℝ) hpR
  simpa only [zero_smul, add_zero] using
    (hdV.congr_of_eventuallyEq heq.symm).unique hdR.ofReal_comp

end Hilbert16.RawPackets

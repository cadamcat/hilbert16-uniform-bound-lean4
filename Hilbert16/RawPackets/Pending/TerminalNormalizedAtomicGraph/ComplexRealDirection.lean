import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularComplexExtension
/-! # Real directional derivatives of a holomorphic real extension -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.ComplexExtension
open scoped Topology

/-- A holomorphic function real on its real locus has real directional
derivatives in every real direction throughout that locus.
Source: 07-regular.tex:68–81. -/
theorem holomorphic_real_direction {n : ℕ} {W : Set (Fin n → ℂ)}
    (hW : IsOpen W) {V : (Fin n → ℂ) → ℂ} (hV : AnalyticOnNhd ℂ V W)
    (hreal : ∀ x : Fin n → ℝ, realIntoComplex x ∈ W → (V (realIntoComplex x)).im = 0)
    (x e : Fin n → ℝ) (hx : realIntoComplex x ∈ W) :
    (fderiv ℂ V (realIntoComplex x) (realIntoComplex e)).im = 0 := by
  let E := realIntoComplex e
  have hp : HasDerivAt (fun u : ℂ => realIntoComplex x + u • E) E 0 := by
    convert (hasDerivAt_const (0 : ℂ) (realIntoComplex x)).add
      ((hasDerivAt_id (0 : ℂ)).smul_const E) using 1 <;>
      first | rfl | simp only [zero_add, one_smul]
  have hVp : HasFDerivAt V (fderiv ℂ V (realIntoComplex x)) (realIntoComplex x + (0 : ℂ) • E) := by
    simpa only [zero_smul, add_zero] using (hV _ hx).differentiableAt.hasFDerivAt
  have hd := (hVp.comp_hasDerivAt (0 : ℂ) hp).comp_ofReal (z := (0 : ℝ))
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have heq : (fun u : ℝ => (V (realIntoComplex x + (u : ℂ) • E)).im) =ᶠ[𝓝 0]
      (fun _ : ℝ => 0) := by
    have hc : ContinuousAt (fun u : ℝ => realIntoComplex x + (u : ℂ) • E) 0 := by fun_prop
    have hbase : realIntoComplex x + ((0 : ℝ) : ℂ) • E ∈ W := by simpa using hx
    filter_upwards [hc.eventually (hW.mem_nhds hbase)] with u hu
    have hid : realIntoComplex (x + u • e) = realIntoComplex x + (u : ℂ) • E := by
      ext i
      simp [realIntoComplex, E, Complex.ofReal_add, Complex.ofReal_mul]
    rw [← hid] at hu ⊢
    exact hreal _ hu
  have hid := (him.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simpa only [ContinuousLinearMap.comp_apply, Complex.imCLM_apply, zero_smul, add_zero] using hid

end Hilbert16.RawPackets

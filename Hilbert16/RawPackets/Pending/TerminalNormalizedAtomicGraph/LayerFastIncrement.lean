import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerOriginalFieldBounds
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TwoEndpointIncrement
/-! # Integrated fast-time estimates for the original layer trajectory -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- The original trajectory has an integrated two-endpoint forcing bound
uniform in its clock, on every subinterval of the actual fast interval.
Source: 10-terminal.tex:973–1029. -/
theorem layer_original_fast_increment {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (r : ℝ) (hr : 0 < r) (hrS : r < S.base.stateBound)
    (state : ∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1,
      |K.solution x t - S.base.stateCenter| ≤ r) :
    ∃ B N : ℝ, 0 ≤ B ∧ 0 ≤ N ∧ ∀ x ∈ K.domain, ∀ A u : ℝ,
      0 ≤ A → A ≤ u → u ≤ (C.layout x).1 →
      |K.solution x (u / (C.layout x).1) - K.solution x (A / (C.layout x).1)| ≤
        (B / (C.layout x).1) * u + N * (Real.exp (-A) + Real.exp (u - (C.layout x).1)) := by
  obtain ⟨B, N, hB, hN, hb⟩ := layer_original_field_bounds C r hr hrS
  refine ⟨B, N, hB, hN, ?_⟩
  intro x hx A u hA hAu hu
  have hq : 0 < (C.layout x).1 := C.threshold_positive.trans ((C.admitted x).mp hx).1
  have htime (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (C.layout x).1) :
      s / (C.layout x).1 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hq.le, (div_le_one hq).mpr hs.2⟩
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (C.layout x).1) :
      HasDerivAt (fun t => K.solution x (t / (C.layout x).1))
        (K.field (x, s / (C.layout x).1, K.solution x (s / (C.layout x).1)) / (C.layout x).1) s := by
    simpa only [Function.comp_def, div_eq_mul_inv, one_mul, id_eq] using!
      (K.solution_derivative x hx _ (htime s hs)).comp s ((hasDerivAt_id s).div_const (C.layout x).1)
  have hf (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (C.layout x).1) :
      |K.field (x, s / (C.layout x).1, K.solution x (s / (C.layout x).1)) / (C.layout x).1| ≤
        B / (C.layout x).1 + N * (Real.exp (-s) + Real.exp (s - (C.layout x).1)) := by
    rw [abs_div, abs_of_pos hq]
    apply (div_le_iff₀ hq).mpr
    have h := hb x hx _ (htime s hs) (state x hx _ (htime s hs))
    have hleft : (C.layout x).1 * (s / (C.layout x).1) = s := by field_simp
    have hright : (C.layout x).1 * (1 - s / (C.layout x).1) = (C.layout x).1 - s := by
      field_simp
    rw [hleft, hright, neg_sub] at h
    convert h using 1 <;> field_simp <;> ring
  exact scalar_two_endpoint_increment (fun t => K.solution x (t / (C.layout x).1))
    (fun s => K.field (x, s / (C.layout x).1, K.solution x (s / (C.layout x).1)) / (C.layout x).1)
    B N (C.layout x).1 A u hB hN hq hA hAu hu hd hf

end Hilbert16.RawPackets

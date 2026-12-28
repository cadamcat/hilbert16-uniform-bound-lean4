import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedBroadRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowHolomorphic
import Hilbert16.TerminalModels.StableRealField
/-! # Original mixed states on fixed initial fast intervals -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

/-- Fast-time reconstruction is an identity of the original independent
flow wherever the new analytic flow is admitted.
Source: 10-terminal.tex:846–945,973–1029. -/
theorem mixed_damped_fast_flow_original_identity {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true) (D : ℝ) (hD : 0 ≤ D)
    (U : Set ((ℝ × Space (mixedDampedParameterCount S)) × ℝ))
    (Φ : ((ℝ × Space (mixedDampedParameterCount S)) × ℝ) × ℝ → ℝ)
    (initial : ∀ w ∈ U, Φ (w, 0) = w.2)
    (solution : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      (w.1, t, Φ (w, t)) ∈ mixedDampedFastDomain S D ∧
      HasDerivAt (fun s => Φ (w, s)) (mixedDampedFastField S D (w.1, t, Φ (w, t))) t)
    (x : Space a) (hx : x ∈ K.domain) (hDW : D ≤ (C.layout x).2.1)
    (hw : (((C.layout x).2.1⁻¹, mixedDampedSlowParameters C x), K.input x) ∈ U) :
    Φ ((((C.layout x).2.1⁻¹, mixedDampedSlowParameters C x), K.input x), 1) =
      K.solution x (D / (C.layout x).2.1) := by
  let W := (C.layout x).2.1
  let ξ := mixedDampedSlowParameters C x
  let v := K.input x
  let w : (ℝ × Space (mixedDampedParameterCount S)) × ℝ := ((W⁻¹, ξ), v)
  let z : ℝ → ℝ := fun t => K.solution x ((D / W) * t)
  have hW : 0 < W := ((C.admitted x).mp hx).2.1
  have hratio : 0 ≤ D / W ∧ D / W ≤ 1 :=
    ⟨div_nonneg hD hW.le, (div_le_one hW).mpr hDW⟩
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (D / W) * t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg hratio.1 ht.1
    · nlinarith [ht.1, ht.2, hratio.1, hratio.2]
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt z (mixedDampedFastField S D (w.1, t, z t)) t := by
    have hscale : HasDerivAt (fun s : ℝ => (D / W) * s) (D / W) t := by
      simpa using (hasDerivAt_id t).const_mul (D / W)
    have hderiv := (K.solution_derivative x hx _ (htime t ht)).comp t hscale
    have hfield := mixed_damped_original_broad_field C hdamp x hx ((D / W) * t)
      (z t) (K.solution_room x hx _ (htime t ht))
    convert hderiv using 1
    · rfl
    · change -D * z t + D * W⁻¹ * (mixedDampedSlowForcing S
        (complexify (stableSlowArgument ξ (D * W⁻¹ * t) (z t)))).re =
          K.field (x, (D / W) * t, z t) * (D / W)
      rw [show D * W⁻¹ * t = (D / W) * t by rw [div_eq_mul_inv], hfield]
      dsimp only [ξ, W]
      have hW0 : (C.layout x).2.1 ≠ 0 := hW.ne'
      field_simp [hW0]
      <;> ring
  have hz0 : z 0 = v := by
    simp only [z, mul_zero]
    exact K.solution_initial x hx
  have heq : EqOn (fun t => Φ (w, t)) z (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice (mixedDampedFastField_analytic S D) w.1)
    · exact HasDerivAt.continuousOn fun t ht => (solution w hw t ht).2
    · intro t ht
      exact (solution w hw t ht).1
    · intro t ht
      exact ((solution w hw t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt
    · exact HasDerivAt.continuousOn hz
    · intro t ht
      exact (hz t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · exact (initial w hw).trans hz0.symm
  simpa [z, w, W, ξ, v] using heq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)

end Hilbert16.RawPackets

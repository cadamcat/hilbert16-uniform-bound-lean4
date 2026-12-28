import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFastTimeFlow
import Hilbert16.TerminalModels.StableKernel
import Hilbert16.TerminalModels.StableRealField
/-! # Reconstruction of original stable states from fast-time flows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- The fast-time solution is the actual original solution at time `A/q`.
This identity holds on the original independent domain wherever the new
ordinary flow is admitted; it is not a physical-graph substitution.
Source: 10-terminal.tex:890–945,973–1029; 07-regular.tex:41–45. -/
theorem stableFastTimeFlow_original_identity {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (A : ℝ) (hA : 0 ≤ A)
    (U : Set ((ℝ × Space S.ordinaryDimension) × ℝ))
    (Φ : ((ℝ × Space S.ordinaryDimension) × ℝ) × ℝ → ℝ)
    (initial : ∀ w ∈ U, Φ (w, 0) = w.2)
    (solution : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      (w.1, t, Φ (w, t)) ∈ stableFastTimeDomain S A ∧
      HasDerivAt (fun s => Φ (w, s))
        (stableFastTimeField S A (w.1, t, Φ (w, t))) t)
    (x : Space a) (hx : x ∈ K.domain) (hAq : A ≤ (C.layout x).1)
    (hw : (((C.layout x).1⁻¹, (C.layout x).2.2), (C.layout x).2.1) ∈ U) :
    Φ ((((C.layout x).1⁻¹, (C.layout x).2.2), (C.layout x).2.1), 1) =
      K.solution x (A / (C.layout x).1) := by
  let q := (C.layout x).1
  let η := (C.layout x).2.2
  let v := (C.layout x).2.1
  let w : (ℝ × Space S.ordinaryDimension) × ℝ := ((q⁻¹, η), v)
  let z : ℝ → ℝ := fun t => K.solution x ((A / q) * t)
  have hq : 0 < q := C.threshold_positive.trans ((C.admitted x).mp hx).1
  have hratio : 0 ≤ A / q ∧ A / q ≤ 1 :=
    ⟨div_nonneg hA hq.le, (div_le_one hq).mpr hAq⟩
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (A / q) * t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg hratio.1 ht.1
    · nlinarith [ht.1, ht.2, hratio.1, hratio.2]
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt z (stableFastTimeField S A (w.1, t, z t)) t := by
    have hscale : HasDerivAt (fun s : ℝ => (A / q) * s) (A / q) t := by
      simpa using (hasDerivAt_id t).const_mul (A / q)
    have hd := (K.solution_derivative x hx _ (htime t ht)).comp t hscale
    have hfield : K.field (x, (A / q) * t, z t) =
        -q * z t + S.field.realValue (stableSlowArgument η ((A / q) * t) (z t)) := by
      simpa only [q, η, stableSlowArgument_nested] using C.field_identity x ((A / q) * t)
        (z t) (K.solution_room x hx _ (htime t ht)) hx
    convert hd using 1
    · rfl
    · change -A * z t + A * q⁻¹ * S.field.realValue
        (stableSlowArgument η (A * q⁻¹ * t) (z t)) = K.field (x, (A / q) * t, z t) * (A / q)
      rw [show A * q⁻¹ * t = (A / q) * t by rw [div_eq_mul_inv], hfield]
      field_simp [hq.ne']
      <;> ring
  have hz0 : z 0 = v := by
    simp only [z, mul_zero]
    exact (K.solution_initial x hx).trans (C.input_identity x hx)
  have heq : EqOn (fun t => Φ (w, t)) z (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice (stableFastTimeField_analytic S A) w.1)
    · exact HasDerivAt.continuousOn fun t ht => (solution w hw t ht).2
    · intro t ht
      exact (solution w hw t ht).1
    · intro t ht
      exact ((solution w hw t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt
    · exact HasDerivAt.continuousOn hz
    · intro t ht
      exact (hz t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · exact (initial w hw).trans hz0.symm
  simpa [z, w, q, η, v] using heq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)

/-- The original stable state after one fixed fast segment is an ordinary
analytic function of inverse damping, the input state and the original
ordinary parameters. At inverse damping zero it is the exact contracted
limiting input.
Source: 07-regular.tex:41–45,119–129; 10-terminal.tex:890–945,973–1029. -/
theorem stable_fixed_fast_time_endpoint {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (A : ℝ) (hA : 0 ≤ A)
    (v : ℝ) (η : Space S.ordinaryDimension) (hv : |v| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    ∃ (U : Set ((ℝ × Space S.ordinaryDimension) × ℝ))
      (f : ((ℝ × Space S.ordinaryDimension) × ℝ) → ℝ),
      IsOpen U ∧ ((0, η), v) ∈ U ∧ AnalyticOnNhd ℝ f U ∧
      f ((0, η), v) = v * Real.exp (-A) ∧
      ∀ x ∈ K.domain, A ≤ (C.layout x).1 →
        (((C.layout x).1⁻¹, (C.layout x).2.2), (C.layout x).2.1) ∈ U →
        f (((C.layout x).1⁻¹, (C.layout x).2.2), (C.layout x).2.1) =
          K.solution x (A / (C.layout x).1) := by
  obtain ⟨U, Φ, hopen, hcontains, hanalytic, hinitial, hode, href⟩ :=
    stable_fixed_fast_time_flow S A hA v η hv hη
  refine ⟨U, fun w => Φ (w, 1), hopen, hcontains, ?_, ?_, ?_⟩
  · intro w hw
    exact (hanalytic (w, 1) ⟨hw, by norm_num⟩).comp
      (f := fun y : (ℝ × Space S.ordinaryDimension) × ℝ => (y, (1 : ℝ)))
      (analyticAt_id.prod analyticAt_const)
  · simpa using href 1 (by norm_num)
  · exact fun x hx hAq hw => stableFastTimeFlow_original_identity C A hA U Φ hinitial hode x hx hAq hw

end Hilbert16.RawPackets

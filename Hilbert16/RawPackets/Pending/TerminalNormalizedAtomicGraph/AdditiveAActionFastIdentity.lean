import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionIndependent
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOrderedField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionRoom
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionStableKernel
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.ComplexActionTime
import Hilbert16.TerminalModels.StableRealField
/-! # The initial fast flow equals the original action trajectory -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

set_option maxHeartbeats 1000000 in
/-- The full old independent source domain also admits its slow complex
forcing, at the same state and with the same profile copies. -/
theorem additiveAActionSlowDomain_of_independent (S : AdditiveASpec)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M T s v : ℝ)
    (hx : (actionParameter η χ δ M T, s, fun _ => v) ∈ additiveAActionIndependentDomain S) :
    complexify (stableSlowArgument (slowActionParameter η χ δ M) s v) ∈
      slowComplexActionDomain (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
        (additiveAActionOrderedField S) := by
  let x := stableSlowArgument (slowActionParameter η χ δ M) s v
  have htime : slowRealActionArgument (additiveAActionReverse S) x ∈ boundedActionProfileDomain := by
    simpa only [x, mem_preimage, slowRealActionArgument_product, actionTimeArgument,
      actionControl_parameter, Matrix.cons_val_zero, Matrix.cons_val_one] using hx.1.1
  constructor
  · rw [mem_preimage, slowComplexActionArgument_real]
    exact complexActionProfileDomain_real _ htime
  · change additiveAActionFieldOrder (slowComplexSourceArgument (additiveAActionReverse S)
      (fun j => (S.slow.exponent j : ℝ)) (complexify x)) ∈ S.field.domain
    rw [slowComplexSourceArgument_real _ _ x htime, additiveAActionFieldOrder_complexify]
    unfold slowRealSourceArgument
    rw [additiveAActionFieldOrder_product]
    have hord : slowActionOrdinary (a := S.ordinaryDimension) (n := S.slow.count) x = η := by
      ext j
      simp [x, slowActionOrdinary, stableSlowArgument, slowActionParameter]
    have hv : slowActionState (a := S.ordinaryDimension) (n := S.slow.count) x = v := by
      simp [x, slowActionState, stableSlowArgument]
    rw [hord, hv, slowRealActionProfiles_product _ _ η χ δ M T s v]
    simpa only [mem_preimage, additiveAActionSourceDomain, Set.mem_setOf_eq, additiveAActionSourceArgument,
      actionProfileArgument, actionOrdinary_parameter] using hx.1.2

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

set_option maxHeartbeats 1000000 in
/-- On the full old independent domain the new fast trajectory is the actual
old state at action time A/T. The physical old time is its analytic action
inverse, rather than A/q. Source: 10-terminal.tex:333–347,890–945. -/
theorem additiveAActionFastFlow_original_identity
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (A : ℝ) (hA : 0 ≤ A)
    (U : Set ((ℝ × Space (S.ordinaryDimension + S.slow.count + 2)) × ℝ))
    (Φ : ((ℝ × Space (S.ordinaryDimension + S.slow.count + 2)) × ℝ) × ℝ → ℝ)
    (initial : ∀ w ∈ U, Φ (w, 0) = w.2)
    (solution : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      (w.1, t, Φ (w, t)) ∈ additiveAActionFastDomain S A ∧
      HasDerivAt (fun s => Φ (w, s))
        (additiveAActionFastField S A (w.1, t, Φ (w, t))) t)
    (x : Space a) (hx : x ∈ K.domain) (hAT : A ≤ additiveAActionLength C x)
    (hw : (((additiveAActionLength C x)⁻¹, additiveAActionSlowParameters C x),
      (C.layout x).2.2.2.2.1) ∈ U) :
    Φ ((((additiveAActionLength C x)⁻¹, additiveAActionSlowParameters C x),
      (C.layout x).2.2.2.2.1), 1) = additiveAActionState C x (A / additiveAActionLength C x) := by
  let T := additiveAActionLength C x
  let ξ := additiveAActionSlowParameters C x
  let v := (C.layout x).2.2.2.2.1
  let w := ((T⁻¹, ξ), v)
  let z : ℝ → ℝ := fun t => additiveAActionState C x ((A / T) * t)
  have hT : 0 < T := (additiveAAction_admitted C hx).2.2
  have hratio : 0 ≤ A / T ∧ A / T ≤ 1 :=
    ⟨div_nonneg hA hT.le, (div_le_one hT).mpr hAT⟩
  have htime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (A / T) * t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg hratio.1 ht.1
    · nlinarith [ht.1, ht.2, hratio.1, hratio.2]
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt z (additiveAActionFastField S A (w.1, t, z t)) t := by
    have hscale : HasDerivAt (fun s : ℝ => (A / T) * s) (A / T) t := by
      simpa using (hasDerivAt_id t).const_mul (A / T)
    have hd := (additiveAActionState_derivative C hx (htime t ht)).comp t hscale
    have hroom := additiveAActionSlowDomain_of_independent S _ _ _ _ _ _ _
      (additiveAActionIndependentDomain_original C working hx (htime t ht))
    have hold : (w.1, t, z t) ∈ additiveAActionFastDomain S A := by
      simpa only [additiveAActionFastDomain, Set.mem_setOf_eq, additiveAActionFastArgument,
        w, ξ, z, additiveAActionSlowParameters, div_eq_mul_inv] using hroom
    rw [additiveAActionFastField_real S A _ hold]
    have hf := additiveAActionIndependentField_forcing S (C.layout x).2.2.2.2.2
      (C.layout x).2.2.2.1 (C.layout x).2.2.1
      (T / (C.layout x).1) T ((A / T) * t) (z t)
    change HasDerivAt z ((-A * z t) + A * T⁻¹ * slowRealActionForcing _ _ _
      (stableSlowArgument ξ (A * T⁻¹ * t) (z t))) t
    convert hd using 1
    · rfl
    · change _ = additiveAActionIndependentField S
        (additiveAActionParameters C x, (A / T) * t, fun _ => z t) 0 * (A / T)
      rw [show additiveAActionParameters C x = actionParameter (C.layout x).2.2.2.2.2
        (C.layout x).2.2.2.1 (C.layout x).2.2.1 (T / (C.layout x).1) T from rfl, hf]
      dsimp only [ξ, additiveAActionSlowParameters]
      rw [show A * T⁻¹ * t = (A / T) * t by rw [div_eq_mul_inv]]
      field_simp [hT.ne']
      <;> ring
  have hz0 : z 0 = v := by
    simp only [z, mul_zero]
    exact (additiveAActionState_endpoints C hx).1.trans (C.input_identity x hx)
  have heq : EqOn (fun t => Φ (w, t)) z (Icc (0 : ℝ) 1) := by
    apply Hilbert16.Flows.eqOn_Icc_of_analytic_right
      (Hilbert16.Flows.analyticOnNhd_slice (additiveAActionFastField_analytic S A) w.1)
    · exact HasDerivAt.continuousOn fun t ht => (solution w hw t ht).2
    · exact fun t ht => (solution w hw t ht).1
    · exact fun t ht => ((solution w hw t (Ico_subset_Icc_self ht)).2).hasDerivWithinAt
    · exact HasDerivAt.continuousOn hz
    · exact fun t ht => (hz t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    · exact (initial w hw).trans hz0.symm
  simpa [z, w, T, ξ, v] using heq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)

end Hilbert16.RawPackets

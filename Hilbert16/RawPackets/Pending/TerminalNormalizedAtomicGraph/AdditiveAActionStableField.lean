import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOrderedField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionProfileLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionStableKernel
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.ComplexActionTime
import Hilbert16.TerminalModels.HolomorphicStableRoom
import Hilbert16.TerminalModels.StableRealField
/-! # A bounded holomorphic action field about the actual limiting slow tuple -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

theorem complexSlowArgument_real {p : ℕ} (η : Space p) (s v : ℝ) :
    complexSlowArgument (complexify η) (s : ℂ) (v : ℂ) = complexify (stableSlowArgument η s v) := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · fin_cases i <;> rfl
  · simp only [complexSlowArgument, stableSlowArgument, complexify, Fin.append_right]

structure AdditiveAActionStableField (S : AdditiveASpec)
    (center : Space (S.ordinaryDimension + S.slow.count + 2)) where
  field : BoundedAnalyticField (2 + (S.ordinaryDimension + S.slow.count + 2))
  value : field.value = slowComplexActionForcing (additiveAActionReverse S)
    (fun j => (S.slow.exponent j : ℝ)) (additiveAActionOrderedField S)
  source_domain : field.domain ⊆ slowComplexActionDomain (additiveAActionReverse S)
    (fun j => (S.slow.exponent j : ℝ)) (additiveAActionOrderedField S)
  radius : ℝ
  radius_positive : 0 < radius
  larger_room : ∀ (t v : ℂ) (ξ : ComplexSpace (S.ordinaryDimension + S.slow.count + 2)),
    (∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < radius) →
    ‖v‖ < radius → ‖ξ - complexify center‖ < radius → complexSlowArgument ξ t v ∈ field.domain

def AdditiveAActionStableField.spec {S : AdditiveASpec}
    {center : Space (S.ordinaryDimension + S.slow.count + 2)}
    (b : AdditiveAActionStableField S center) : StableSpec where
  ordinaryDimension := S.ordinaryDimension + S.slow.count + 2
  field := b.field
  stateRadius := b.radius
  stateRadius_positive := b.radius_positive
  parameterCenter := center
  parameterRadius := b.radius
  parameterRadius_positive := b.radius_positive
  timeSlack := b.radius
  timeSlack_positive := b.radius_positive
  larger_room := b.larger_room

theorem AdditiveAActionStableField.realValue {S : AdditiveASpec}
    {center : Space (S.ordinaryDimension + S.slow.count + 2)}
    (b : AdditiveAActionStableField S center)
    (x : Space (2 + (S.ordinaryDimension + S.slow.count + 2)))
    (hx : complexify x ∈ b.field.domain) :
    b.field.realValue x = slowRealActionForcing (additiveAActionReverse S)
      (fun j => (S.slow.exponent j : ℝ)) (additiveAActionOrderedField S) x := by
  change (b.field.value (complexify x)).re = _
  rw [b.value, slowComplexActionForcing_real _ _ _ x (b.source_domain hx), Complex.ofReal_re]

/-- This exact equality holds for every independent tuple in the new
source domain, before action-length or clock-ratio graph ties are used. -/
theorem AdditiveAActionStableField.normalized_field {S : AdditiveASpec}
    {center : Space (S.ordinaryDimension + S.slow.count + 2)}
    (b : AdditiveAActionStableField S center)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M T s v : ℝ)
    (hx : complexify (stableSlowArgument (slowActionParameter η χ δ M) s v) ∈ b.field.domain) :
    additiveAActionIndependentField S (actionParameter η χ δ M T, s, fun _ => v) 0 =
      -T * v + b.field.realValue (stableSlowArgument (slowActionParameter η χ δ M) s v) := by
  rw [additiveAActionIndependentField_forcing, b.realValue _ hx]

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

/-- The original spare profile margin admits the actual NONZERO limiting
profile tuple along the whole compact slow interval. Its holomorphic room
is fixed before any initial fast cut is chosen.
Source: 10-terminal.tex:333–347,530–555,973–1029. -/
theorem additiveA_action_stable_field_exists
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M : ℝ)
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (hslow : Tendsto (fun n => additiveAActionSlowParameters C (sequence n)) atTop
      (𝓝 (slowActionParameter η χ δ M))) :
    Nonempty (AdditiveAActionStableField S (slowActionParameter η χ δ M)) := by
  obtain ⟨ρ, _, hρS, hprofile⟩ := additiveAAction_limiting_profile_room C working
    sequence admitted η χ δ M hδ hM hslow
  have hbase (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      complexSlowArgument (complexify (slowActionParameter η χ δ M)) (s : ℂ) 0 ∈
        slowComplexActionDomain (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
          (additiveAActionOrderedField S) := by
    let x := stableSlowArgument (slowActionParameter η χ δ M) s 0
    have htime : slowRealActionArgument (additiveAActionReverse S) x ∈ boundedActionProfileDomain := by
      rw [slowRealActionArgument_product]
      exact boundedActionProfileDomain_physical δ M _ hδ hM (actionClock_mem _ hs)
    have hreal : complexSlowArgument (complexify (slowActionParameter η χ δ M)) (s : ℂ) 0 =
        complexify x := by simpa only [Complex.ofReal_zero] using complexSlowArgument_real (slowActionParameter η χ δ M) s 0
    rw [hreal]
    constructor
    · rw [mem_preimage, slowComplexActionArgument_real]
      exact complexActionProfileDomain_real _ htime
    · change slowComplexSourceArgument (additiveAActionReverse S)
        (fun j => (S.slow.exponent j : ℝ)) (complexify x) ∈ (additiveAActionOrderedField S).domain
      rw [slowComplexSourceArgument_real _ _ x htime]
      change additiveAActionFieldOrder (complexify (slowRealSourceArgument (additiveAActionReverse S)
        (fun j => (S.slow.exponent j : ℝ)) x)) ∈ S.field.domain
      rw [additiveAActionFieldOrder_complexify]
      unfold slowRealSourceArgument
      rw [additiveAActionFieldOrder_product]
      have hord : slowActionOrdinary (a := S.ordinaryDimension) (n := S.slow.count) x = η := by
        ext j
        simp [x, slowActionOrdinary, stableSlowArgument, slowActionParameter]
      have hv : slowActionState (a := S.ordinaryDimension) (n := S.slow.count) x = 0 := by
        simp [x, slowActionState, stableSlowArgument]
      rw [hord, hv, Hilbert16.TerminalAnnuli.complexify_append,
        Hilbert16.TerminalAnnuli.complexify_append]
      apply S.larger_room
      · rw [norm_complexify]
        exact (hprofile s hs).trans_lt hρS
      · change ‖(0 : ℂ)‖ < S.stateRadius
        simpa only [norm_zero] using S.stateRadius_positive
      · rwa [norm_complexify_sub]
  obtain ⟨b, r, hb, hsource, hr, hroom⟩ := holomorphic_stable_room
    (slowActionParameter η χ δ M)
    (slowComplexActionDomain (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
      (additiveAActionOrderedField S))
    (slowComplexActionDomain_open _ _ _) (slowComplexActionForcing (additiveAActionReverse S)
      (fun j => (S.slow.exponent j : ℝ)) (additiveAActionOrderedField S))
    (analyticOnNhd_slowComplexActionForcing _ _ _) (slowComplexActionForcing_real_values _ _ _) hbase
  exact ⟨⟨b, hb, hsource, r, hr, hroom⟩⟩

end Hilbert16.RawPackets

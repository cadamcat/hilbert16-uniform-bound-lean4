import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLimits
/-! # Canonical endpoint action sources about their actual limiting profiles -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

/-- An actual compact slow-profile curve strictly inside the original
analytic field constructs a bounded holomorphic action field. Its center
may have nonzero signed amplitudes; no zero baseline is substituted.
Source: 10-terminal.tex:333–347,973–1029. -/
theorem additiveAActionStableField_of_profile_room (S : AdditiveASpec)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M ρ : ℝ)
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (hρS : ρ < S.profileRadius)
    (hprofile : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖slowRealActionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
        (stableSlowArgument (slowActionParameter η χ δ M) s 0)‖ ≤ ρ) :
    Nonempty (AdditiveAActionStableField S (slowActionParameter η χ δ M)) := by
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

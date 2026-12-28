import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionProfileLimit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAmplitudeBounds
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointParameterBox
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionStableKernel
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableRealField
/-! # Joint actual endpoint limits before their source fields are chosen -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

/-- BOTH actual endpoint tuples have one common strict subsequence.
Their limiting coefficient, ordinary parameters and input keep strict
analytic room inherited from the original primitive.
Source: 10-terminal.tex:333–347,973–1029; 11-counting.tex:724–778. -/
theorem additiveAEndpoint_common_limits
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom) (A : ℝ) (hA : 8 ≤ A)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ p : Bool → AdditiveAEndpointTuple S,
      ∀ right : Bool, |(p right).1| < 1 / 4 ∧ 0 ≤ (p right).2.2.2.2 ∧
        ‖(p right).2.2.2.1 - S.parameterCenter‖ < S.parameterRadius ∧
        |(p right).2.2.1| < S.stateRadius ∧
        Tendsto (fun n => additiveAEndpointTuple C A right (sequence (σ n))) atTop (𝓝 (p right)) ∧
        Tendsto (fun n => additiveAEndpointTupleSlow (additiveAEndpointTuple C A right (sequence (σ n))))
          atTop (𝓝 (additiveAEndpointTupleSlow (p right))) ∧
        Tendsto (fun n => additiveAEndpointActionState C A right (sequence (σ n)) 0)
          atTop (𝓝 (p right).2.2.1) := by
  obtain ⟨ρ, r, _, _, hr, hrS, hb⟩ := additiveASegmentAction_working_room C working
  let box : Set (Bool → AdditiveAEndpointTuple S) :=
    Set.pi Set.univ (fun _ => additiveAEndpointParameterBox C A r)
  have compact : IsCompact box := isCompact_univ_pi fun _ => additiveAEndpointParameterBox_compact C A r
  have inside (n : ℕ) : (fun right => additiveAEndpointTuple C A right (sequence n)) ∈ box := by
    intro right _
    have hp := additiveAEndpoint_interval C A (by linarith only [hA]) right (admitted n)
    exact additiveAEndpointTuple_mem C A r hA right (admitted n)
      (hb _ (admitted n).1 _ _ hp.1 hp.2.1 hp.2.2 0 (by constructor <;> norm_num)).2
  obtain ⟨p, hp, σ, hσ, hlimit⟩ := compact.tendsto_subseq inside
  refine ⟨σ, hσ, p, ?_⟩
  intro right
  have pp := hp right (Set.mem_univ right)
  have ht := tendsto_pi_nhds.mp hlimit right
  have hδ := ht.fst_nhds
  have hχ := ht.snd_nhds.fst_nhds
  have hv := ht.snd_nhds.snd_nhds.fst_nhds
  have hη := ht.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have hM := ht.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have hηbound : ‖(p right).2.2.2.1 - S.parameterCenter‖ ≤ C.parameterSlack := by
    simpa only [mem_closedBall, dist_eq_norm] using pp.2.2.2.1
  refine ⟨(abs_le.mpr pp.1).trans_lt
    ((C.amplitude_small.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)),
    pp.2.2.2.2.1, hηbound.trans_lt C.parameterSlack_small,
    (abs_le.mpr pp.2.2.1).trans_lt hrS, ht, ?_, hv⟩
  exact slowActionParameter_tendsto hη hχ hδ hM

/-- The limiting NONZERO signed profile tuple has the original spare
profile margin on the whole compact slow interval. It is the limit of the
actual endpoint profiles, not a substituted zero-amplitude baseline.
Source: 10-terminal.tex:333–347,973–1029. -/
theorem additiveAEndpoint_limiting_profile_room
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom) (A : ℝ) (hA : 8 ≤ A)
    (right : Bool) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (p : AdditiveAEndpointTuple S) (hδ : |p.1| < 1 / 4) (hM : 0 ≤ p.2.2.2.2)
    (hslow : Tendsto (fun n => additiveAEndpointTupleSlow (additiveAEndpointTuple C A right (sequence n)))
      atTop (𝓝 (additiveAEndpointTupleSlow p))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ‖slowRealActionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
        (stableSlowArgument (additiveAEndpointTupleSlow p) s 0)‖ ≤ ρ := by
  obtain ⟨ρ, r, hρ, hρS, _, _, hb⟩ := additiveASegmentAction_working_room C working
  refine ⟨ρ, hρ, hρS, ?_⟩
  intro s hs
  have htime : slowRealActionArgument (additiveAActionReverse S)
      (stableSlowArgument (additiveAEndpointTupleSlow p) s 0) ∈ boundedActionProfileDomain := by
    rw [additiveAEndpointTupleSlow, slowRealActionArgument_product]
    exact boundedActionProfileDomain_physical _ _ _ hδ hM (actionClock_mem _ hs)
  have hlim := (slowRealActionProfiles_analytic (additiveAActionReverse S)
    (fun j => (S.slow.exponent j : ℝ)) _ htime).continuousAt.tendsto.comp
      (stableSlowArgument_parameter_tendsto hslow s 0)
  apply le_of_tendsto hlim.norm
  apply Eventually.of_forall
  intro n
  simp only [Function.comp_apply]
  rw [additiveAEndpointSlowProfiles_normalized C A right _ s 0]
  have hp := additiveAEndpoint_interval C A (by linarith only [hA]) right (admitted n)
  have hprofiles := additiveASegmentActionProfiles_normalized C (admitted n).1 _ _ hp.1 hp.2.1 hs
  dsimp only [additiveAEndpointActionParameters]
  rw [hprofiles 0, ← hprofiles (additiveAEndpointActionState C A right (sequence n) s)]
  exact (hb _ (admitted n).1 _ _ hp.1 hp.2.1 hp.2.2 s hs).1

end Hilbert16.RawPackets

import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOrderedField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionRoom
import Hilbert16.TerminalModels.BoundedActionField
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionStableKernel
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ComplexActionRealField
import Hilbert16.TerminalModels.StableRealField
/-! # The original spare profile radius at the actual limiting action tuple -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

theorem slowRealActionArgument_analytic {p s : ℕ} (reverse : Bool)
    (x : Space (2 + (p + s + 2))) :
    AnalyticAt ℝ (slowRealActionArgument (a := p) (n := s) reverse) x := by
  have hc (j : Fin 2) : AnalyticAt ℝ
      (fun w : Space (2 + (p + s + 2)) => slowActionControl w j) x :=
    (ContinuousLinearMap.proj ((j.natAdd (p + s)).natAdd 2) :
      Space (2 + (p + s + 2)) →L[ℝ] ℝ).analyticAt x
  have ht : AnalyticAt ℝ (slowActionTime (a := p) (n := s)) x :=
    (ContinuousLinearMap.proj ((0 : Fin 2).castAdd (p + s + 2)) :
      Space (2 + (p + s + 2)) →L[ℝ] ℝ).analyticAt x
  exact (hc 0 |>.prod (hc 1)).prod (by cases reverse; exact ht; exact analyticAt_const.sub ht)

theorem slowRealActionProfiles_analytic {p s : ℕ} (reverse : Bool) (r : Fin s → ℝ)
    (x : Space (2 + (p + s + 2)))
    (hx : slowRealActionArgument reverse x ∈ boundedActionProfileDomain) :
    AnalyticAt ℝ (slowRealActionProfiles reverse r) x := by
  apply AnalyticAt.pi
  intro j
  have ha : AnalyticAt ℝ (fun w : Space (2 + (p + s + 2)) => slowActionAmplitude w j) x :=
    (ContinuousLinearMap.proj (((j.natAdd p).castAdd 2).natAdd 2) :
      Space (2 + (p + s + 2)) →L[ℝ] ℝ).analyticAt x
  unfold slowRealActionProfiles
  split_ifs
  · exact ha.mul ((analyticOnNhd_boundedActionStartProfile (r j) _ hx.1).comp
      (slowRealActionArgument_analytic reverse x))
  · exact ha.mul ((analyticOnNhd_boundedActionEndProfile (r j) _ hx).comp
      (slowRealActionArgument_analytic reverse x))

theorem stableSlowArgument_parameter_tendsto {p : ℕ} {ξ : ℕ → Space p} {ξ₀ : Space p}
    (hξ : Tendsto ξ atTop (𝓝 ξ₀)) (s v : ℝ) :
    Tendsto (fun n => stableSlowArgument (ξ n) s v) atTop (𝓝 (stableSlowArgument ξ₀ s v)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · fin_cases i <;> exact tendsto_const_nhds
  · simpa only [stableSlowArgument, Fin.append_right] using tendsto_pi_nhds.mp hξ i

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveAActionSlowProfiles_original {x : Space a} (hx : x ∈ K.domain) (s z : ℝ) :
    slowRealActionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
      (stableSlowArgument (additiveAActionSlowParameters C x) s z) =
      slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
        (additiveAActionPoint C x s) (C.layout x).2.2.2.1 := by
  have hp := slowRealActionProfiles_product (additiveAActionReverse S)
    (fun j => (S.slow.exponent j : ℝ)) (C.layout x).2.2.2.2.2 (C.layout x).2.2.2.1
    (C.layout x).2.2.1 (additiveAActionLength C x / (C.layout x).1)
    (additiveAActionLength C x) s z
  exact hp.trans (additiveAActionProfiles_original C hx s z)

/-- A fixed original spare radius bounds every limiting profile along the
whole slow interval, including a nonzero limiting amplitude tuple. No
smallness at a zero-amplitude baseline is substituted for this actual limit.
Source: 10-terminal.tex:333–347,973–1029. -/
theorem additiveAAction_limiting_profile_room
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (η : Space S.ordinaryDimension) (χ : Space S.slow.count) (δ M : ℝ)
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M)
    (hslow : Tendsto (fun n => additiveAActionSlowParameters C (sequence n)) atTop
      (𝓝 (slowActionParameter η χ δ M))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < S.profileRadius ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ‖slowRealActionProfiles (additiveAActionReverse S) (fun j => (S.slow.exponent j : ℝ))
        (stableSlowArgument (slowActionParameter η χ δ M) s 0)‖ ≤ ρ := by
  obtain ⟨ρ, _, hρ, hρS, _, _, hb⟩ := additiveAAction_working_room C working
  refine ⟨ρ, hρ, hρS, ?_⟩
  intro s hs
  have htime : slowRealActionArgument (additiveAActionReverse S)
      (stableSlowArgument (slowActionParameter η χ δ M) s 0) ∈ boundedActionProfileDomain := by
    rw [slowRealActionArgument_product]
    exact boundedActionProfileDomain_physical δ M _ hδ hM (actionClock_mem _ hs)
  have hp := (slowRealActionProfiles_analytic (additiveAActionReverse S)
    (fun j => (S.slow.exponent j : ℝ)) _ htime).continuousAt.tendsto.comp
      (stableSlowArgument_parameter_tendsto hslow s 0)
  apply le_of_tendsto hp.norm
  apply Eventually.of_forall
  intro n
  simp only [Function.comp_apply]
  rw [additiveAActionSlowProfiles_original C (admitted n),
    ← additiveAActionProfiles_original C (admitted n) s (additiveAActionState C (sequence n) s)]
  exact (hb _ (admitted n) s hs).1

end Hilbert16.RawPackets

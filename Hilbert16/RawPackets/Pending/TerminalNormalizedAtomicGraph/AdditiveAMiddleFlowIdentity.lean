import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddlePhysicalEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSourceDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSourceField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalDecay
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalSegmentField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
/-! # Full original middle trajectories and exact source transfers -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAMiddleOutput (A : ℝ) (x : Space a) : ℝ :=
  additiveAPhysicalState C x (if S.sign = -1 then additiveAMiddlePhysicalOuter C A x
    else additiveMiddleInner A (C.layout x).1)

theorem additiveAMiddleState_initial (A : ℝ) (x : Space a) :
    additiveAMiddleState C A x 0 = additiveAMiddleInput C A x := by
  rcases S.sign_choice with h | h <;>
    simp [additiveAMiddleState, additiveAMiddlePoint, additiveASegmentPoint, additiveAMiddleInput, h]

theorem additiveAMiddleState_final (A : ℝ) (x : Space a) :
    additiveAMiddleState C A x 1 = additiveAMiddleOutput C A x := by
  rcases S.sign_choice with h | h <;>
    simp [additiveAMiddleState, additiveAMiddlePoint, additiveASegmentPoint, additiveAMiddleOutput, h]

variable {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))

/-- The whole canonical-source middle trajectory equals the original
physical trajectory on its entire middle interval, in both orientations.
Uniqueness uses the full explicit field, without a small normalized state
bound on the old curve. Source: 10-terminal.tex:890–945,973–1029. -/
theorem additiveA_middle_flow_identity {x : Space a} (hx : x ∈ K.domain) (A : ℝ) (hA : 1 < A)
    (hy : additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x) ∈ Q.room.kernel.domain) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      Q.room.kernel.solution (additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x)) t =
        additiveAMiddleState C A x t := by
  let y := additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x)
  let F := additiveAMiddleField C A x
  let O := additiveAMiddleFieldDomain C A x
  have hnew (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (Q.room.kernel.solution y) (F (t, Q.room.kernel.solution y t)) t := by
    exact (Q.room.kernel.solution_derivative y hy t ht).congr_deriv
      (additiveA_middle_source_field C Q hx A hA _ hy ht _ (Q.room.kernel.solution_room y hy t ht))
  have hdomain (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t, Q.room.kernel.solution y t) ∈ O :=
    additiveA_middle_source_domain C Q hx A hA _ hy ht _ (Q.room.certificate.trajectory_room y hy t ht)
  have hq := (additiveAAction_admitted C hx).1
  have hq' : 0 < additiveMiddleInner A (C.layout x).1 := mul_pos (zero_lt_one.trans hA) hq
  have hqq' : (C.layout x).1 < additiveMiddleInner A (C.layout x).1 := by
    dsimp only [additiveMiddleInner]
    nlinarith only [hq, hA]
  have hguard := additiveAMiddleArguments_clock_guard C Q A x (additiveAMiddleInput C A x) hy
  have hp := additiveAMiddlePhysicalOuter_spec C hx A hA (by linarith only [hguard, hq'])
  have hold (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (additiveAMiddleState C A x) (F (t, additiveAMiddleState C A x t)) t :=
    additiveA_original_segment_derivative C hx _ _ hqq'.le hp.1.le hp.2.1.le ht
  have hinit : Q.room.kernel.solution y 0 = additiveAMiddleState C A x 0 := by
    have hl : Q.room.certificate.layout y = additiveAMiddleTuple C A x (additiveAMiddleInput C A x) :=
      additiveAMiddleArguments_layout C Q A x _
    calc
      Q.room.kernel.solution y 0 = Q.room.kernel.input y := Q.room.kernel.solution_initial y hy
      _ = (Q.room.certificate.layout y).2.2.2.2.1 := Q.room.certificate.input_identity y hy
      _ = additiveAMiddleInput C A x := by rw [hl]; rfl
      _ = additiveAMiddleState C A x 0 := (additiveAMiddleState_initial C A x).symm
  exact Hilbert16.Flows.eqOn_Icc_of_analytic_right (additiveAMiddleField_analytic C hx A)
    (HasDerivAt.continuousOn hnew) hdomain
    (fun t ht => (hnew t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (HasDerivAt.continuousOn hold)
    (fun t ht => (hold t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hinit

/-- Exact endpoint transfer on every admitted old independent argument.
Source: 10-terminal.tex:890–945. -/
theorem additiveA_middle_transfer_identity {x : Space a} (hx : x ∈ K.domain) (A : ℝ) (hA : 1 < A)
    (hy : additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x) ∈ Q.room.kernel.domain) :
    Q.room.kernel.transfer (additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x)) =
      additiveAMiddleOutput C A x := by
  rw [Q.room.kernel.transfer_identity _ hy, additiveA_middle_flow_identity C Q hx A hA hy 1 (by norm_num)]
  exact additiveAMiddleState_final C A x

end Hilbert16.RawPackets

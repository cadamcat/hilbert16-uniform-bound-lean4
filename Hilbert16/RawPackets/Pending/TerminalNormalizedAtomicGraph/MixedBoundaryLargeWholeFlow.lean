import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.LocalAnalyticFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryActualNormalization
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedFieldTransport
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The same recentered source follows the whole original shifted middle path -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

namespace MixedBoundaryLargeSource

/-- The OLD whole trajectory solves the shifted middle generator before
any source-domain condition is imposed. Source: 10-terminal.tex:890–945. -/
theorem old_middle_derivative {x : Space a} (hx : x ∈ F.cutDomain)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => K.solution x (layerMiddleTime (F.shift x) u)-D.spec.stateCenter)
      (mixedFiniteField D.spec ((mixedEquiv _ _ _) (F.arguments x),t,
        K.solution x (layerMiddleTime (F.shift x) t)-D.spec.stateCenter)) t := by
  have hp := D.arguments_positive hx.1
  have hδ : F.shift x ∈ Icc (0 : ℝ) (1/2) :=
    ⟨(mixedReciprocalCut_bounds F.cut _ _ F.cut_positive.le hp.1 hp.2).1,hx.2.le⟩
  have hd := ((D.original_path hx.1 _ (layerMiddleTime_mem hδ ht)).1).comp t
    (layerMiddleTime_derivative (F.shift x) t)
  rw [F.arguments_layout hx.1,mixedFiniteMiddle_field]
  rw [show D.spec.stateCenter = S.stateCenter from rfl]
  convert hd using 1 <;> (try dsimp only [Function.comp_def]) <;> ring

theorem source_middle_derivative {x : Space a} (hnew : F.arguments x ∈ F.source.room.kernel.domain)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => F.source.room.kernel.solution (F.arguments x) u-D.spec.stateCenter)
      (mixedFiniteField D.spec ((mixedEquiv _ _ _) (F.arguments x),t,
        F.source.room.kernel.solution (F.arguments x) t-D.spec.stateCenter)) t := by
  have hd := mixedFiniteField_original_derivative (F.source.room.certificate F.source.undamped) _ hnew t ht
  change HasDerivAt (fun u => F.source.room.kernel.solution (F.arguments x) u-F.interior.center)
    (mixedFiniteField (mixedBoundaryLargeSpec D limit F.interior F.parameter_bound)
      ((mixedEquiv _ _ _) (F.arguments x),t,F.source.room.kernel.solution (F.arguments x) t-F.interior.center)) t at hd
  have he := mixedUndampedRecenteredField D.spec 0 D.zero_rates F.interior.center F.interior.center_room
    (C.layout limit).2.2.2.2.2 C.parameterSlack C.parameterSlack_small F.parameter_bound rfl
    ((mixedEquiv _ _ _) (F.arguments x)) t (F.source.room.kernel.solution (F.arguments x) t)
  rw [he] at hd
  convert hd.add_const (F.interior.center-D.spec.stateCenter) using 1
  funext u
  ring

/-- The source's broad analytic trajectory domain contains its entire
path; its input-state radius is used only for initial admission.
Source: 10-terminal.tex:973–1029. -/
theorem source_middle_domain {x : Space a} (hnew : F.arguments x ∈ F.source.room.kernel.domain)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((mixedEquiv _ _ _) (F.arguments x),t,
      F.source.room.kernel.solution (F.arguments x) t-D.spec.stateCenter) ∈ mixedFiniteDomain D.spec := by
  have hh := mixedFiniteField_original_domain (F.source.room.certificate F.source.undamped) _ hnew t _ ht
    ((F.source.room.certificate F.source.undamped).trajectory_room _ hnew t ht)
  change complexify (mixedFiniteArgument (mixedBoundaryLargeSpec D limit F.interior F.parameter_bound)
    ((mixedEquiv _ _ _) (F.arguments x),t,
      F.source.room.kernel.solution (F.arguments x) t-F.interior.center)) ∈ D.spec.field.domain at hh
  change complexify (mixedFiniteArgument D.spec ((mixedEquiv _ _ _) (F.arguments x),t,
    F.source.room.kernel.solution (F.arguments x) t-D.spec.stateCenter)) ∈ D.spec.field.domain
  rw [mixedUndampedRecenteredArgument D.spec 0 D.zero_rates F.interior.center F.interior.center_room
    (C.layout limit).2.2.2.2.2 C.parameterSlack C.parameterSlack_small F.parameter_bound] at hh
  exact hh

theorem middle_flow_identity {x : Space a} (hx : x ∈ F.commonDomain) :
    EqOn (F.source.room.kernel.solution (F.arguments x))
      (fun t => K.solution x (layerMiddleTime (F.shift x) t)) (Icc (0 : ℝ) 1) := by
  have hnewder := F.source_middle_derivative hx.2
  have holdder := F.old_middle_derivative hx.1
  have hinit : F.source.room.kernel.solution (F.arguments x) 0 = K.solution x (F.shift x) := by
    rw [F.source.room.kernel.solution_initial _ hx.2]
    have hi := (F.source.room.certificate F.source.undamped).input_identity _ hx.2
    change F.source.room.kernel.input (F.arguments x) = ((mixedEquiv _ _ _) (F.arguments x)).2.2.2.2.1 at hi
    rw [hi,F.arguments_layout hx.1.1]
    rfl
  have hinitcenter := congrArg (fun z => z-D.spec.stateCenter) hinit
  have heq := Hilbert16.Flows.eqOn_Icc_of_analytic_right
    (Hilbert16.Flows.analyticOnNhd_slice (mixedFiniteField_analytic D.spec)
      ((mixedEquiv _ _ _) (F.arguments x)))
    (HasDerivAt.continuousOn hnewder) (F.source_middle_domain hx.2)
    (fun t ht => (hnewder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (HasDerivAt.continuousOn holdder)
    (fun t ht => (holdder t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simpa only [layerMiddleTime,mul_zero,add_zero] using hinitcenter)
  intro t ht
  have h := heq ht
  dsimp only at h
  linarith only [h]

theorem middle_transfer_identity {x : Space a} (hx : x ∈ F.commonDomain) :
    F.source.room.kernel.transfer (F.arguments x) = K.solution x (1-F.shift x) := by
  have h := F.middle_flow_identity hx (by norm_num : (1 : ℝ) ∈ Icc 0 1)
  exact (F.source.room.kernel.transfer_identity _ hx.2).trans
    (by simpa only [(layerMiddleTime_endpoints _).2] using h)

def WholeMiddle : Prop :=
  IsOpen F.commonDomain ∧ AnalyticOnNhd ℝ F.arguments F.cutDomain ∧
    (∀ᶠ n in atTop, sequence (F.index n) ∈ F.commonDomain) ∧
    ∀ x ∈ F.commonDomain,
      EqOn (F.source.room.kernel.solution (F.arguments x))
        (fun t => K.solution x (layerMiddleTime (F.shift x) t)) (Icc (0 : ℝ) 1) ∧
      F.source.room.kernel.transfer (F.arguments x) = K.solution x (1-F.shift x)

/-- Original admission supplies the same source's entire middle flow
on one OPEN old independent domain containing the actual selected tail.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem whole_middle (admitted : ∀ n, sequence n ∈ K.domain) : F.WholeMiddle :=
  ⟨F.commonDomain_open,F.arguments_analytic,F.commonDomain_actual admitted,
    fun _ hx => ⟨F.middle_flow_identity hx,F.middle_transfer_identity hx⟩⟩

end MixedBoundaryLargeSource
end Hilbert16.RawPackets

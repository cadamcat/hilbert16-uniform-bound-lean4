import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFastTimeOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.StableExplicitFamilySources
import Hilbert16.TerminalAtlas.PrimaryClock.Pending.CompatibleRoom
import Hilbert16.TerminalAtlas.PrimaryClock.StableSourceData
import Hilbert16.TerminalModels.StableCoordinates
/-! # Actual source libraries and admitted residual stable arguments -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.TerminalModels Hilbert16.BoxKernels
open scoped Topology

/-- A numerical room and its own canonical library are fixed before the
fast cut length or any independent argument is chosen. -/
structure StableResidualSource {S : StableSpec} {η : Space S.ordinaryDimension}
    (b : StableResidualField S η) where
  room : StRoom b.spec
  library : RetestablePrimitiveLibrary (.stable b.spec room.certificate)
  sources : PrimitiveLibraryChartCohortSources library

/-- The residual field produces its actual compatible kernel and source
library, without a source or numerical compatibility premise.
Source: 07-regular.tex:41–45,205–219,305–332; 10-terminal.tex:973–1029. -/
theorem stable_residual_source_exists {S : StableSpec} {η : Space S.ordinaryDimension}
    (b : StableResidualField S η) : Nonempty (StableResidualSource b) := by
  obtain ⟨_, _, hfamily⟩ := stable_library_family_explicit_with_chartCohortSources
  obtain ⟨N, B, _, hlib⟩ := hfamily b.spec
  let M := Classical.choice (Hilbert16.TerminalAtlas.PrimaryClock.compatibleRoom_exists B)
  obtain ⟨L, hL⟩ := hlib _ M.room.kernel M.room.certificate M.compatible
  exact ⟨⟨M.room, L.library, hL⟩⟩

theorem stableResidualParameter_tendsto {p : ℕ} {η : ℕ → Space p} {δ : ℕ → ℝ}
    {η₀ : Space p} {δ₀ : ℝ} (hη : Tendsto η atTop (𝓝 η₀))
    (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n => stableResidualParameter (η n) (δ n)) atTop
      (𝓝 (stableResidualParameter η₀ δ₀)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [stableResidualParameter, Fin.append_left] using
      (tendsto_pi_nhds.mp hη i)
  · simpa only [stableResidualParameter, Fin.append_right] using hδ

def stableResidualArguments {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (A : ℝ) (x : Space a) :
    Space ((S.ordinaryDimension + 1) + 1 + 1) :=
  (stableLayout (S.ordinaryDimension + 1)).symm
    ((C.layout x).1 - A, K.solution x (A / (C.layout x).1),
      stableResidualParameter (C.layout x).2.2 (A / (C.layout x).1))

/-- A residual source is chosen first. One fixed fast segment then puts
the actual old state strictly inside that SAME source's input room. Its
independent time shift tends to zero and its new damping tends to infinity.
Source: 07-regular.tex:41–45,119–129; 10-terminal.tex:890–945,973–1029. -/
theorem stable_large_clock_residual_source {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (v : ℝ) (η : Space S.ordinaryDimension)
    (input_limit : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 v))
    (parameter_limit : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 η)) :
    ∃ (b : StableResidualField S η) (Q : StableResidualSource b) (A : ℝ), 0 < A ∧
      ∃ op : BoundedAnalyticOperation (S.ordinaryDimension + 1 + 1),
        (∀ x ∈ K.domain, A ≤ (C.layout x).1 →
          stableInverseClockArguments C x ∈ Metric.ball op.center op.radius →
          op.value (stableInverseClockArguments C x) = K.solution x (A / (C.layout x).1)) ∧
        Tendsto (fun n => stableInverseClockArguments C (sequence n)) atTop (𝓝 op.center) ∧
        Tendsto (fun n => (C.layout (sequence n)).1 - A) atTop atTop ∧
        Tendsto (fun n => stableResidualParameter (C.layout (sequence n)).2.2
          (A / (C.layout (sequence n)).1)) atTop (𝓝 (stableResidualParameter η 0)) ∧
        Tendsto (fun n => K.solution (sequence n) (A / (C.layout (sequence n)).1)) atTop
          (𝓝 (v * Real.exp (-A))) ∧
        |v * Real.exp (-A)| < Q.room.amp ∧
        ∀ᶠ n in atTop, stableResidualArguments C A (sequence n) ∈ Q.room.kernel.domain := by
  have hηle : ‖η - S.parameterCenter‖ ≤ C.parameterSlack :=
    le_of_tendsto (parameter_limit.sub_const _).norm
      (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.2.le)
  obtain ⟨b⟩ := stable_residual_field_exists S η (hηle.trans_lt C.parameterSlack_small)
  obtain ⟨Q⟩ := stable_residual_source_exists b
  obtain ⟨A, hA, op, _, hidentity, hargs, hstate, htail⟩ :=
    stable_large_clock_small_initial_state C sequence admitted large v η input_limit
      parameter_limit (Q.room.amp / 2) (half_pos Q.room.amp_pos)
  have hclock : Tendsto (fun n => (C.layout (sequence n)).1 - A) atTop atTop :=
    by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-A) large
  have hδ : Tendsto (fun n => A / (C.layout (sequence n)).1) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp large) :
        Tendsto (fun n => A * (C.layout (sequence n)).1⁻¹) atTop (𝓝 (A * 0)))
  have hparameter := stableResidualParameter_tendsto parameter_limit hδ
  have hsmall : |v * Real.exp (-A)| ≤ Q.room.amp / 2 :=
    le_of_tendsto hstate.abs (htail.mono fun _ hn => hn.2.2.le)
  refine ⟨b, Q, A, hA, op, hidentity, hargs, hclock, hparameter, hstate,
    hsmall.trans_lt (half_lt_self Q.room.amp_pos), ?_⟩
  have hp : Tendsto (fun n => ‖stableResidualParameter (C.layout (sequence n)).2.2
      (A / (C.layout (sequence n)).1) - stableResidualParameter η 0‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hparameter.sub_const (stableResidualParameter η 0)).norm
  filter_upwards [htail, hclock.eventually (eventually_gt_atTop Q.room.thr),
    hp.eventually (Iio_mem_nhds Q.room.slack_pos)] with n hn hq hparam
  change Q.room.thr < (stableLayout (S.ordinaryDimension + 1)
      (stableResidualArguments C A (sequence n))).1 ∧
    |(stableLayout (S.ordinaryDimension + 1) (stableResidualArguments C A (sequence n))).2.1| <
      Q.room.amp ∧
    ‖(stableLayout (S.ordinaryDimension + 1) (stableResidualArguments C A (sequence n))).2.2 -
      stableResidualParameter η 0‖ < Q.room.slack
  have hlayout : stableLayout (S.ordinaryDimension + 1) (stableResidualArguments C A (sequence n)) =
      ((C.layout (sequence n)).1 - A, K.solution (sequence n) (A / (C.layout (sequence n)).1),
        stableResidualParameter (C.layout (sequence n)).2.2 (A / (C.layout (sequence n)).1)) :=
    (stableLayout (S.ordinaryDimension + 1)).apply_symm_apply _
  rw [hlayout]
  exact ⟨hq, hn.2.2.trans (half_lt_self Q.room.amp_pos), hparam⟩

end Hilbert16.RawPackets

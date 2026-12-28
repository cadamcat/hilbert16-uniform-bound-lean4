import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # One actual normalized call with its same source and independent chamber -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}

structure MixedBoundaryFiniteCall (F : MixedBoundaryFiniteSource D limit) where
  cut : ℝ
  cut_positive : 0 < cut
  profile_margin : C.amplitude*Real.exp (-cut) < F.source.room.amp/2
  middle_states : ∀ᶠ n in atTop,
    let x := sequence (F.index n)
    let δ := F.shift cut x
    0 ≤ δ ∧ δ < 1/2 ∧
      ∀ t ∈ Icc δ (1-δ), |K.solution x t-F.interior.center| < F.source.room.inRad/2
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  inputLimit : ℝ
  input_margin : |inputLimit| ≤ F.source.room.inRad/2
  input_converges : Tendsto (fun n => K.solution (sequence (F.index (subsequence n)))
    (F.shift cut (sequence (F.index (subsequence n))))-F.interior.center) atTop (𝓝 inputLimit)
  admitted : ∀ᶠ n in atTop, F.arguments cut (sequence (F.index (subsequence n))) ∈ F.source.room.kernel.domain
  independent_room : Nonempty (LargeTerminalCallRoom F.source.call
    (fun n => F.arguments cut (sequence (F.index (subsequence n)))))

/-- A fixed source and later cut construct the actual input limit, full
independent clock chamber and ordinary ball on one common subsequence.
Every ordinary coefficient copy remains independent in the same source.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_boundary_finite_call_exists (F : MixedBoundaryFiniteSource D limit)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit))
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    Nonempty (MixedBoundaryFiniteCall F) := by
  obtain ⟨A,hA,hprofile,hstates⟩ := F.fixed_cut admitted large
  have hi : ∀ᶠ n in atTop, K.solution (sequence (F.index n))
      (F.shift A (sequence (F.index n)))-F.interior.center ∈
        Icc (-(F.source.room.inRad/2)) (F.source.room.inRad/2) := by
    filter_upwards [hstates] with n hn
    exact abs_le.mp (hn.2.2 _ ⟨le_rfl,by linarith only [hn.2.1]⟩).le
  obtain ⟨w,hw,σ,hσ,hinput⟩ := isCompact_Icc.tendsto_subseq' hi.frequently
  have hwbound : |w| ≤ F.source.room.inRad/2 := abs_le.mpr hw
  have hwsmall : |w| < F.source.room.inRad := hwbound.trans_lt (half_lt_self F.source.room.inRad_pos)
  have htuple : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 (C.layout limit).2.2) := by
    simpa only [Function.comp_def,PrimitiveCertificate.withoutClocks,ContinuousLinearEquiv.apply_symm_apply]
      using (C.layout.continuous.snd.snd.tendsto limit).comp converges
  have he := ((mixedPositiveAmplitudes_continuous D.spec.left).tendsto _).comp htuple.fst_nhds
  have hd := ((mixedPositiveAmplitudes_continuous D.spec.right).tendsto _).comp htuple.snd_nhds.fst_nhds
  have hel : Tendsto (fun n => layerProfiles F.normalization.left A 1
      (mixedPositiveAmplitudes D.spec.left (C.layout (sequence n)).2.2.1)) atTop
      (𝓝 (layerProfiles F.normalization.left A 1
        (mixedPositiveAmplitudes D.spec.left (C.layout limit).2.2.1))) := ((layerProfiles_cont F.normalization.left continuous_const continuous_const continuous_id).tendsto _).comp he
  have hdl : Tendsto (fun n => layerProfiles F.normalization.right A 1
      (mixedPositiveAmplitudes D.spec.right (C.layout (sequence n)).2.2.2.1)) atTop
      (𝓝 (layerProfiles F.normalization.right A 1
        (mixedPositiveAmplitudes D.spec.right (C.layout limit).2.2.2.1))) := ((layerProfiles_cont F.normalization.right continuous_const continuous_const continuous_id).tendsto _).comp hd
  have hbound (n : ℕ) := F.profiles_bound A hA.le (admitted n)
  have helt := (le_of_tendsto hel.norm (Eventually.of_forall fun n => (hbound n).1)).trans_lt
    (hprofile.trans (half_lt_self F.source.room.amp_pos))
  have hdlt := (le_of_tendsto hdl.norm (Eventually.of_forall fun n => (hbound n).2)).trans_lt
    (hprofile.trans (half_lt_self F.source.room.amp_pos))
  have hs := F.index_strictMono.tendsto_atTop.comp hσ.tendsto_atTop
  have hclock := ((layer_middle_clock_and_shift_limits _ (F.clock_large large) A).1).comp hσ.tendsto_atTop
  let η₀ := mixedIntegerParameter 0 (mixedBoundedWParameter D.spec F.second
    (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)
  have hparam : Tendsto (fun n => mixedIntegerParameter (F.shift A (sequence (F.index (σ n))))
      (D.parameters (sequence (F.index (σ n))))) atTop (𝓝 η₀) :=
    (F.parameter_limit large A).comp hσ.tendsto_atTop
  have hlayout (x : Space a) : (F.source.room.certificate F.source.positive).layout (F.arguments A x) =
      (F.clock x-2*A,
        layerProfiles F.normalization.left A 1 (mixedPositiveAmplitudes D.spec.left (C.layout x).2.2.1),
        layerProfiles F.normalization.right A 1 (mixedPositiveAmplitudes D.spec.right (C.layout x).2.2.2.1),
        K.solution x (F.shift A x)-F.interior.center,
        mixedIntegerParameter (F.shift A x) (D.parameters x)) :=
    (Hilbert16.TerminalAnnuli.layerEquiv _ _ _).apply_symm_apply _
  have hroom : Nonempty (LargeTerminalCallRoom F.source.call
      (fun n => F.arguments A (sequence (F.index (σ n))))) := by
    apply mixed_integer_independent_room F.source _
      (layerProfiles F.normalization.left A 1 (mixedPositiveAmplitudes D.spec.left (C.layout limit).2.2.1))
      (layerProfiles F.normalization.right A 1 (mixedPositiveAmplitudes D.spec.right (C.layout limit).2.2.2.1)) w
      ?_ ?_ ?_ ?_ ?_ helt hdlt (by change |w-0| < F.source.room.inRad; simpa only [sub_zero] using hwsmall)
    · simpa only [hlayout] using! hclock
    · simpa only [hlayout] using! hel.comp hs
    · simpa only [hlayout] using! hdl.comp hs
    · simpa only [hlayout] using! hinput
    · simpa only [hlayout] using! hparam
  refine ⟨⟨A,hA,hprofile,hstates,σ,hσ,w,hwbound,hinput,?_,hroom⟩⟩
  have hin := hinput.abs.eventually (Iio_mem_nhds hwsmall)
  have hp : Tendsto (fun n => ‖mixedIntegerParameter (F.shift A (sequence (F.index (σ n))))
      (D.parameters (sequence (F.index (σ n))))-η₀‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,norm_zero] using!
      (hparam.sub_const η₀).norm
  filter_upwards [hclock.eventually (eventually_gt_atTop F.source.room.thr),hin,
    hp.eventually (Iio_mem_nhds F.source.room.pSlack_pos)] with n hn hi hp
  apply ((F.source.room.certificate F.source.positive).admitted _).mpr
  change F.source.room.thr < ((F.source.room.certificate F.source.positive).layout _).1 ∧
    ‖((F.source.room.certificate F.source.positive).layout _).2.1‖ < F.source.room.amp ∧
    ‖((F.source.room.certificate F.source.positive).layout _).2.2.1‖ < F.source.room.amp ∧
    |((F.source.room.certificate F.source.positive).layout _).2.2.2.1-0| < F.source.room.inRad ∧
    ‖((F.source.room.certificate F.source.positive).layout _).2.2.2.2-
      (F.fieldRoom.integerSpec F.normalization).base.parameterCenter‖ < F.source.room.pSlack
  rw [hlayout]
  exact ⟨hn,(hbound _).1.trans_lt (hprofile.trans (half_lt_self F.source.room.amp_pos)),
    (hbound _).2.trans_lt (hprofile.trans (half_lt_self F.source.room.amp_pos)),by simpa only [Function.comp_def,sub_zero] using! hi,hp⟩

end Hilbert16.RawPackets

import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedOrdinaryBall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedStateSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalNonclockCompactness
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual middle ordinary limits inside one independent source room -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {limit : Space a}

def MixedDampedPreparedSource.MiddleOrdinaryRoom
    (V : MixedDampedPreparedSource C sequence limit) : Prop :=
  let ord : MixedPoint S → MixedPoint S := V.source.primitive.model.withoutClocks
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (ξ : MixedPoint S) (r : ℝ), 0 < r ∧
    Tendsto (fun n => ord
      (mixedDampedMiddleArguments (S := S) C V.cut (sequence (σ n)))) atTop (𝓝 ξ) ∧
    (∀ n, mixedReciprocalCut V.cut (C.layout (sequence (σ n))).1 (C.layout (sequence (σ n))).2.1 < 1/2 ∧
      mixedDampedMiddleArguments (S := S) C V.cut (sequence (σ n)) ∈ V.source.room.kernel.domain) ∧
    ∀ y : MixedPoint S, ‖ord y-ξ‖ < r →
      0 < ((mixedEquiv _ _ _) y).1 → 0 < ((mixedEquiv _ _ _) y).2.1 →
      y ∈ V.source.room.kernel.domain

/-- One subsequence of the actual admitted middle inputs has ordinary
limits strictly inside the SAME source's fixed room. Their entire
ordinary ball is admitted for both independent positive clocks. Clock
regimes and their auxiliary graph coordinates are retained separately.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_damped_actual_middle_ordinary_room (V : MixedDampedPreparedSource C sequence limit)
    (margins : MixedDampedCutStateMargins C V) (admitted : ∀ n, sequence n ∈ K.domain) :
    V.MiddleOrdinaryRoom := by
  let L := mixedEquiv S.left.count S.right.count S.ordinaryDimension
  let point : ℕ → MixedPoint S := fun n => mixedDampedMiddleArguments (S := S) C V.cut (sequence n)
  let ord : MixedPoint S → MixedPoint S := V.source.primitive.model.withoutClocks
  have ha := mixed_damped_middle_arguments_admitted C V.source.damped V margins admitted
  obtain ⟨N,hN⟩ := eventually_atTop.mp (margins.and ha)
  obtain ⟨B,hB,hmem⟩ := primitive_withoutClocks_compact V.source.primitive.model
  let B' : Set (MixedPoint S) := B
  have hB' : IsCompact B' := hB
  have hinside (n : ℕ) : ord (point (n+N)) ∈ B' :=
    hmem (point (n+N)) (hN (n+N) (by omega)).2
  obtain ⟨ξ,hξ,σ,hσ,hconv⟩ := hB'.tendsto_subseq hinside
  let τ := fun n => σ n+N
  have hτ : StrictMono τ := fun i j hij => Nat.add_lt_add_right (hσ hij) N
  have hc : Tendsto (fun n => ord (point (τ n))) atTop (𝓝 ξ) := hconv
  have htail (n : ℕ) := hN (τ n) (by dsimp only [τ]; omega)
  have htuple := (L.continuous.tendsto ξ).comp hc
  have herase (y : MixedPoint S) : L (ord y) = (0,0,(L y).2.2) := L.apply_symm_apply _
  have hpoint (n : ℕ) : L (point n) =
      (mixedReciprocalMiddleLength V.cut (C.layout (sequence n)).1 (C.layout (sequence n)).2.1,
        mixedReciprocalMiddleDamping V.cut (C.layout (sequence n)).1 (C.layout (sequence n)).2.1,
        mixedProfiles S.left (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
          (mixedReciprocalCut V.cut (C.layout (sequence n)).1 (C.layout (sequence n)).2.1) (C.layout (sequence n)).2.2.1,
        mixedProfiles S.right (C.layout (sequence n)).1 (C.layout (sequence n)).2.1
          (mixedReciprocalCut V.cut (C.layout (sequence n)).1 (C.layout (sequence n)).2.1) (C.layout (sequence n)).2.2.2.1,
        K.solution (sequence n) (mixedReciprocalCut V.cut (C.layout (sequence n)).1 (C.layout (sequence n)).2.1),
        (C.layout (sequence n)).2.2.2.2.2) := (mixedEquiv _ _ _).apply_symm_apply _
  simp_rw [Function.comp_def,herase,hpoint] at htuple
  have he : ‖(L ξ).2.2.1‖ ≤ V.source.room.amp/2 :=
    le_of_tendsto htuple.snd_nhds.snd_nhds.fst_nhds.norm
      (Eventually.of_forall fun n => (V.profiles _ (admitted (τ n))).1.le)
  have hd : ‖(L ξ).2.2.2.1‖ ≤ V.source.room.amp/2 :=
    le_of_tendsto htuple.snd_nhds.snd_nhds.snd_nhds.fst_nhds.norm
      (Eventually.of_forall fun n => (V.profiles _ (admitted (τ n))).2.le)
  have hv : |(L ξ).2.2.2.2.1-S.stateCenter| ≤ V.source.room.inRad/2 := by
    apply le_of_tendsto (htuple.snd_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds.sub_const S.stateCenter).abs
    apply Eventually.of_forall
    intro n
    simpa only [S.damped_center V.source.damped,sub_zero] using (htail n).1.2.1.le
  have hη : (L ξ).2.2.2.2.2 = (C.layout limit).2.2.2.2.2 :=
    tendsto_nhds_unique htuple.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds
      (V.parameter_converges.comp hτ.tendsto_atTop)
  have hp : ‖(L ξ).2.2.2.2.2-(C.layout limit).2.2.2.2.2‖ < V.source.room.pSlack := by
    rw [hη,sub_self,norm_zero]
    exact V.source.room.pSlack_pos
  obtain ⟨r,hr,hball⟩ := mixed_damped_independent_ordinary_ball V.source ξ
    (he.trans_lt (half_lt_self V.source.room.amp_pos))
    (hd.trans_lt (half_lt_self V.source.room.amp_pos))
    (hv.trans_lt (half_lt_self V.source.room.inRad_pos)) hp
  exact ⟨τ,hτ,ξ,r,hr,hc,fun n => ⟨(htail n).1.1,(htail n).2⟩,hball⟩

end Hilbert16.RawPackets

import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryRegimeSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliarySequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedClockConeLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOrdinaryBall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeCone
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalNonclockCompactness
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Compatible actual auxiliary and ordinary selections for undamped sources -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {r : ℝ} {rates : MixedUndampedSlopeData S r}

/-- The actual zero-slope auxiliary graph is chosen before any further
ordinary selection. Positive slopes retain their actual finite limit.
Source: 08-mixed.tex:41–65; 11-counting.tex:724–750. -/
theorem mixed_undamped_source_auxiliary (U : MixedUndampedPreparedSource C V limit r rates)
    (admitted : ∀ n, sequence n ∈ K.domain) :
    Nonempty (MixedAuxiliaryRegimeSelection C (sequence ∘ V.subsequence)) := by
  have had (n : ℕ) := admitted (V.subsequence n)
  rcases eq_or_lt_of_le rates.nonnegative with hz | hp
  · have hr : r = 0 := hz.symm
    have hratio := U.ratio_limit
    rw [hr] at hratio
    have positive (n : ℕ) : 0 < (C.layout (sequence (V.subsequence n))).1 ∧
        0 < (C.layout (sequence (V.subsequence n))).2.1 :=
      ⟨((C.admitted _).mp (had n)).1,((C.admitted _).mp (had n)).2.1⟩
    obtain ⟨Q⟩ := mixed_unbalanced_auxiliary_exists C (sequence ∘ V.subsequence) had true
      (by simpa [mixedAuxiliaryExpression_eval] using mixed_zero_ratio_reciprocal _ _ positive hratio)
    refine ⟨⟨Q.subsequence,Q.strictMono,true,Q.admitted,Or.inr
      ⟨Or.inl (hratio.comp Q.strictMono.tendsto_atTop),?_,Q.diverges⟩⟩⟩
    exact fun n => mixedAuxiliaryGraph_max_min C true _ (Q.ordered n)
  · exact ⟨⟨id,strictMono_id,false,had,Or.inl ⟨r,hp,U.ratio_limit⟩⟩⟩

/-- The auxiliary selection is fixed first. Compactness then selects
ordinary inputs strictly inside the identical source, with the same
center, cut and library. The original source object is never replaced.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_undamped_actual_middle_ordinary_room
    (U : MixedUndampedPreparedSource C V limit r rates)
    (Q : MixedAuxiliaryRegimeSelection C (sequence ∘ V.subsequence))
    (D : MixedUndampedSlopeCone U.source) (admitted : ∀ n, sequence n ∈ K.domain) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (ξ : MixedPoint S) (ε : ℝ), 0 < ε ∧
      Tendsto (fun n => U.source.primitive.model.withoutClocks
        (mixedUndampedMiddleArguments (S := S) C U.cut
          (sequence (V.subsequence (Q.subsequence (σ n)))))) atTop (𝓝 ξ) ∧
      (∀ n, mixedReciprocalCut U.cut
        (C.layout (sequence (V.subsequence (Q.subsequence (σ n))))).1
        (C.layout (sequence (V.subsequence (Q.subsequence (σ n))))).2.1 < 1/2 ∧
        mixedUndampedMiddleArguments (S := S) C U.cut
          (sequence (V.subsequence (Q.subsequence (σ n)))) ∈ U.source.room.kernel.domain) ∧
      ∀ y : MixedPoint S, ‖U.source.primitive.model.withoutClocks y-ξ‖ < ε →
        0 < ((mixedEquiv _ _ _) y).1 → 0 < ((mixedEquiv _ _ _) y).2.1 →
        D.lower < ((mixedEquiv _ _ _) y).2.1/((mixedEquiv _ _ _) y).1 →
        ((mixedEquiv _ _ _) y).2.1/((mixedEquiv _ _ _) y).1 < D.upper →
        y ∈ U.source.room.kernel.domain := by
  let L := mixedEquiv S.left.count S.right.count S.ordinaryDimension
  let x := fun n => sequence (V.subsequence (Q.subsequence n))
  let point := fun n => mixedUndampedMiddleArguments (S := S) C U.cut (x n)
  let ord : MixedPoint S → MixedPoint S := U.source.primitive.model.withoutClocks
  have hstates := Q.strictMono.tendsto_atTop.eventually U.middle_states
  have hprofiles := Q.strictMono.tendsto_atTop.eventually U.profiles
  have ha := Q.strictMono.tendsto_atTop.eventually (U.middle_admitted C admitted)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hstates.and (hprofiles.and ha))
  obtain ⟨B,hB,hmem⟩ := primitive_withoutClocks_compact U.source.primitive.model
  have hinside (n : ℕ) : ord (point (n+N)) ∈ B :=
    hmem (point (n+N)) (hN (n+N) (by omega)).2.2
  obtain ⟨ξ,hξ,σ,hσ,hconv⟩ := hB.tendsto_subseq hinside
  let τ := fun n => σ n+N
  have hτ : StrictMono τ := fun i j hij => Nat.add_lt_add_right (hσ hij) N
  have hc : Tendsto (fun n => ord (point (τ n))) atTop (𝓝 ξ) := hconv
  have htail (n : ℕ) := hN (τ n) (by dsimp only [τ]; omega)
  have htuple := (L.continuous.tendsto ξ).comp hc
  have herase (y : MixedPoint S) : L (ord y) = (0,0,(L y).2.2) := L.apply_symm_apply _
  have hpoint (n : ℕ) : L (point n) =
      (mixedReciprocalMiddleLength U.cut (C.layout (x n)).1 (C.layout (x n)).2.1,
        mixedReciprocalMiddleDamping U.cut (C.layout (x n)).1 (C.layout (x n)).2.1,
        mixedProfiles S.left (C.layout (x n)).1 (C.layout (x n)).2.1
          (mixedReciprocalCut U.cut (C.layout (x n)).1 (C.layout (x n)).2.1) (C.layout (x n)).2.2.1,
        mixedProfiles S.right (C.layout (x n)).1 (C.layout (x n)).2.1
          (mixedReciprocalCut U.cut (C.layout (x n)).1 (C.layout (x n)).2.1) (C.layout (x n)).2.2.2.1,
        K.solution (x n) (mixedReciprocalCut U.cut (C.layout (x n)).1 (C.layout (x n)).2.1),
        (C.layout (x n)).2.2.2.2.2) := L.apply_symm_apply _
  simp_rw [Function.comp_def,herase,hpoint] at htuple
  have he : ‖(L ξ).2.2.1‖ ≤ U.source.room.amp/2 :=
    le_of_tendsto htuple.snd_nhds.snd_nhds.fst_nhds.norm
      (Eventually.of_forall fun n => (htail n).2.1.1.le)
  have hd : ‖(L ξ).2.2.2.1‖ ≤ U.source.room.amp/2 :=
    le_of_tendsto htuple.snd_nhds.snd_nhds.snd_nhds.fst_nhds.norm
      (Eventually.of_forall fun n => (htail n).2.1.2.le)
  have hv : |(L ξ).2.2.2.2.1-V.center| ≤ U.source.room.inRad/2 := by
    apply le_of_tendsto (htuple.snd_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds.sub_const V.center).abs
    apply Eventually.of_forall
    intro n
    exact ((htail n).1.2.2 _ ⟨le_rfl,by linarith only [(htail n).1.2.1]⟩).le
  have hη : (L ξ).2.2.2.2.2 = (C.layout limit).2.2.2.2.2 :=
    tendsto_nhds_unique htuple.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds
      ((U.parameter_converges.comp Q.strictMono.tendsto_atTop).comp hτ.tendsto_atTop)
  have hp : ‖(L ξ).2.2.2.2.2-(C.layout limit).2.2.2.2.2‖ < U.source.room.pSlack := by
    rw [hη,sub_self,norm_zero]
    exact U.source.room.pSlack_pos
  obtain ⟨ε,hε,hball⟩ := mixed_undamped_independent_ordinary_ball U.source D ξ
    (he.trans_lt (half_lt_self U.source.room.amp_pos))
    (hd.trans_lt (half_lt_self U.source.room.amp_pos))
    (hv.trans_lt (half_lt_self U.source.room.inRad_pos)) hp
  exact ⟨τ,hτ,ξ,ε,hε,hc,fun n => ⟨(htail n).1.2.1,(htail n).2.2⟩,hball⟩

end Hilbert16.RawPackets

import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOrdinaryBall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeCone
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalNonclockCompactness
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Ordinary limits strictly inside the same divergent shifted source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

namespace MixedBoundaryLargeSource

/-- The normalized auxiliary graph is fixed before this ordinary
selection. Half-margins yield an independent ball inside the SAME source.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
theorem actual_ordinary_room (Q : MixedBoundaryLargeAuxiliary F)
    (cone : MixedUndampedSlopeCone F.source) (admitted : ∀ n, sequence n ∈ K.domain) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (ξ : MixedPoint D.spec) (ε : ℝ), 0 < ε ∧
      Tendsto (fun n => F.source.primitive.model.withoutClocks
        (F.arguments (sequence (F.index (Q.subsequence (σ n)))))) atTop (𝓝 ξ) ∧
      (∀ n, sequence (F.index (Q.subsequence (σ n))) ∈ F.commonDomain) ∧
      ∀ y : MixedPoint D.spec, ‖F.source.primitive.model.withoutClocks y-ξ‖ < ε →
        0 < ((mixedEquiv _ _ _) y).1 → 0 < ((mixedEquiv _ _ _) y).2.1 →
        cone.lower < ((mixedEquiv _ _ _) y).2.1/((mixedEquiv _ _ _) y).1 →
        ((mixedEquiv _ _ _) y).2.1/((mixedEquiv _ _ _) y).1 < cone.upper →
        y ∈ F.source.room.kernel.domain := by
  let L := mixedEquiv D.spec.left.count D.spec.right.count D.spec.ordinaryDimension
  let x := fun n => sequence (F.index (Q.subsequence n))
  let point := fun n => F.arguments (x n)
  let ord : MixedPoint D.spec → MixedPoint D.spec := F.source.primitive.model.withoutClocks
  have hstates := Q.strictMono.tendsto_atTop.eventually F.middle_states
  have hprofiles := Q.strictMono.tendsto_atTop.eventually F.profiles
  have ha := Q.strictMono.tendsto_atTop.eventually (F.commonDomain_actual admitted)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hstates.and (hprofiles.and ha))
  obtain ⟨B,hB,hmem⟩ := primitive_withoutClocks_compact F.source.primitive.model
  have hinside (n : ℕ) : ord (point (n+N)) ∈ B := hmem _ (hN (n+N) (by omega)).2.2.2
  obtain ⟨ξ,hξ,σ,hσ,hconv⟩ := hB.tendsto_subseq hinside
  let τ := fun n => σ n+N
  have hτ : StrictMono τ := fun i j hij => Nat.add_lt_add_right (hσ hij) N
  have hc : Tendsto (fun n => ord (point (τ n))) atTop (𝓝 ξ) := hconv
  have htail (n : ℕ) := hN (τ n) (by dsimp only [τ]; omega)
  have htuple := (L.continuous.tendsto ξ).comp hc
  have herase (y : MixedPoint D.spec) : L (ord y) = (0,0,(L y).2.2) := L.apply_symm_apply _
  have hpoint (n : ℕ) : L (point n) =
      (mixedReciprocalMiddleLength F.cut (D.arguments (x n)).1 (D.arguments (x n)).2.1,
        mixedReciprocalMiddleDamping F.cut (D.arguments (x n)).1 (D.arguments (x n)).2.1,
        mixedProfiles D.spec.left (D.arguments (x n)).1 (D.arguments (x n)).2.1
          (F.shift (x n)) (D.arguments (x n)).2.2.1,
        mixedProfiles D.spec.right (D.arguments (x n)).1 (D.arguments (x n)).2.1
          (F.shift (x n)) (D.arguments (x n)).2.2.2.1,
        K.solution (x n) (F.shift (x n)),(D.arguments (x n)).2.2.2.2.2) := L.apply_symm_apply _
  simp_rw [Function.comp_def,herase,hpoint] at htuple
  have he : ‖(L ξ).2.2.1‖ ≤ F.source.room.amp/2 :=
    le_of_tendsto htuple.snd_nhds.snd_nhds.fst_nhds.norm
      (Eventually.of_forall fun n => (htail n).2.1.1.le)
  have hd : ‖(L ξ).2.2.2.1‖ ≤ F.source.room.amp/2 :=
    le_of_tendsto htuple.snd_nhds.snd_nhds.snd_nhds.fst_nhds.norm
      (Eventually.of_forall fun n => (htail n).2.1.2.le)
  have hv : |(L ξ).2.2.2.2.1-F.interior.center| ≤ F.source.room.inRad/2 := by
    apply le_of_tendsto (htuple.snd_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds.sub_const F.interior.center).abs
    apply Eventually.of_forall
    intro n
    exact ((htail n).1.2.2 _ ⟨le_rfl,by linarith only [(htail n).1.2.1]⟩).le
  have hη : (L ξ).2.2.2.2.2 = (C.layout limit).2.2.2.2.2 :=
    tendsto_nhds_unique htuple.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds
      ((F.parameter_converges.comp Q.strictMono.tendsto_atTop).comp hτ.tendsto_atTop)
  let η : Space D.spec.ordinaryDimension := fun j => (C.layout limit).2.2.2.2.2 j
  have hη' : (L ξ).2.2.2.2.2 = η := hη
  have hp : ‖(L ξ).2.2.2.2.2-η‖ < F.source.room.pSlack := by
    rw [hη',sub_self,norm_zero]; exact F.source.room.pSlack_pos
  obtain ⟨ε,hε,hball⟩ := mixed_undamped_independent_ordinary_ball F.source cone ξ
    (he.trans_lt (half_lt_self F.source.room.amp_pos))
    (hd.trans_lt (half_lt_self F.source.room.amp_pos))
    (hv.trans_lt (half_lt_self F.source.room.inRad_pos)) hp
  exact ⟨τ,hτ,ξ,ε,hε,hc,fun n => (htail n).2.2,hball⟩

end MixedBoundaryLargeSource
end Hilbert16.RawPackets

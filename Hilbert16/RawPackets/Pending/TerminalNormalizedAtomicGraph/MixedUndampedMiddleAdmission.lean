import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The actual middle tuple is admitted by the same undamped source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

def mixedUndampedMiddleArguments {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (A : ℝ) (x : Space a) : MixedPoint S :=
  (mixedEquiv _ _ _).symm
    (mixedReciprocalMiddleLength A (C.layout x).1 (C.layout x).2.1,
      mixedReciprocalMiddleDamping A (C.layout x).1 (C.layout x).2.1,
      mixedProfiles S.left (C.layout x).1 (C.layout x).2.1
        (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) (C.layout x).2.2.1,
      mixedProfiles S.right (C.layout x).1 (C.layout x).2.1
        (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1) (C.layout x).2.2.2.1,
      K.solution x (mixedReciprocalCut A (C.layout x).1 (C.layout x).2.1),
      (C.layout x).2.2.2.2.2)

theorem MixedUndampedMiddleSource.admitted_arguments {S : MixedSpec}
    (Q : MixedUndampedMiddleSource S) (L W : ℝ) (e : Space S.left.count)
    (d : Space S.right.count) (z : ℝ) (η : Space S.ordinaryDimension)
    (hL : 0 < L) (hW : 0 < W) (hm : W/L < Q.room.maxSlope)
    (hl : ∀ j, 0 < S.left.rate (W/L) j) (hr : ∀ j, 0 < S.right.rate (W/L) j)
    (hfl : ∀ j ∈ S.left.fast, S.fastLower/2 < S.left.rate (W/L) j)
    (hfr : ∀ j ∈ S.right.fast, S.fastLower/2 < S.right.rate (W/L) j)
    (he : ‖e‖ < Q.room.amp) (hd : ‖d‖ < Q.room.amp)
    (hz : |z-S.stateCenter| < Q.room.inRad) (hη : ‖η-S.parameterCenter‖ < Q.room.pSlack) :
    (mixedEquiv _ _ _).symm (L,W,e,d,z,η) ∈ Q.room.kernel.domain := by
  apply ((Q.room.certificate Q.undamped).admitted _).mpr
  let U : MixedArguments S.left.count S.right.count S.ordinaryDimension → Prop := fun p =>
    0 < p.1 ∧ 0 < p.2.1 ∧ (S.damped = false → p.2.1/p.1 < Q.room.maxSlope) ∧
      (∀ j, 0 < S.left.rate (p.2.1/p.1) j) ∧ (∀ j, 0 < S.right.rate (p.2.1/p.1) j) ∧
      (∀ j ∈ S.left.fast, S.fastLower/2 < S.left.rate (p.2.1/p.1) j) ∧
      (∀ j ∈ S.right.fast, S.fastLower/2 < S.right.rate (p.2.1/p.1) j) ∧
      ‖p.2.2.1‖ < Q.room.amp ∧ ‖p.2.2.2.1‖ < Q.room.amp ∧
      |p.2.2.2.2.1-S.stateCenter| < Q.room.inRad ∧ ‖p.2.2.2.2.2-S.parameterCenter‖ < Q.room.pSlack
  change U ((mixedEquiv _ _ _) ((mixedEquiv _ _ _).symm (L,W,e,d,z,η)))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨hL,hW,fun _ => hm,hl,hr,hfl,hfr,he,hd,hz,hη⟩

/-- The source sees the translated OLD profiles and OLD cut state on the
same selected sequence. All independent domain guards are discharged.
Source: 08-mixed.tex:18–39; 10-terminal.tex:890–945,973–1029. -/
theorem MixedUndampedPreparedSource.middle_admitted {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) {sequence : ℕ → Space a}
    {V : MixedUndampedInteriorCenter C sequence} {limit : Space a} {r : ℝ}
    {rates : MixedUndampedSlopeData S r} (U : MixedUndampedPreparedSource C V limit r rates)
    (admitted : ∀ n, sequence n ∈ K.domain) :
    ∀ᶠ n in atTop, mixedUndampedMiddleArguments C U.cut (sequence (V.subsequence n)) ∈ U.source.room.kernel.domain := by
  have hm := U.ratio_limit.eventually (gt_mem_nhds
    ((lt_add_one r).trans U.source.room.maxSlope_large))
  filter_upwards [U.profiles,U.middle_states,U.parameter_margin,hm] with n hp hs hη hm
  let x := sequence (V.subsequence n)
  let s := mixedReciprocalCut U.cut (C.layout x).1 (C.layout x).2.1
  change 0 ≤ s ∧ s < 1/2 ∧ ∀ t ∈ Icc s (1-s), |K.solution x t-V.center| < U.source.room.inRad/2 at hs
  have had := (C.admitted x).mp (admitted (V.subsequence n))
  have htime : 0 < 1-2*s := by linarith only [hs.2.1]
  have hratio := mixedReciprocalMiddle_ratio U.cut (C.layout x).1 (C.layout x).2.1 hs.2.1
  apply U.source.admitted_arguments
  · exact mul_pos had.1 htime
  · exact mul_pos had.2.1 htime
  · rw [hratio]; exact hm
  · intro j; change 0 < S.left.rate _ j; rw [hratio]; exact had.2.2.2.1 j
  · intro j; change 0 < S.right.rate _ j; rw [hratio]; exact had.2.2.2.2.1 j
  · intro j hj
    change S.fastLower/2/2 < S.left.rate _ j
    rw [hratio]
    exact (half_lt_self (half_pos S.fastLower_positive)).trans (had.2.2.2.2.2.1 j hj)
  · intro j hj
    change S.fastLower/2/2 < S.right.rate _ j
    rw [hratio]
    exact (half_lt_self (half_pos S.fastLower_positive)).trans (had.2.2.2.2.2.2.1 j hj)
  · exact hp.1.trans (half_lt_self U.source.room.amp_pos)
  · exact hp.2.trans (half_lt_self U.source.room.amp_pos)
  · exact (hs.2.2 s ⟨le_rfl,by linarith only [hs.2.1]⟩).trans
      (half_lt_self U.source.room.inRad_pos)
  · exact hη.trans (half_lt_self U.source.room.pSlack_pos)

end Hilbert16.RawPackets

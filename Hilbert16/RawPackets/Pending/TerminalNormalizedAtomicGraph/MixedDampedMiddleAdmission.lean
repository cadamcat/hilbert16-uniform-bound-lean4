import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedCutProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedStateSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual middle arguments admitted in the same damped source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.BoxKernels Hilbert16.TerminalAnnuli
open scoped Topology

def mixedDampedMiddleArguments {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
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

theorem MixedDampedMiddleSource.admitted_arguments {S : MixedSpec}
    (Q : MixedDampedMiddleSource S) (L W : ℝ) (e : Space S.left.count)
    (d : Space S.right.count) (z : ℝ) (η : Space S.ordinaryDimension)
    (hL : 0 < L) (hW : 0 < W) (he : ‖e‖ < Q.room.amp) (hd : ‖d‖ < Q.room.amp)
    (hz : |z-S.stateCenter| < Q.room.inRad) (hη : ‖η-S.parameterCenter‖ < Q.room.pSlack) :
    (mixedEquiv _ _ _).symm (L,W,e,d,z,η) ∈ Q.room.kernel.domain := by
  apply ((Q.room.certificate Q.damped).admitted _).mpr
  let U : MixedArguments S.left.count S.right.count S.ordinaryDimension → Prop := fun p =>
    0 < p.1 ∧ 0 < p.2.1 ∧ (S.damped = false → p.2.1/p.1 < S.slopeLimit+2) ∧
      (∀ j, 0 < S.left.rate (p.2.1/p.1) j) ∧ (∀ j, 0 < S.right.rate (p.2.1/p.1) j) ∧
      (∀ j ∈ S.left.fast, S.fastLower/2 < S.left.rate (p.2.1/p.1) j) ∧
      (∀ j ∈ S.right.fast, S.fastLower/2 < S.right.rate (p.2.1/p.1) j) ∧
      ‖p.2.2.1‖ < Q.room.amp ∧ ‖p.2.2.2.1‖ < Q.room.amp ∧
      |p.2.2.2.2.1-S.stateCenter| < Q.room.inRad ∧ ‖p.2.2.2.2.2-S.parameterCenter‖ < Q.room.pSlack
  change U ((mixedEquiv _ _ _) ((mixedEquiv _ _ _).symm (L,W,e,d,z,η)))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have rates := mixed_damped_rate_lower S Q.damped (W/L)
  refine ⟨hL,hW,?_,fun j => S.fastLower_positive.trans_le (rates.1 j),
    fun j => S.fastLower_positive.trans_le (rates.2 j),?_,?_,he,hd,hz,hη⟩
  · intro h
    have := Q.damped.symm.trans h
    contradiction
  · intro j hj
    exact (half_lt_self S.fastLower_positive).trans_le (rates.1 j)
  · intro j hj
    exact (half_lt_self S.fastLower_positive).trans_le (rates.2 j)

/-- The actual translated profiles, actual original cut state and
original ordinary parameters enter the SAME source on one tail. The
input state bound is proved using the old working room, independently of
the new source's trajectory bound.
Source: 08-mixed.tex:3–39; 10-terminal.tex:890–945,973–1029. -/
theorem mixed_damped_middle_arguments_admitted {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hdamp : S.damped = true)
    {sequence : ℕ → Space a} {limit : Space a}
    (V : MixedDampedPreparedSource C sequence limit)
    (margins : MixedDampedCutStateMargins C V) (admitted : ∀ n, sequence n ∈ K.domain) :
    ∀ᶠ n in atTop,
      mixedDampedMiddleArguments C V.cut (sequence n) ∈ V.source.room.kernel.domain := by
  filter_upwards [margins,V.parameter_margin] with n hn hη
  have had := (C.admitted _).mp (admitted n)
  have htime : 0 < 1-2*mixedReciprocalCut V.cut (C.layout (sequence n)).1
      (C.layout (sequence n)).2.1 := by linarith only [hn.1]
  apply V.source.admitted_arguments
  · exact mul_pos had.1 htime
  · exact mul_pos had.2.1 htime
  · exact (V.profiles _ (admitted n)).1.trans (half_lt_self V.source.room.amp_pos)
  · exact (V.profiles _ (admitted n)).2.trans (half_lt_self V.source.room.amp_pos)
  · change |K.solution (sequence n)
      (mixedReciprocalCut V.cut (C.layout (sequence n)).1 (C.layout (sequence n)).2.1)-S.stateCenter| < _
    rw [S.damped_center hdamp,sub_zero]
    exact hn.2.1.trans (half_lt_self V.source.room.inRad_pos)
  · exact hη.trans (half_lt_self V.source.room.pSlack_pos)

end Hilbert16.RawPackets

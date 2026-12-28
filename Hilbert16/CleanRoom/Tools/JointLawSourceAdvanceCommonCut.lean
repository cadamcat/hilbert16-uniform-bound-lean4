import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvance
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
import Hilbert16.RequestRooms.AngularRooms
/-! # Successive source room restrictions at one visible cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

section Backstep

variable (A : ControlledPacketTests F b R ι) {step : ℝ} (larger : R.backstep ≤ step)
  (B : ControlledPacketTests F b (R.withBackstep step larger) ι)
  (anchor : ∀ i, (B.test i).path.anchor ≤ (B.test i).workingAnchor - (step - R.backstep))
  {H : RateThreshold m}

end Backstep

section Compose

variable {A B Z : ControlledPacketTests F b R ι} {H K : RateThreshold m}

/-- Two selected source restrictions use one ready list on the initial
seed window. Their actual contours agree after the final start.
Source: 03-separation.tex:91–112,142–147; 04-calculus.tex:34–77,95–127. -/
theorem SourceFamilyStartAdvance.trans
    (left : SourceFamilyStartAdvance A B H) (right : SourceFamilyStartAdvance B Z K)
    (start : ∀ i, (B.test i).geometry.commonStart ≤ (Z.test i).geometry.commonStart) :
    SourceFamilyStartAdvance A Z ⟨H.comparisons ++ K.comparisons⟩ where
  sameInputs := fun i => concatenatePath (left.sameInputs i) (right.sameInputs i)
  inside := fun i sign j => (right.inside i sign j).trans (left.inside i sign j)
  sideWeight := fun i => (right.sideWeight i).trans (left.sideWeight i)
  sidePower := fun i => (right.sidePower i).trans (left.sidePower i)
  epsilon := fun i j => (right.epsilon i j).trans (left.epsilon i j)
  contours := fun i sign j u past earlier => by
    have middle : ((B.test i).geometry.room sign j).start < u := by
      rw [(B.test i).geometry.common_start]
      rw [(Z.test i).geometry.common_start] at past
      exact (start i).trans_lt past
    obtain ⟨good₁, side₁⟩ := left.contours i sign j u middle earlier
    obtain ⟨good₂, side₂⟩ := right.contours i sign j u past middle
    exact ⟨good₂.trans good₁, side₂.trans side₁⟩
  defining := fun i sign j z h => (right.defining i sign j z h).trans (left.defining i sign j z (right.inside i sign j h))
  logarithm := fun i sign j z h => (right.logarithm i sign j z h).trans (left.logarithm i sign j z (right.inside i sign j h))
  retainedComparisons := fun e held => by
    obtain ⟨d, paid, equal⟩ := left.retainedComparisons e held
    obtain ⟨t, h, read⟩ := right.retainedComparisons d paid
    exact ⟨t, h, equal.trans read⟩
  sourceComparisons := fun e held => by
    obtain ⟨d, paid, equal⟩ := right.sourceComparisons e held
    obtain ⟨t, h, read⟩ := left.sourceComparisons d paid
    exact ⟨t, h, equal.trans read⟩
  familyReady := fun i u ready => left.familyReady i u (right.familyReady i u ready)
  numerical := left.numerical.append right.numerical
  past := fun i u past ready => by
    obtain ⟨first, last⟩ := (RateThreshold.ready_append H K).mp ready
    exact right.past i u (left.past i u past first)
      (RateThreshold.ready_congr (left.sameInputs i).2.1 (left.sameInputs i).2.2.2.2.1 last)

/-- The composed advance retains the exact cutoff evaluations from the
starting seed throughout the common source construction. -/
theorem FlagSourceStartAdvance.trans {seedA : ∀ i, PacketFlagEvaluation C (A.test i)}
    {seedB : ∀ i, PacketFlagEvaluation C (B.test i)} {seedZ : ∀ i, PacketFlagEvaluation C (Z.test i)}
    (left : FlagSourceStartAdvance seedA seedB H) (right : FlagSourceStartAdvance seedB seedZ K)
    (start : ∀ i, (B.test i).geometry.commonStart ≤ (Z.test i).geometry.commonStart) :
    FlagSourceStartAdvance seedA seedZ ⟨H.comparisons ++ K.comparisons⟩ where
  toSourceFamilyStartAdvance := left.toSourceFamilyStartAdvance.trans right.toSourceFamilyStartAdvance start
  cutoffDomain := fun i c => (left.cutoffDomain i c).trans (right.cutoffDomain i c)
  cutoffJet := fun i c word => (right.cutoffJet i c word).trans (left.cutoffJet i c word)
  lifts := fun i sign j => (right.lifts i sign j).trans (left.lifts i sign j)

end Compose

#print axioms SourceFamilyStartAdvance.trans
#print axioms FlagSourceStartAdvance.trans

end Hilbert16.CleanRoom.JointGrowth

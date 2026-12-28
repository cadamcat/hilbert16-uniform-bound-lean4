import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Source families at later angular starts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A B : ControlledPacketTests F b R ι}

/-- Start the source rooms farther along the same marked inputs.
A numerical threshold on the original seed gives the new start at
every ready ordinate strictly past the original forward cut.
Source: 03-separation.tex:91–112,142–147;
04-calculus.tex:34–77,95–127. -/
structure SourceFamilyStartAdvance (A B : ControlledPacketTests F b R ι) (H : RateThreshold m) : Prop where
  sameInputs : ∀ i, (A.test i).SameInputs (B.test i)
  inside : ∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain
  sideWeight : ∀ i, (B.test i).geometry.sideWeight = (A.test i).geometry.sideWeight
  sidePower : ∀ i, (B.test i).geometry.sidePower = (A.test i).geometry.sidePower
  epsilon : ∀ i j, (B.test i).geometry.epsilon j = (A.test i).geometry.epsilon j
  contours : ∀ i sign j u, ((B.test i).geometry.room sign j).start < u →
    ((A.test i).geometry.room sign j).start < u →
    ((B.test i).geometry.room sign j).good u = ((A.test i).geometry.room sign j).good u ∧
    ((B.test i).geometry.room sign j).side u = ((A.test i).geometry.room sign j).side u
  defining : ∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
    (B.test i).geometry.sideDefining sign j z = (A.test i).geometry.sideDefining sign j z
  logarithm : ∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
    ((B.test i).geometry.determination sign j).logarithm j z =
      ((A.test i).geometry.determination sign j).logarithm j z
  retainedComparisons : ∀ e ∈ A.threshold.comparisons, ∃ d ∈ B.threshold.comparisons, e.1 = d.1
  sourceComparisons : ∀ e ∈ B.threshold.comparisons, ∃ d ∈ A.threshold.comparisons, e.1 = d.1
  familyReady : ∀ i u, B.threshold.Ready (B.test i).path u → A.threshold.Ready (A.test i).path u
  numerical : CommonFar A H
  past : ∀ i u, (A.test i).workingAnchor - R.backstep < u → H.Ready (A.test i).path u →
    (B.test i).workingAnchor - R.backstep < u

/-- The seed determinations on the source's advanced rooms. -/
structure FlagSourceStartAdvance (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (flags : ∀ i, PacketFlagEvaluation C (B.test i)) (H : RateThreshold m) : Prop
    extends SourceFamilyStartAdvance A B H where
  cutoffDomain : ∀ i c, (seed i).cutoffDomain c ⊆ (flags i).cutoffDomain c
  cutoffJet : ∀ i c word, ((flags i).cutoff c).jet word = ((seed i).cutoff c).jet word
  lifts : ∀ i sign j, (flags i).lift sign j = (seed i).lift sign j

end Hilbert16.CleanRoom.JointGrowth

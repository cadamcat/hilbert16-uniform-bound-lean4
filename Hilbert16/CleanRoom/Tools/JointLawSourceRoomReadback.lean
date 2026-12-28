import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
/-! # Read the estimates of a room restriction on its original tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint
open Hilbert16.CleanRoom.RateFamilyPreparation
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A B : ControlledPacketTests F b R ι}
  {old : ∀ i, PacketFlagEvaluation C (A.test i)} {cut : ∀ i, PacketFlagEvaluation C (B.test i)}

/-- A room restriction keeps the original times and determinations used
by a flag response. The widths and domain boundaries may shrink.
Source: 03-separation.tex:91–112,142–147; 04-calculus.tex:34–77,95–127. -/
structure FlagSourceRoomRestriction (old : ∀ i, PacketFlagEvaluation C (A.test i))
    (cut : ∀ i, PacketFlagEvaluation C (B.test i)) : Prop where
  sameInputs : ∀ i, (A.test i).SameInputs (B.test i)
  path : ∀ i, (B.test i).path = (A.test i).path
  anchor : ∀ i, (B.test i).workingAnchor = (A.test i).workingAnchor
  comparisons : B.threshold = A.threshold
  inside : ∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain
  sideWeight : ∀ i, (B.test i).geometry.sideWeight = (A.test i).geometry.sideWeight
  sidePower : ∀ i, (B.test i).geometry.sidePower = (A.test i).geometry.sidePower
  epsilon : ∀ i j, (B.test i).geometry.epsilon j = (A.test i).geometry.epsilon j
  good : ∀ i sign j, ((B.test i).geometry.room sign j).good = ((A.test i).geometry.room sign j).good
  side : ∀ i sign j, ((B.test i).geometry.room sign j).side = ((A.test i).geometry.room sign j).side
  defining : ∀ i, (B.test i).geometry.sideDefining = (A.test i).geometry.sideDefining
  logarithm : ∀ i sign j z, ((B.test i).geometry.determination sign j).logarithm j z =
    ((A.test i).geometry.determination sign j).logarithm j z
  scale : ∀ i sign j z, ((B.test i).geometry.determination sign j).scale j z =
    ((A.test i).geometry.determination sign j).scale j z
  cutoffDomain : ∀ i c, (old i).cutoffDomain c ⊆ (cut i).cutoffDomain c
  cutoffJet : ∀ i c word, ((cut i).cutoff c).jet word = ((old i).cutoff c).jet word
  cutoffLift : ∀ i c, ((cut i).cutoff c).lift = ((old i).cutoff c).lift
  lifts : ∀ i, (cut i).lift = (old i).lift

variable (h : FlagSourceRoomRestriction old cut)

private theorem FlagSourceRoomRestriction.start (h : FlagSourceRoomRestriction old cut)
    (i : ι) (sign : Bool) (j : Fin m) :
    ((B.test i).geometry.room sign j).start = ((A.test i).geometry.room sign j).start := by
  rw [(B.test i).geometry.common_start, (A.test i).geometry.common_start,
    (B.test i).geometry_backstep, (A.test i).geometry_backstep, h.anchor i]

end Hilbert16.CleanRoom.JointGrowth

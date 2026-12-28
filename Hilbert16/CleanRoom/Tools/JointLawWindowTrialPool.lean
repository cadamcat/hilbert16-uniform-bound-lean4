import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrialLead
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMatchedWindowFrames
import Hilbert16.RequestRooms.AngularRooms
/-! # One served family of all eligible two-point trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}

/-- The two prescribed ordinary inputs have one real column and the
required separation of their squared heights. The trial's earlier
start leaves the service lead along the same path.
Source: `04-calculus.tex:46–77,695–817`. -/
structure WindowTrialTarget (A : ControlledPacketTests F b W ι) (room : OrdinaryRoom n b)
    (least sep step : ℝ) (s : ℕ) where
  member : ι
  point : ℂ
  second : ℂ
  sign : Bool
  band : Fin m
  secondSign : Bool
  secondBand : Fin m
  start : ℝ
  nonreal : point.im ≠ 0
  thin : |point.im| ≤ least
  usable : point ∈ usablePacketBand (A.test member) sign band
  upward : 0 ≤ signedHeight sign point
  column : second.re = point.re
  secondThin : |second.im| ≤ least
  secondRoom : second ∈ ((A.test member).geometry.room secondSign secondBand).domain
  apart : second = point ∨ (second.im ≠ 0 ∧ sep * |second.im| ^ s ≤ |point.im ^ 2 - second.im ^ 2|)
  realRoom : complexify ((A.test member).ordinary.real_reference point.re) ∈ room.smaller
  cut : (A.test member).workingAnchor - W.backstep < start - step
  before : start < point.re
  afterAnchor : (A.test member).path.anchor - R.backstep ≤ start

/-- For all admissible points of one reference family, one family of
trials carries both exact ordinary matches. All trials meeting the
service threshold are served together at their prescribed physical cuts.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:46–77,695–817`. -/
theorem WindowServesRoomsAt.offerTwoPointTrials
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power side lead step : ℝ}
    {near : Set (ComplexSpace n)} {depth : RayDepth C} {order jets M s : ℕ}
    (service : WindowServesRoomsAt C mark order power near depth jets R side lead) (step0 : 0 ≤ step) (leadStep : lead ≤ step)
    (A : ControlledPacketTests F b W ι) (references : FrameReferences C A)
    (T : OrdinaryTaylorControl A M) (orders : order + 1 + s + 3 ≤ M)
    (room : OrdinaryRoom n b) (nearRoom : RealNeighbourhood C near)
    (inside : closure room.larger ⊆ near) (larger : closure room.larger ⊆ R.ordinary.larger)
    {sep : ℝ} (sep0 : 0 < sep) (sideWeight : side ≤ W.minimumSideWeight)
    (angles : ∀ j, 4 * W.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j)
    (jet : jets ≤ W.jetOrder) (taylor : jets ≤ W.taylorOrder) (angular : A.InAngularRooms)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep))
    {inner : ℝ} (less : inner < power) (powers : ∀ i, (A.test i).geometry.sidePower ≤ inner) :
    ∃ (least : ℝ), 0 < least ∧
      let U := WindowTrialTarget (R := R) A room least sep step s
      ∃ (far : RateThreshold m) (D : ℝ), CommonFar A far ∧ 0 < D ∧
        let Ready (u : U) := far.Ready (A.test u.member).path (u.start - step) ∧
          far.Ready (A.test u.member).path u.start ∧ far.Ready (A.test u.member).path u.point.re
        ∃ X : WindowFrameTrials C near order (A.reindex (fun u : U => u.member)),
          X.point = WindowTrialTarget.point ∧ X.sign = WindowTrialTarget.sign ∧ X.band = WindowTrialTarget.band ∧
          (∀ u, X.tests.value u u.point = (A.test u.member).ordinary.value u.point) ∧
          (∀ u, X.tests.value u u.second = (A.test u.member).ordinary.value u.second) ∧
          (∀ u e, e ≤ order → ∀ j,
            realJet e (fun t => (X.tests.reference u t j : ℂ)) u.point.re =
              realJet e (fun t => ((A.test u.member).ordinary.real_reference t j : ℂ)) u.point.re) ∧
          ∃ B : WindowFrameServing C mark power R (X.reindex (Subtype.val : Subtype Ready → U)),
            WindowRoomBounds B side depth D ∧
              (∀ u : Subtype Ready, (B.actual.test u).geometry.commonStart = u.1.start) ∧
              ∀ u : Subtype Ready, (B.actual.test u).path.start ≤ (A.test u.1.member).path.start := by
  obtain ⟨least, least0, make⟩ := exists_twoPointWindowFrames A references T orders room nearRoom inside sep0
  let U := WindowTrialTarget (R := R) A room least sep step s
  let shift (u : U) := u.point.re - u.start + step
  have shift0 (u : U) : 0 ≤ shift u := by have := u.before; dsimp [shift]; linarith
  have stripEarly (u : U) : u.point.re - shift u = u.start - step := by dsimp [shift]; ring
  have beforeStart (u : U) : u.point.re - shift u ≤ u.start := by rw [stripEarly]; linarith
  have afterCut (u : U) : (A.test u.member).workingAnchor - W.backstep ≤ u.start := by linarith [u.cut]
  obtain ⟨X, startEq, pointEq, signEq, bandEq, boxEq, touches, second, jets, early, slow⟩ :=
    make U WindowTrialTarget.member WindowTrialTarget.point WindowTrialTarget.second WindowTrialTarget.sign
      WindowTrialTarget.secondSign WindowTrialTarget.band WindowTrialTarget.secondBand WindowTrialTarget.start shift
      WindowTrialTarget.nonreal WindowTrialTarget.thin WindowTrialTarget.usable WindowTrialTarget.upward
      WindowTrialTarget.column WindowTrialTarget.secondThin WindowTrialTarget.secondRoom WindowTrialTarget.apart
      WindowTrialTarget.realRoom shift0 beforeStart afterCut WindowTrialTarget.before
  obtain ⟨far, common, D, D0, serve⟩ := service (A.reindex WindowTrialTarget.member) sideWeight angles jet taylor
    (angular.elim fun p held => ⟨p, held.1, fun u => held.2 u.member⟩) (fun u => explicit u.member)
    inner less (fun u => powers u.member) X X.box_near (boxEq.symm ▸ larger)
    (fun u => by rw [startEq]; exact u.afterAnchor)
  let Ready (u : U) := far.Ready (A.test u.member).path (u.start - step) ∧
    far.Ready (A.test u.member).path u.start ∧ far.Ready (A.test u.member).path u.point.re
  have earlyStrip (u : U) : X.tests.start u ≤ X.start u - step := by
    rw [startEq, ← stripEarly u]
    exact early u
  have leads (u : Subtype Ready) : X.LeadsBy far step u.1 := by
    apply X.leadsBy_of_earlierStrip (fun u => references u.member) nearRoom slow earlyStrip u.1
    · rw [startEq]
      exact u.1.cut
    · rw [startEq]
      exact u.2.1
    · rw [startEq]
      exact u.2.2.1
  obtain ⟨B, bounds, started, exactStart⟩ := serve (Subtype Ready) Subtype.val (fun u => by
    apply WindowFrameTrials.ServedWith.of_leads _ leadStep (leads u)
    rw [pointEq]
    exact u.2.2.2)
  exact ⟨least, least0, far, D, common, D0, X, pointEq, signEq, bandEq, touches, second, jets, B, bounds,
    fun u => (exactStart step leadStep u (leads u)).trans (congrFun startEq u.1), started⟩

#print axioms WindowServesRoomsAt.offerTwoPointTrials

end Hilbert16.CleanRoom.JointGrowth

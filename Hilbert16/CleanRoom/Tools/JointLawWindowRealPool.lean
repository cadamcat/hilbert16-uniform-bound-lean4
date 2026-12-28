import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowFrameOrder
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawBoundedRoomRays
import Hilbert16.CleanRoom.Tools.JointLawBoundedWindowRoomRays
import Hilbert16.CleanRoom.Tools.JointLawMatchedWindowFrames
import Hilbert16.CleanRoom.Tools.JointLawWindowTrialPool
import Hilbert16.RequestRooms.AngularRooms
/-! # The real-column service of a common family of two-point strips -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {near : Set (ComplexSpace n)}
  {R W : PacketRequest m n k b} {ι : Type}

/-- Readiness of the common real-column serving at all times at or after
its early cut. The eventual rate comparison uses just this range.
Source: `03-separation.tex:91–112,1211–1287`; `04-calculus.tex:46–77,795–817`. -/
def ReadyRealWindow {A : ControlledPacketTests F b W ι} {room : OrdinaryRoom n b}
    {least sep step : ℝ} {s : ℕ} (H : RateThreshold m) (u : WindowTrialTarget (R := R) A room least sep step s) : Prop :=
  ∀ t, u.start - step ≤ t → H.Ready (A.test u.member).path t

set_option maxHeartbeats 3000000 in
/-- Serve the common two-point strips at real columns. The actual tests
start at the chosen physical cuts and the comparison family may have
side power equal to the chart's. The auxiliary power-two family is
chosen inside the real-column service.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:46–77,695–817`. -/
theorem exists_windowRealTrialPool_inRoom {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power side lead : ℝ}
    {depth : RayDepth C} {order jets : ℕ}
    (realRoom : RealNeighbourhood C near) (service : WindowServesRoomsAt C mark order power near depth jets R side lead)
    (lead0 : 0 ≤ lead) (backgrounds : WindowBackgroundsIn C near order) (large : 2 < power)
    (regime : PacketRegimeWitness C₀) {s : ℕ} :
    ∃ (need : ℕ) (step : ℝ), 0 ≤ step ∧
      ∀ {W : PacketRequest m n k b} {ι : Type} {M : ℕ}
        (A : ControlledPacketTests F b W ι), FrameReferences C A →
        OrdinaryTaylorControl A M → max 10 order + 1 + s + 3 ≤ M →
        need ≤ W.jetOrder → need ≤ W.taylorOrder →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) →
        ∀ (room : OrdinaryRoom n b), closure room.larger ⊆ near → closure room.larger ⊆ R.ordinary.larger →
        ∀ (sep : ℝ), 0 < sep →
      ∃ (least : ℝ), 0 < least ∧
        let U := WindowTrialTarget (R := R) A room least sep step s
        ∃ (X : WindowFrameTrials C near order (A.reindex (fun u : U => u.member)))
          (H far : RateThreshold m) (gap D : ℝ),
          CommonFar A H ∧ 0 < D ∧
          X.point = WindowTrialTarget.point ∧ X.sign = WindowTrialTarget.sign ∧ X.band = WindowTrialTarget.band ∧
          (∀ u, X.tests.value u u.point = (A.test u.member).ordinary.value u.point) ∧
          (∀ u, X.tests.value u u.second = (A.test u.member).ordinary.value u.second) ∧
          (∀ u e, e ≤ max 10 order → ∀ j,
            realJet e (fun t => (X.tests.reference u t j : ℂ)) u.point.re =
              realJet e (fun t => ((A.test u.member).ordinary.real_reference t j : ℂ)) u.point.re) ∧
          X.tests.SlowAbout (fun u => (A.test u.member).path.anchor) X.tests.start ∧
          X.box ⊆ R.ordinary.larger ∧
          ∃ (point : Subtype (ReadyRealWindow H) → RealPoint C (A.reindex (fun u : U => u.member)) X.tests far gap)
            (Y : PointRays C mark power R (A.reindex (fun u : U => u.member)) X.tests far point),
            (∀ u, (point u).member = u.1) ∧ RaysBounded Y.actual side depth D ∧
              ∀ u, (Y.actual.test u).geometry.commonStart = u.1.start := by
  obtain ⟨jets₂, pay⟩ := windowRoomRaysBounded_at_fixedLead (mark := mark) (depth := depth) realRoom backgrounds large regime
  let gap := lead + 1
  have gap0 : 0 ≤ gap := by dsimp [gap]; linarith
  let stepReal := lead + 1
  let step := stepReal + gap
  have step0 : 0 ≤ step := by dsimp [step, stepReal]; linarith
  refine ⟨max jets₂ (2 * jets + 2), step, step0, fun {W} {ι} {M} A references T orders jet taylor explicit room inside larger sep sep0 => ?_⟩
  obtain ⟨least, least0, make⟩ := exists_twoPointWindowFrames (order := max 10 order) A references T orders room realRoom inside sep0
  let U := WindowTrialTarget (R := R) A room least sep step s
  let shift (u : U) := u.point.re - u.start + step
  have shift0 (u : U) : 0 ≤ shift u := by have := u.before; dsimp [shift]; linarith
  have stripEarly (u : U) : u.point.re - shift u = u.start - step := by dsimp [shift]; ring
  have beforeStart (u : U) : u.point.re - shift u ≤ u.start := by rw [stripEarly]; linarith
  have afterCut (u : U) : (A.test u.member).workingAnchor - W.backstep ≤ u.start := by linarith [u.cut]
  obtain ⟨X₀, _, pointEq, signEq, bandEq, boxEq, primary, secondary, realJets, early, slow⟩ :=
    make U WindowTrialTarget.member WindowTrialTarget.point WindowTrialTarget.second WindowTrialTarget.sign
      WindowTrialTarget.secondSign WindowTrialTarget.band WindowTrialTarget.secondBand WindowTrialTarget.start shift
      WindowTrialTarget.nonreal WindowTrialTarget.thin WindowTrialTarget.usable WindowTrialTarget.upward
      WindowTrialTarget.column WindowTrialTarget.secondThin WindowTrialTarget.secondRoom WindowTrialTarget.apart
      WindowTrialTarget.realRoom shift0 beforeStart afterCut WindowTrialTarget.before
  let X := X₀.weakenOrder (le_max_right 10 order)
  obtain ⟨far, commonFar, Y, D, D0, bounds, _, E, commonE, exactCut⟩ :=
    pay (jets₁ := jets) lead0 service (A.reindex (fun u : U => u.member)) jet taylor (fun u => explicit u.member) stepReal
      (lt_add_one lead) X.tests X.box X.box_compact X.box_near (boxEq.symm ▸ larger) X.range slow
  let H : RateThreshold m := ⟨far.comparisons ++ E.comparisons⟩
  let κ := Subtype (ReadyRealWindow H : U → Prop)
  have fromH (u : κ) (t : ℝ) (late : u.1.start - step ≤ t) :=
    (RateThreshold.ready_append far E).mp (u.2 t late)
  let lower (u : κ) := u.1.start - stepReal
  let time (u : κ) := u.1.start + R.backstep
  have earlyCut (u : κ) : (A.test u.1.member).workingAnchor - W.backstep < lower u - gap := by
    have past := u.1.cut
    dsimp only [lower, step] at past ⊢
    linarith
  have earlyTime (u : κ) : u.1.start - step = lower u - gap := by dsimp [step, lower]; ring
  have earlyStrip (u : κ) : X.tests.start u.1 ≤ lower u - gap := by
    rw [← earlyTime, ← stripEarly]
    exact early u.1
  have ray (u : κ) : FreeRay C (A.test u.1.member).path (lower u - gap) := by
    intro t late
    have h := ((C.real_domain_product _).mp (references u.1.member t ((earlyCut u).trans late)).1).2
    simpa only [packetRealSourcePath, Fin.append_right] using h
  let p (u : κ) : RealPoint C (A.reindex (fun u : U => u.member)) X.tests far gap :=
    RealPoint.ofEarly gap0 u.1 (time u) (lower u)
      (by dsimp [time, lower, stepReal]; linarith [R.backstep_positive])
      (earlyCut u) (earlyStrip u) (ray u) ((fromH u _ (earlyTime u).le).1)
      ((fromH u _ (by dsimp [time]; linarith [R.backstep_positive])).1)
  let index (u : κ) : AnchoredPoint C (A.reindex (fun u : U => u.member)) X.tests far gap (R.backstep + stepReal) :=
    ⟨p u, by change _ ≤ time u; dsimp [time]; linarith [u.1.afterAnchor], by
      change X.tests.start u.1 ≤ time u - (R.backstep + stepReal)
      have h := earlyStrip u
      dsimp [time, lower] at *
      linarith⟩
  refine ⟨least, least0, X, H, far, gap, D, commonFar.append commonE, D0, pointEq, signEq, bandEq,
    primary, secondary, realJets, slow, boxEq.symm ▸ larger, (fun u => (index u).1), ?_, fun _ => rfl, ?_, ?_⟩
  · exact {
      actual := Y.actual.reindex index
      free_log := fun u => Y.free_log (index u)
      anchor := fun u => Y.anchor (index u)
      path_start := fun u => Y.path_start (index u)
      marks := fun u => Y.marks (index u)
      free_reference := fun u => Y.free_reference (index u)
      joins := fun u => Y.joins (index u)
      side_power := fun u => Y.side_power (index u)
      ordinary := fun u => Y.ordinary (index u)
      started := fun u => Y.started (index u)
      before := fun u => Y.before (index u)
      references := fun u => Y.references (index u)
      angular := Y.angular.elim fun a h => ⟨a, h.1, fun u => h.2 (index u)⟩
      taylor := Y.taylor.map fun T => ⟨T.constant, T.constant_positive, T.smallJets,
        fun u => T.real_jet_bound (index u), fun L u => T.positive_jet_small L (index u), fun u => T.comparison (index u)⟩
      seed := fun u => Y.seed (index u)
      lifts := fun u => Y.lifts (index u)
      real_lift := fun u => Y.real_lift (index u)
      levels := fun late h => by
        obtain ⟨late', common, read⟩ := Y.levels late h
        exact ⟨late', common, fun u => read (index u)⟩ }
  · exact ⟨fun u => bounds.weight (index u), fun u => bounds.buffer (index u), fun u => bounds.positive (index u),
      fun u => bounds.first (index u)⟩
  · intro u
    change (Y.actual.test (index u)).geometry.commonStart = u.1.start
    have lowerCut : (A.test u.1.member).workingAnchor - W.backstep < lower u := by linarith [earlyCut u]
    have exactLower : lower u = time u - R.backstep - stepReal := by dsimp [time, lower]; ring
    have startTime : time u - R.backstep = u.1.start := by dsimp [time]; ring
    refine (exactCut (index u) lowerCut exactLower.le ((fromH u _ ?_).2) ((fromH u _ ?_).2)).trans startTime
    · rw [earlyTime]; linarith
    · rw [startTime]; linarith

/-- The selected trials and their real lifts give the window service. -/
theorem exists_windowRealTrialPool {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power side lead : ℝ}
    {depth : RayDepth C} {order jets : ℕ}
    (realRoom : RealNeighbourhood C near) (service : WindowServesRoomsAt C mark order power near depth jets R side lead)
    (lead0 : 0 ≤ lead) (backgrounds : WindowBackgroundsIn C near order) (large : 2 < power)
    (regime : PacketRegimeWitness C₀) {s : ℕ} :
    ∃ (need : ℕ) (step : ℝ), 0 ≤ step ∧
      ∀ {W : PacketRequest m n k b} {ι : Type} {M : ℕ}
        (A : ControlledPacketTests F b W ι), FrameReferences C A →
        OrdinaryTaylorControl A M → max 10 order + 1 + s + 3 ≤ M →
        need ≤ W.jetOrder → need ≤ W.taylorOrder →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) →
        ∀ (room : OrdinaryRoom n b), closure room.larger ⊆ near → closure room.larger ⊆ R.ordinary.larger →
        ∀ (sep : ℝ), 0 < sep →
      ∃ (least : ℝ), 0 < least ∧
        let U := WindowTrialTarget (R := R) A room least sep step s
        ∃ (X : WindowFrameTrials C near order (A.reindex (fun u : U => u.member)))
          (H far : RateThreshold m) (gap D : ℝ),
          CommonFar A H ∧ 0 < D ∧
          X.point = WindowTrialTarget.point ∧ X.sign = WindowTrialTarget.sign ∧ X.band = WindowTrialTarget.band ∧
          (∀ u, X.tests.value u u.point = (A.test u.member).ordinary.value u.point) ∧
          (∀ u, X.tests.value u u.second = (A.test u.member).ordinary.value u.second) ∧
          (∀ u e, e ≤ max 10 order → ∀ j,
            realJet e (fun t => (X.tests.reference u t j : ℂ)) u.point.re =
              realJet e (fun t => ((A.test u.member).ordinary.real_reference t j : ℂ)) u.point.re) ∧
          X.tests.SlowAbout (fun u => (A.test u.member).path.anchor) X.tests.start ∧
          ∃ (point : Subtype (ReadyRealWindow H) → RealPoint C (A.reindex (fun u : U => u.member)) X.tests far gap)
            (Y : PointRays C mark power R (A.reindex (fun u : U => u.member)) X.tests far point),
            (∀ u, (point u).member = u.1) ∧ RaysBounded Y.actual side depth D ∧
              ∀ u, (Y.actual.test u).geometry.commonStart = u.1.start := by
  obtain ⟨need, step, step0, make⟩ :=
    exists_windowRealTrialPool_inRoom realRoom service lead0 backgrounds large regime (s := s)
  refine ⟨need, step, step0, ?_⟩
  intro W ι M A references controls order jet taylor explicit room inside larger sep sep0
  obtain ⟨least, least0, X, H, far, gap, D, common, D0, point, sign, band, primary, secondary, jets, slow,
    _, points⟩ := make A references controls order jet taylor explicit room inside larger sep sep0
  exact ⟨least, least0, X, H, far, gap, D, common, D0, point, sign, band, primary, secondary, jets, slow, points⟩

#print axioms exists_windowRealTrialPool_inRoom

#print axioms exists_windowRealTrialPool

end Hilbert16.CleanRoom.JointGrowth

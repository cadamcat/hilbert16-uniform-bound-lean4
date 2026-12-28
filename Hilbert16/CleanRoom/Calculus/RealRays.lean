import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameReads
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.StripHardConstants
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
/-! # The frame of a chart at far real points

A chart which serves its frame at trials with matching background jets also serves it along the real
rays of any ordinary strip tests, as soon as the real jets of its backgrounds stay bounded there. The
reference family then takes these jets as its own backgrounds, so no matching is asked of the given
family.
Source: `04-calculus.tex:46–77,95–127,223–241,663–694,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ n₁ k s : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {gap : ℝ}

/-- The frame of a chart on the rays of strip tests over the free paths of a family. The served family
has every far real point in the first bands of its rooms.
Source: `04-calculus.tex:46–77,93–122,223–241,663–694`. -/
structure RealRays (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag)
    (W : PacketRequest m n k b) (A : ControlledPacketTests F b₁ R₁ ι) (O : StripTests n b ι)
    (far : RateThreshold m) (gap : ℝ) where
  actual : ControlledPacketTests F b W (RealPoint C A O far gap)
  free_log : ∀ a, (actual.test a).path.freeLog = (A.test a.member).path.freeLog
  anchor : ∀ a, (actual.test a).path.anchor = (A.test a.member).path.anchor
  path_start : ∀ a, (actual.test a).path.start ≤ (A.test a.member).path.start
  marks : ∀ a, (actual.test a).path.uncappedAnchor = freeMarks (A.test a.member).path
  ordinary : ∀ a, (actual.test a).ordinary = O.test W.jetOrder a.member
  buffers : ∀ a, (actual.test a).geometry.bufferPower ≤ 8
  started : ∀ a, a.lower ≤ (actual.test a).geometry.commonStart
  before : ∀ a, (actual.test a).geometry.commonStart < a.time
  references : FrameReferences C actual
  angular : actual.InAngularRooms
  taylor : Nonempty (OrdinaryTaylorControl actual W.taylorOrder)
  seed : ∀ a, PacketFlagEvaluation C (actual.test a)
  lifts : ∀ a, (seed a).lift = mark (A.test a.member).path.freeLog
  real_lift : ∀ a sign (t : ℝ), (actual.test a).workingAnchor - W.backstep < t →
    (seed a).lift sign C.firstBand = C.realLift (packetRealSourcePath (actual.test a) t)
  levels : ∀ late : RateThreshold m, CommonFar actual late → ∃ late' : RateThreshold m, CommonFar A late' ∧
    ∀ a, late'.Ready (A.test a.member).path a.time → late.Ready (actual.test a).path a.time

/-- The served tests on the rays start at most one unit after the lower ends of their points.
Source: `04-calculus.tex:46–77,663–694,795–855`. -/
def RealRays.Starts {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far : RateThreshold m}
    (S : RealRays C mark W A O far gap) : Prop :=
  ∀ a : RealPoint C A O far gap, (S.actual.test a).geometry.commonStart ≤ a.lower + 1

/-- The served family on the rays at the points beyond a larger threshold. -/
def RealRays.weaken {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far far' : RateThreshold m}
    (S : RealRays C mark W A O far gap) (less : ∀ e ∈ far.comparisons, e ∈ far'.comparisons) :
    RealRays C mark W A O far' gap where
  actual := S.actual.reindex (RealPoint.weaken less)
  free_log a := S.free_log (RealPoint.weaken less a)
  anchor a := S.anchor (RealPoint.weaken less a)
  path_start a := S.path_start (RealPoint.weaken less a)
  marks a := S.marks (RealPoint.weaken less a)
  ordinary a := S.ordinary (RealPoint.weaken less a)
  buffers a := S.buffers (RealPoint.weaken less a)
  started a := S.started (RealPoint.weaken less a)
  before a := S.before (RealPoint.weaken less a)
  references a := S.references (RealPoint.weaken less a)
  angular := S.angular.elim fun p h => ⟨p, h.1, fun a => h.2 (RealPoint.weaken less a)⟩
  taylor := S.taylor.map fun T => {
    constant := T.constant
    constant_positive := T.constant_positive
    smallJets := T.smallJets
    real_jet_bound := fun a => T.real_jet_bound (RealPoint.weaken less a)
    positive_jet_small := fun L a => T.positive_jet_small L (RealPoint.weaken less a)
    comparison := fun a => T.comparison (RealPoint.weaken less a) }
  seed a := S.seed (RealPoint.weaken less a)
  lifts a := S.lifts (RealPoint.weaken less a)
  real_lift a := S.real_lift (RealPoint.weaken less a)
  levels late common := by
    obtain ⟨late', common', pays⟩ := S.levels late common
    exact ⟨late', common', fun a ready => pays (RealPoint.weaken less a) ready⟩

theorem RealRays.weaken_test {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far far' : RateThreshold m}
    (S : RealRays C mark W A O far gap) (less : ∀ e ∈ far.comparisons, e ∈ far'.comparisons)
    (a : RealPoint C A O far' gap) : (S.weaken less).actual.test a = S.actual.test (RealPoint.weaken less a) := rfl

/-- The real point of a served ray lies in the first band of both signs. -/
theorem RealRays.usable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far : RateThreshold m}
    (S : RealRays C mark W A O far gap) (a : RealPoint C A O far gap) (sign : Bool) :
    (a.time : ℂ) ∈ usablePacketBand (S.actual.test a) sign C.firstBand := by
  let G := (S.actual.test a).geometry
  have late : (G.room sign C.firstBand).start < a.time := by rw [G.common_start]; exact S.before a
  refine ⟨G.root_ray C.firstBand C.firstBand_zero sign a.time late, ?_⟩
  have collar := (G.room sign C.firstBand).collar_small a.time late
  have order := (G.room sign C.firstBand).ordered a.time late
  have side := (G.room sign C.firstBand).side_positive a.time late
  have width := (G.room sign C.firstBand).collar_positive a.time late
  change signedHeight sign (a.time : ℂ) ≤ (G.room sign C.firstBand).side (a.time : ℂ).re
  rw [Complex.ofReal_re]
  have level : signedHeight sign (a.time : ℂ) = 0 := by simp [signedHeight]
  rw [level]
  linarith only [collar.1, order.2.1, side, width]

/-- The input of a served ray at a real column is the real input of the strip test. -/
theorem RealRays.input {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far : RateThreshold m}
    (S : RealRays C mark W A O far gap) (a : RealPoint C A O far gap) (t : ℝ) :
    packetRealSourcePath (S.actual.test a) t = freePathInput (A.test a.member).path (O.reference a.member) t := by
  simp only [packetRealSourcePath, freePathInput, S.free_log, S.ordinary]
  rw [O.test_reference]

/-- A chart with bounded real background jets serves its frame along far real rays.
Source: `04-calculus.tex:46–77,95–127,223–241,663–694,795–855`. -/
theorem ChartFrameServed.realRays (served : ChartFrameServed C) (slow : SlowBackgrounds C)
    (anchors : PacketRegimeWitness C₀) :
    ∃ mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag, OrderCeilings fun W : PacketRequest m n k b =>
      ∃ (near : Set (ComplexSpace n)) (jets : ℕ) (gap : ℝ), RealNeighbourhood C near ∧ 0 ≤ gap ∧
        ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
          (A : ControlledPacketTests F b₁ R₁ ι),
          jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep →
          (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
          ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
            box ⊆ W.ordinary.larger → (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
            O.SlowAfter O.start →
            ∃ far : RateThreshold m, CommonFar A far ∧ Nonempty (RealRays C mark W A O far gap) := by
  obtain ⟨mark, order, power, large, serves, -⟩ := served
  let serve := serves power large le_rfl
  refine ⟨mark, fun T => ⟨serve.ceiling T, serve.ceiling_positive T, fun W jet taylor below => ?_⟩⟩
  obtain ⟨near₁, jets₁, opened, inside, families⟩ := (serve.at T W jet taylor below).startsWith
  obtain ⟨near₂, jets₂, N, slowly⟩ := slow order
  have N' : RealNeighbourhood C (near₁ ∩ near₂) :=
    ⟨opened.inter N.opened, ⟨inside, N.contains⟩, fun x hx => N.real x hx.2⟩
  obtain ⟨jets, gap, gap0, rays⟩ := roomRays_of_orders N' (families.mono inter_subset_left)
    (SlowBackgroundsIn.mono (near := near₂) ⟨jets₂, slowly⟩ inter_subset_right) large anchors
  refine ⟨near₁ ∩ near₂, jets, gap, N', gap0, ?_⟩
  intro n₁ b₁ R₁ ι A jetOrder taylorOrder shorter explicit O box compact fit within range flat
  obtain ⟨far, common, S, -⟩ := rays A jetOrder taylorOrder shorter explicit O box compact fit within range flat
  exact ⟨far, common, ⟨⟨S.actual, S.free_log, S.anchor, S.path_start, S.marks, S.ordinary, S.buffers, S.started, S.before, S.references,
    S.angular, S.taylor, S.seed, S.lifts, S.real_lift, S.levels⟩⟩⟩

/-- The rays of a room as the frame of the chart on the rays. -/
def RoomRays.toRealRays {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far : RateThreshold m}
    (S : RoomRays C mark power W A O far gap) : RealRays C mark W A O far gap :=
  ⟨S.actual, S.free_log, S.anchor, S.path_start, S.marks, S.ordinary, S.buffers, S.started, S.before, S.references, S.angular, S.taylor,
    S.seed, S.lifts, S.real_lift, S.levels⟩

/-- The served family on the rays of a family over paths which follow the explicit rules down to their cuts is carried
by the chart at the power of the service: the points lie after the cuts of their members, and the served tests start
after the points. Source: `02-flags.tex:286–336`; `04-calculus.tex:46–77,663–694,795–855`. -/
theorem RoomRays.chartCarries {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far : RateThreshold m}
    (S : RoomRays C mark power W A O far gap)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) :
    ChartCarries C power S.toRealRays.actual :=
  ⟨fun a => ((explicit a.member).of_freeMarks (S.free_log a) (S.anchor a) (S.marks a) (S.free_reference a)
      (fun l => Hilbert16.CleanRoom.FreePath.monotoneOn_freeReferenceLog _ (explicit a.member).tuned.follows l) (A.test a.member).path_backstep).mono
      ((a.cut.trans (S.started a)).trans_eq (S.actual.test a).geometry_backstep),
    fun a => (S.side_power a).le, S.references, S.taylor⟩

/-- A chart which serves its frame at a given power, with bounded real background jets, serves every request along
far real rays, with the starts of the served tests at the lower ends of the points; the served families are carried by
the chart at that power. Source: `04-calculus.tex:46–77,95–127,223–241,663–694,795–855`. -/
theorem ServesFrame.startingRays {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    (large : 2 < power) (serve : ServesFrame C mark order power) (slow : SlowBackgrounds C)
    (anchors : PacketRegimeWitness C₀) (T : ℕ) (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T)
    (taylor : W.taylorOrder ≤ T) (below : ∀ j, W.maximumJoinEpsilon j ≤ serve.ceiling T j) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ) (gap : ℝ), RealNeighbourhood C near ∧ 0 ≤ gap ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι),
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
          box ⊆ W.ordinary.larger → (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
          O.SlowAfter O.start →
          ∃ far : RateThreshold m, CommonFar A far ∧ ∃ S : RealRays C mark W A O far gap,
            ChartCarries C power S.actual ∧ S.Starts := by
  obtain ⟨near₁, jets₁, opened, inside, families⟩ := (serve.at T W jet taylor below).startsWith
  obtain ⟨near₂, jets₂, N, slowly⟩ := slow order
  have N' : RealNeighbourhood C (near₁ ∩ near₂) :=
    ⟨opened.inter N.opened, ⟨inside, N.contains⟩, fun x hx => N.real x hx.2⟩
  obtain ⟨jets, gap, gap0, rays⟩ := roomRays_of_orders N' (families.mono inter_subset_left)
    (SlowBackgroundsIn.mono (near := near₂) ⟨jets₂, slowly⟩ inter_subset_right) large anchors
  refine ⟨near₁ ∩ near₂, jets, gap, N', gap0, ?_⟩
  intro n₁ b₁ R₁ ι A jetOrder taylorOrder shorter explicit O box compact fit within range flat
  obtain ⟨far, common, S, starts⟩ := rays A jetOrder taylorOrder shorter explicit O box compact fit within range flat
  exact ⟨far, common, S.toRealRays, S.chartCarries fun i => (explicit i).rulesTo, starts⟩

/-- A chart which serves its frame at a given power, with bounded real background jets, serves every request along
far real rays; the served families are carried by the chart at that power.
Source: `04-calculus.tex:46–77,95–127,223–241,663–694,795–855`. -/
theorem ServesFrame.realRays {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    (large : 2 < power) (serve : ServesFrame C mark order power) (slow : SlowBackgrounds C)
    (anchors : PacketRegimeWitness C₀) (T : ℕ) (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T)
    (taylor : W.taylorOrder ≤ T) (below : ∀ j, W.maximumJoinEpsilon j ≤ serve.ceiling T j) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ) (gap : ℝ), RealNeighbourhood C near ∧ 0 ≤ gap ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι),
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
          box ⊆ W.ordinary.larger → (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
          O.SlowAfter O.start →
          ∃ far : RateThreshold m, CommonFar A far ∧ ∃ S : RealRays C mark W A O far gap, ChartCarries C power S.actual := by
  obtain ⟨near, jets, gap, N, gap0, rays⟩ := ServesFrame.startingRays large serve slow anchors T W jet taylor below
  refine ⟨near, jets, gap, N, gap0, fun A jetOrder taylorOrder shorter explicit O box compact fit within range flat => ?_⟩
  obtain ⟨far, common, S, carried, -⟩ := rays A jetOrder taylorOrder shorter explicit O box compact fit within range flat
  exact ⟨far, common, S, carried⟩

/-- A served chart with one neighbourhood for every request carries the served families over the real rays of every
family with strips in that neighbourhood, with the starts of the served tests at the lower ends of the points; the
served families are carried by the chart.
Source: `04-calculus.tex:46–77,663–694,795–855`. -/
theorem JointGrowth.RoomService.realRays {V : ServedChart C} {near : Set (ComplexSpace n)} (service : RoomService V near)
    (anchors : PacketRegimeWitness C₀) (T : ℕ) (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T)
    (taylor : W.taylorOrder ≤ T) (below : ∀ j, W.maximumJoinEpsilon j ≤ service.ceiling T j) :
    ∃ (jets : ℕ) (gap : ℝ), 0 ≤ gap ∧ ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
        box ⊆ W.ordinary.larger → (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
        O.SlowAfter O.start →
        ∃ far : RateThreshold m, CommonFar A far ∧
          ∃ S : RealRays V.chart V.mark W A O far gap, ChartCarries V.chart V.power S.actual ∧ S.Starts := by
  obtain ⟨jets, gap, gap0, rays⟩ := roomRays_of_orders service.neighbourhood (service.servesStartsWith T W jet taylor below)
    (service.slow V.order) V.room anchors
  refine ⟨jets, gap, gap0, ?_⟩
  intro n₁ b₁ R₁ ι A jetOrder taylorOrder shorter explicit O box compact fit within range flat
  obtain ⟨far, common, S, starts⟩ := rays A jetOrder taylorOrder shorter explicit O box compact fit within range flat
  exact ⟨far, common, S.toRealRays, S.chartCarries fun i => (explicit i).rulesTo, starts⟩

/-- The retained packets are read together at the far real points.
Source: `04-calculus.tex:46–77,223–241,588–605,663–694`. -/
def RealRays.listSeed {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far : RateThreshold m}
    (S : RealRays C mark W A O far gap) (X : Fin s → FrameAtom C) (e : Fin s) (a : RealPoint C A O far gap) :
    PacketFlagEvaluation (X e).core (S.actual.test a) :=
  Seed.onFrame (X e).background_frame (X e).logarithm_frame (S.seed a) ((S.seed a).lift true C.firstBand)

/-- One joint response at the far real points of the strip tests over a family.
Source: `04-calculus.tex:46–77,223–241,588–605,663–694`. -/
theorem RealRays.jointReads {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {R : PacketRequest m n k b}
    {X : Fin s → FrameAtom C} {D : DatumFamily X} (receipts : ∀ e, DatumReceipts (D e))
    (Q : RequestSelection D R) {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far : RateThreshold m}
    (S : RealRays C mark Q.working A O far gap)
    (admission : ∀ e, (D e).Admits (Q.requests e) (S.actual.weaken (Q.fits e) (Q.order e))) :
    ∃ late late' : RateThreshold m, CommonFar S.actual late ∧ CommonFar A late' ∧
      JointResponse S.actual X (S.listSeed X) late R (datumGrowth D) ∧
      ∀ a, late'.Ready (A.test a.member).path a.time → ForwardTarget S.actual late a (a.time : ℂ) := by
  classical
  have covers (e : Fin s) : (S.actual.weaken (Q.fits e) (Q.order e)).Covers
      ((D e).plan (Q.requests e)).comparisons :=
    (receipts e).2.2.2.2.covers (Q.requests e) _
  obtain ⟨late, commonLate, response⟩ := Q.respond _ S.actual covers
    (fun e => admitted D Q.fits Q.order S.actual (S.listSeed X) e (admission e))
    (S.listSeed X)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) S.actual.cap_control S.taylor
  have ownCommon : CommonFar S.actual ⟨S.actual.threshold.comparisons.filter
      (fun e => decide (RateGapExpression e.1))⟩ :=
    fun e he => of_decide_eq_true (List.mem_filter.mp he).2
  obtain ⟨late', commonLate', pays⟩ := S.levels _ (commonLate.append ownCommon)
  refine ⟨late, late', commonLate, commonLate', response, fun a ready => ?_⟩
  obtain ⟨here, own⟩ := (RateThreshold.ready_append late _).mp (pays a ready)
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.ofReal_re]
    exact (S.actual.test a).geometry_backstep.symm.le.trans (S.before a).le
  · rw [Complex.ofReal_re]
    exact fun e he shape => own e (List.mem_filter.mpr ⟨he, decide_eq_true shape⟩)
  · rw [Complex.ofReal_re]
    exact here

/-- The served family on the rays is slow on its whole forward range when the strips are slow after starts at most
their own. Source: `04-calculus.tex:46–57,660–664,735–760`. -/
theorem RealRays.slowForward {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far : RateThreshold m}
    (S : RealRays C mark W A O far gap) {start : ι → ℝ} (slow : O.SlowAfter start) (le : ∀ i, start i ≤ O.start i) :
    SlowForward S.actual := by
  obtain ⟨μ, bound⟩ := slow.upTo W.taylorOrder
  refine ⟨μ, fun a j e positive high u late => ?_⟩
  have reference : (S.actual.test a).ordinary.real_reference = O.reference a.member := by
    rw [S.ordinary a, O.test_reference]
  rw [reference]
  refine bound e positive high a.member j u ((le a.member).trans (a.started.trans ((S.started a).trans ?_)))
  rw [(S.actual.test a).geometry_backstep]
  exact late

/-- The served family on the rays of an explicit family is explicit from its working starts.
Source: `02-flags.tex:288–336,429–487`; `04-calculus.tex:795–855`. -/
theorem RealRays.explicitAll {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far : RateThreshold m}
    (S : RealRays C mark W A O far gap)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) :
    ∀ a, ExplicitPath (S.actual.test a).path ((S.actual.test a).workingAnchor - W.backstep) := by
  intro a
  refine ((explicit a.member).of_same (S.free_log a) (S.anchor a)
    ((S.marks a).trans (explicit a.member).free_marks) (S.path_start a) (A.test a.member).path_backstep).mono ?_
  rw [← (S.actual.test a).geometry_backstep]
  exact a.cut.trans (S.started a)

#print axioms ChartFrameServed.realRays
#print axioms RoomRays.chartCarries
#print axioms ServesFrame.startingRays
#print axioms ServesFrame.realRays
#print axioms JointGrowth.RoomService.realRays
#print axioms RealRays.jointReads
#print axioms RealRays.slowForward
#print axioms RealRays.explicitAll

end Hilbert16.CleanRoom

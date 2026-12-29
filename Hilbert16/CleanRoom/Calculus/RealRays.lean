import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.ColumnJets
import Hilbert16.CleanRoom.Calculus.RootChartServed
import Hilbert16.CleanRoom.Calculus.CombinedOldOperands
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.RawSolve
/-! # The frame of a chart at far real points

A chart which serves its frame at trials with matching background jets also serves it along the real
rays of any ordinary strip tests, as soon as the real jets of its backgrounds stay bounded there. The
reference family then takes these jets as its own backgrounds, so no matching is asked of the given
family.
Source: `04-calculus.tex:46–77,95–127,223–241,663–694,795–855`.
-/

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

end Hilbert16.CleanRoom

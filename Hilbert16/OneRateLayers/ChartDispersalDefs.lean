import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.ShapeRepEq
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PacketTestControls
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.AtlasRegime
import Hilbert16.OneRateLayers.Pending.RefinesTrans
import Hilbert16.OneRateLayers.Pending.RegimeTargets
import Hilbert16.Retest.FormalArray
/-!
# Chart dispersals and their packet data

A primitive jet on a flag chart becomes a packet once its raw jet comes with
finite request plans, the coherence of its local determinations, safe-column
responses that keep the paths and anchors of every controlled family, label
growth at constants depending on the smaller request only, and coverage of
the rooms of sufficiently far tests by its raw functions. The controlled
independent tests through every saturated anchor sequence, their
continuations for later requests and the resulting path supply are then
constructed independently of the primitive.

Source: `02-flags.tex:288–774`; `03-separation.tex:62–205,1211–1287,1335–1374`;
`04-calculus.tex:34–158,704–794`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Safe-column responses that keep the working anchors and the paths of the
family (in particular the start of each path) and change its common geometry
controls by amounts common to the family, for every evaluation covering its
demands on the working windows of a threshold made of the family's comparisons.
Responses narrow the rooms on the same paths ("All further fixed-budget
estimates hold eventually at infinity on the same path", 03-separation.tex:106–109).
Source: `03-separation.tex:91–112,149–172`. -/
def AnchoredSafeResponses {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (core : PacketCore Tag F n b) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R) :
    Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (plan R).working ι),
    T.Covers (plan R).comparisons →
    ∀ E : ∀ i, PacketEvaluation core (T.test i),
    (∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), (T.test i).InWindow H z.re →
        (T.test i).CoverAt (E i).domain (E i).backgroundRawDomain z) →
    ∃ response : PacketResponse T E,
      (∀ i u, (response.family.test i).path.start < u →
        response.bounds.threshold.Ready (response.family.test i).path u →
        SafeColumn (response.evaluation i) response.bounds.threshold response.bounds.constant u) ∧
      (∀ i, (response.family.test i).workingAnchor = (T.test i).workingAnchor) ∧
      ∃ (start : ℝ) (polylog buffer : ℕ), ∀ i,
        (response.family.test i).geometry.commonStart ≤ max start (T.test i).geometry.commonStart ∧
        (response.family.test i).geometry.polylogPower ≤ max polylog (T.test i).geometry.polylogPower ∧
        (response.family.test i).geometry.bufferPower ≤ max buffer (T.test i).geometry.bufferPower ∧
        (response.family.test i).path.start = (T.test i).path.start

/-- Responses on every controlled family covering the planned comparisons whose
transitions use the plan's truncations of the primitive and background trees.
Source: `03-separation.tex:91–112,149–172`. -/
def PlannedResponses {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (core : PacketCore Tag F n b) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R)
    (growthBound : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (plan R).working ι),
    T.Covers (plan R).comparisons →
    ∀ E : ∀ i, PacketFlagEvaluation core (T.test i),
    ∃ response : FlagPacketResponse T E,
      (∀ t ht, (response.bounds.transition t ht).truncation = (plan R).truncation t ht) ∧
      (∀ l sign j t ht hmt, (response.bounds.background_transition l sign j t ht hmt).truncation =
        (plan R).backgroundTruncation l sign j t ht hmt) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth response.family response.evaluation L (growthBound L)) ∧
      response.KeepsJoins

/-- Planned responses on the controlled families covering the planned comparisons whose tests
satisfy a room predicate (for a chart dispersal: the chart rooms of its extension), with
transitions using the plan's truncations of the primitive and background trees.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:46–52,128–133`. -/
def PlannedResponsesOn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (core : PacketCore Tag F n b) (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R)
    (rooms : ∀ (R : PacketRequest m n k b) (ι : Type), ControlledPacketTests F b (plan R).working ι → Prop)
    (growthBound : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (plan R).working ι),
    T.Covers (plan R).comparisons → rooms R ι T →
    ∀ E : ∀ i, PacketFlagEvaluation core (T.test i),
    ∃ response : FlagPacketResponse T E,
      (∀ t ht, (response.bounds.transition t ht).truncation = (plan R).truncation t ht) ∧
      (∀ l sign j t ht hmt, (response.bounds.background_transition l sign j t ht hmt).truncation =
        (plan R).backgroundTruncation l sign j t ht hmt) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth response.family response.evaluation L (growthBound L)) ∧
      response.KeepsJoins

/-- Responses on every covering family are responses on the families with any room predicate. -/
theorem PlannedResponses.on {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {core : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R}
    {growthBound : PacketRequest m n k b → ℝ} (h : PlannedResponses core plan growthBound)
    (rooms : ∀ (R : PacketRequest m n k b) (ι : Type), ControlledPacketTests F b (plan R).working ι → Prop) :
    PlannedResponsesOn core plan rooms growthBound :=
  fun R ι T hT _ E => h R ι T hT E

theorem AnchoredSafeResponses.safe {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {core : PacketCore Tag F n b} {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R}
    (h : AnchoredSafeResponses core plan) : SafeResponses core plan := by
  intro R ι T hT E hcov
  obtain ⟨response, hsafe, -⟩ := h R ι T hT E hcov
  exact ⟨response, hsafe⟩

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- The ordinary chart preimage of a test: path points whose ordinary value
lies in a given complex ordinary set. -/
def chartPreimage {R : PacketRequest m n k b} (T : PacketTest F n b R) (U : Set (ComplexSpace n)) :
    Set ℂ :=
  {z | z ∈ T.ordinary.domain ∧ T.ordinary.value z ∈ U}

/-- An evaluation of a chart core along a test whose rooms lie in the ordinary
chart preimage and whose background raw labels are evaluated there by their
global formulas. -/
def ChartBackgroundEvaluation (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (Ev : PacketEvaluation (J.toCore hm) T) :
    Prop :=
  (∀ sign j, (T.geometry.room sign j).domain ⊆ chartPreimage T E.domain) ∧
    ∀ l sign α word z, z ∈ chartPreimage T E.domain →
      (Ev.backgroundRaw l sign α).jet word z =
        complexIndependentJet word ((flagBackgroundRaw E l α).value none) (T.input z)

/-- Label growth of every smaller request on every controlled family of a
finite request containing its growth demands (labels, uses and words), with
chart background evaluations and common coverage of the smaller request’s main jet reads,
at a constant depending only on the smaller request.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,95–109,288–304`. -/
def FamilyLabelGrowth (J : FlagRawJet A word array E) (hm : 0 < m)
    (growthBound : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
    (Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)) (L : PacketRequest m n k b),
    (∀ i, ChartBackgroundEvaluation J hm (Ev i)) → L.GrowthDemandRefines R →
      PacketMainGrowthCoverage Tf Ev L → PacketLabelGrowth Tf Ev L (growthBound L)

/-- Label growth of every smaller request on every controlled family of a
finite request containing its growth demands whose jet order is at least `q` and whose
side weight is at least `w`, on tests with the chart rooms of `E` and with chart
background evaluations, with a common threshold for the smaller request’s main jet reads.
The growth constant depends only on the smaller request.
A controlled family carries the finitely many small real jets the estimates of
its chart read (for a weighted chart the first two); `q` records them, and the
plans of the chart carry them. The estimates of a chart hold on its usable bands with
their required sides, that is on the chart rooms of the tests at a side weight that
`w` records (for a weighted chart `2` plus its extra weight); the plans carry it.
Source: `03-separation.tex:93–103`; `04-calculus.tex:46–60,128–133,288–304`;
`08-mixed.tex:105–115,1285–1297`. -/
def FamilyLabelGrowthFrom (J : FlagRawJet A word array E) (hm : 0 < m) (q : ℕ) (w : ℝ)
    (growthBound : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type) (Tf : ControlledPacketTests F b R ι)
    (Ev : ∀ i, PacketEvaluation (J.toCore hm) (Tf.test i)) (L : PacketRequest m n k b),
    q ≤ R.jetOrder → w ≤ R.minimumSideWeight → (∀ i, ChartTestRooms E (Tf.test i)) →
      (∀ i, ChartBackgroundEvaluation J hm (Ev i)) → L.GrowthDemandRefines R →
        PacketMainGrowthCoverage Tf Ev L → PacketLabelGrowth Tf Ev L (growthBound L)

/-- Growth on every controlled family is growth from every jet order and side weight. -/
theorem FamilyLabelGrowth.growthFrom {J : FlagRawJet A word array E} {hm : 0 < m}
    {growthBound : PacketRequest m n k b → ℝ} {w : ℝ} (h : FamilyLabelGrowth J hm growthBound)
    (q : ℕ) : FamilyLabelGrowthFrom J hm q w growthBound :=
  fun R ι Tf Ev L _ _ _ hEv hL => h R ι Tf Ev L hEv hL

/-- The same threshold covers the main jet reads of a shape representative.
Only the words, labels and occurrences enter these reads.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,288–304. -/
private theorem mainGrowthCoverage_shapeRep {Tag : Type} {P : PacketCore Tag F n b}
    {R L : PacketRequest m n k b} {ι : Type} {Tf : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation P (Tf.test i)} (h : PacketMainGrowthCoverage Tf Ev L) :
    PacketMainGrowthCoverage Tf Ev L.shapeRep := by
  obtain ⟨hl, hu, -, hd⟩ := L.shapeRep_sameShape
  unfold PacketMainGrowthCoverage PacketTest.mainRegion PacketTest.MainDemandAt
  rw [hl, hu, hd]
  exact h

/-- Growth read at the shape representatives (`PacketRequest.shapeRep`): the
constant of a request is that of its representative, so it depends only on the
shape. Source: `03-separation.tex:93–103`; `04-calculus.tex:245–313`. -/
theorem FamilyLabelGrowth.shapeRep {J : FlagRawJet A word array E} {hm : 0 < m}
    {g : PacketRequest m n k b → ℝ} (h : FamilyLabelGrowth J hm g) :
    FamilyLabelGrowth J hm (fun L => g L.shapeRep) :=
  fun R ι Tf Ev L hEv hL cover => PacketLabelGrowth.of_sameShape L.shapeRep_sameShape.symm
    (h R ι Tf Ev L.shapeRep hEv (hL.of_sameShape L.shapeRep_sameShape)
      (mainGrowthCoverage_shapeRep cover))

/-- Growth from a jet order and a side weight, read at the shape representatives. -/
theorem FamilyLabelGrowthFrom.shapeRep {J : FlagRawJet A word array E} {hm : 0 < m} {q : ℕ}
    {w : ℝ} {g : PacketRequest m n k b → ℝ} (h : FamilyLabelGrowthFrom J hm q w g) :
    FamilyLabelGrowthFrom J hm q w (fun L => g L.shapeRep) :=
  fun R ι Tf Ev L hq hw hrooms hEv hL cover => PacketLabelGrowth.of_sameShape L.shapeRep_sameShape.symm
    (h R ι Tf Ev L.shapeRep hq hw hrooms hEv (hL.of_sameShape L.shapeRep_sameShape)
      (mainGrowthCoverage_shapeRep cover))

/-- Constants read at the shape representatives depend only on the shape. -/
theorem shapeRep_comp_sameShape (g : PacketRequest m n k b → ℝ) (R R' : PacketRequest m n k b)
    (h : R.SameGrowthShape R') : g R.shapeRep = g R'.shapeRep :=
  congrArg g (PacketRequest.shapeRep_eq h)

/-- Refinement does not lower the jet order. -/
theorem refines_jetOrder_le {R R' : PacketRequest m n k b} (h : R.Refines R') :
    R.jetOrder ≤ R'.jetOrder :=
  h.2.2.2.2.2.2.2.2.1

/-- The same request with its jet order raised to at least `q`. -/
def raiseRequestJetOrder (R : PacketRequest m n k b) (q : ℕ) : PacketRequest m n k b :=
  { R with jetOrder := max R.jetOrder q }

theorem raiseRequestJetOrder_jetOrder (R : PacketRequest m n k b) (q : ℕ) :
    q ≤ (raiseRequestJetOrder R q).jetOrder :=
  le_max_right _ _

theorem raiseRequestJetOrder_refines (R : PacketRequest m n k b) (q : ℕ) :
    R.Refines (raiseRequestJetOrder R q) :=
  ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h, subset_rfl,
    le_max_left _ _, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩

theorem raiseRequestJetOrder_later {O R : PacketRequest m n k b} (h : LaterRequestExtension O R) (q : ℕ) :
    LaterRequestExtension O (raiseRequestJetOrder R q) := by
  rcases h with ⟨⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm, hjet, htaylor, hback,
    hsmall, hlarge⟩, hepsilon, hsafe, hcollar, hnormal⟩
  exact ⟨⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm, le_max_of_le_left hjet,
    htaylor, hback, hsmall, hlarge⟩, hepsilon, hsafe, hcollar, hnormal⟩

/-- Differentiated bounds on every controlled family of a planned request
itself whose tests carry the chart rooms (`ChartTestRooms`: chart backgrounds
in the band determinations and the room ends), for re-evaluations with the old
lifts whose background raw labels are again the global chart formulas: the
estimates of one finite request hold uniformly on the full forward domains of
its controlled families.
Source: `03-separation.tex:91–112`; `04-calculus.tex:90–158`. -/
def ChartFamilyBounds (J : FlagRawJet A word array E) (hm : 0 < m)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type) (T : ControlledPacketTests F b (plan R).working ι),
    T.Covers (plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
    ∀ Ev : ∀ i, PacketEvaluation (J.toCore hm) (T.test i),
    (∀ i, ChartBackgroundEvaluation J hm (Ev i)) →
    ∃ Ev' : ∀ i, PacketEvaluation (J.toCore hm) (T.test i),
      Nonempty (DifferentiatedPacketBounds T Ev') ∧ (∀ i, (Ev' i).lift = (Ev i).lift) ∧
      ∀ i, ChartBackgroundEvaluation J hm (Ev' i)

/-- Column certificates (`Hilbert16.Blueprint.ChartFrameColumnCertificate`) on
every controlled family of every request `O` refined by a planned working
request, whose tests carry the chart rooms and cover the plan's comparisons,
weakened to the frame overlay of the planned request on `O`
(`PacketRequest.frameOverlay`), for re-evaluations with the old lifts whose
background raw labels are again the global chart formulas: either every ready
column is safe, or finite pole sweeps on the family give, for every small `δ`,
bounds whose safe columns include the `δ`-safe ready columns; the bounds carry
their cross control. It is `ChartFrameColumnStructure` of the chart frame.
Source: `02-flags.tex:842–880`; `03-separation.tex:91–112,149–204`;
`04-calculus.tex:90–158,245–313`. -/
def ChartColumnStructure (J : FlagRawJet A word array E) (hm : 0 < m)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R) : Prop :=
  ∀ (R O : PacketRequest m n k b) (hO : (plan R).working.Refines O) (ι : Type)
    (T : ControlledPacketTests F b O ι),
    T.Covers (plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
    ∀ Ev : ∀ i, PacketEvaluation (J.toCore hm)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i),
    (∀ i, ChartBackgroundEvaluation J hm (Ev i)) →
    ChartFrameColumnCertificate (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) Ev
      (fun _ Ev' => ChartBackgroundEvaluation J hm Ev')

/-- Numerical column certificates (`Hilbert16.Blueprint.NumericalChartFrameColumnCertificate`) on
every controlled family of every request `O` refined by a planned working
request, whose tests carry the chart rooms and cover the plan's comparisons,
weakened to the frame overlay of the planned request on `O`
(`PacketRequest.frameOverlay`), for re-evaluations with the old lifts whose
background raw labels are again the global chart formulas: either every ready
column is safe, or finite pole sweeps on the family give, for every small `δ`,
bounds whose safe columns include the `δ`-safe ready columns; the bounds carry
their cross control. It is `NumericalChartFrameColumnStructure` of the chart frame, retaining the same differentiated bounds and numerical source event.
Source: `02-flags.tex:842–880`; `03-separation.tex:91–112,149–204`;
`04-calculus.tex:90–158,245–313`. -/
def NumericalChartColumnStructure (J : FlagRawJet A word array E) (hm : 0 < m)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R) : Prop :=
  ∀ (R O : PacketRequest m n k b) (hO : (plan R).working.Refines O) (ι : Type)
    (T : ControlledPacketTests F b O ι),
    T.Covers (plan R).comparisons → (∀ i, ChartTestRooms E (T.test i)) →
    ∀ Ev : ∀ i, PacketEvaluation (J.toCore hm)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i),
    (∀ i, ChartBackgroundEvaluation J hm (Ev i)) →
    NumericalChartFrameColumnCertificate (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) Ev
      (fun _ Ev' => ChartBackgroundEvaluation J hm Ev')

/-- The chart jet has the representatives of its main atlas at the
requested owner points, through the side and on the prescribed backward
interval. Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–133. -/
def ChartCovered (J : FlagRawJet A word array E)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (H : RateThreshold m) : Prop :=
  ChartRawCovered J.toPacketAtlas T H

/-- Far rooms of the chart-room tests of each planned request, at common
geometry controls, are covered (`ChartCovered`) beyond a threshold depending
on the request and the controls only.
Source: `04-calculus.tex:90–158` (Assumption calculus-primitive, item 4:
each fixed label extends to every sufficiently vertical preceding good
contour). -/
def ChartCoverage (J : FlagRawJet A word array E) (hm : 0 < m)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R) : Prop :=
  ∀ (R : PacketRequest m n k b) (M : ℝ) (p : ℕ) (ε : VanishingModulus), ∃ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ChartComparison e) ∧
    ∀ (T : PacketTest F n b (plan R).working), ChartTestRooms E T → T.geometry.constant ≤ M →
      T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
      (∀ u, T.geometry.error.value u ≤ ε.value u) → ChartCovered J T H

/-- Every controlled family of a planned request has one coverage threshold.
The family and its common controls are fixed before that threshold.
Source: `04-calculus.tex:46–70,90–158`; `08-mixed.tex:1227–1238`. -/
def ChartFamilyCoverage (J : FlagRawJet A word array E) (hm : 0 < m)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R) : Prop :=
  ∀ (R : PacketRequest m n k b) {ι : Type}
    (Tf : ControlledPacketTests F b (plan R).working ι),
    (∀ i, ChartTestRooms E (Tf.test i)) →
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ i, ChartCovered J (Tf.test i) H

/-- Tests with common finite controls on a fixed ordinary box share a coverage threshold.
The box is fixed before the request; the controls are fixed before the threshold.
Source: `04-calculus.tex:46–70,90–158`; `08-mixed.tex:1232–1237`. -/
def ChartControlledCoverage (J : FlagRawJet A word array E) (hm : 0 < m)
    (box : Set (ComplexSpace n))
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R) : Prop :=
  ∀ (R : PacketRequest m n k b) (M : ℝ) (p : ℕ) (εm : VanishingModulus),
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b (plan R).working,
        Hilbert16.MixedLayers.PacketTestControls E.background box M p εm T →
        ChartTestRooms E T → ChartCovered J T H

/-- Coverage on every request in fit form: one open ordinary box `B` around the germ and one
jet-order floor `p`, chosen with the raw jet, and for each request `R` a side-weight floor `w`,
chosen with the request before any room or family, such that for every ordinary room `O` inside `B` that fits `R` in the jet's own core
(`OrdinaryRoomFits` from the request without items on `O` to `R` with its ordinary domain
requirements cleared: the closure of `O.larger` lies in the coefficient domains of every terminal
label and use that `R` may use and in the core's lists of its items; the requirements are the
domains that preparations of `R` evaluate on, which the chart tests do not read, and a request may
carry any sets there), every controlled family of chart-room tests
of a request of jet order at least `p` whose labels, domain uses and derivatives are among those of
`R`, whose rooms lie in the chart preimage of `O.larger` and whose side weights are at least `w`, is
covered (`ChartCovered`) beyond one threshold for the whole family. Unlike `ChartCoverage`, the tests
need not be tests of a plan. The floor `p` is the order of the ordinary controls the chart's
estimates read (two for the weighted charge charts, whose pole conditions read second-order real
jets of the ordinary reference).
Source: `04-calculus.tex:46–54` (a compact ordinary box in the argument domains of the finitely
many labels, fixed with the finite request; common constants on a controlled family; sufficiently
high finite controls chosen before the family), `08-mixed.tex:118–140` (second-order controls of
the ordinary reference),
`04-calculus.tex:128–134` (each fixed label extends to every sufficiently vertical preceding good
contour; room for an increase of the side parameter); `03-separation.tex:91–98` (ordinary
neighbourhoods shrunk finitely often inside the finitely many domains a request uses). -/
def ChartCoverageAll (J : FlagRawJet A word array E) (hm : 0 < m) : Prop :=
  ∃ B : Set (ComplexSpace n), IsOpen B ∧ (fun j => (b j : ℂ)) ∈ B ∧ ∃ p : ℕ,
    ∀ R : PacketRequest m n k b, ∃ w : ℝ, ∀ O : OrdinaryRoom n b, O.larger ⊆ B →
      OrdinaryRoomFits (J.toCore hm) (PacketRequest.empty O)
        { R with ordinaryDomainRequirements := [] } →
      ∀ R' : PacketRequest m n k b, R'.labels ⊆ R.labels →
        (∀ u ∈ R'.domainUses, u ∈ R.domainUses) → R'.derivatives ⊆ R.derivatives →
        p ≤ R'.jetOrder →
        ∀ {ι : Type} (Tf : ControlledPacketTests F b R' ι), (∀ i, ChartTestRooms E (Tf.test i)) →
          (∀ i sign j,
            ((Tf.test i).geometry.room sign j).domain ⊆ chartPreimage (Tf.test i) O.larger) →
          (∀ i, w ≤ (Tf.test i).geometry.sideWeight) →
          ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
            ∀ i, ChartCovered J (Tf.test i) H

/-- A chart dispersal: a raw jet on a flag chart with finite request plans
(no numerical comparisons, later extensions preserved, a room inside a planned room kept by a
later request that it fits, and fitting that request's plan too), coherence,
packet responses, bounds on the controlled families with chart rooms themselves,
family label growth, room coverage of the planned requests, and room coverage of the controlled
families of every request with rooms in one fixed box that fit the request and above a side-weight
floor chosen per request.
Source: `03-separation.tex:62–205,1146–1162`; `04-calculus.tex:34–158,223–241,288–304`. -/
structure ChartDispersal (A : PrimitiveFlagMap model C) (word : List (Fin a))
    (array : PairedArray m n b) (E : FlagChartExtension C) extends FlagRawJet A word array E where
  nodes_pos : 0 < m
  /-- Cutoff rules have the same value function at every retained representative.
  Source: `03-separation.tex:174–204`; `04-calculus.tex:90–127`. -/
  cutoff_values : ∀ c r s, (cutoff c).value r = (cutoff c).value s
  /-- Every cutoff lift has a representative whose domain contains every other representative
  domain. Source: `03-separation.tex:174–204`; `04-calculus.tex:90–127`. -/
  cutoff_tags : ∀ c (t : FlagLift F), ∃ r, (cutoff c).tag r = t ∧
    ∀ s, (cutoff c).domain s ⊆ (cutoff c).domain r
  /-- A fixed ordinary box containing the planned ordinary rooms, before any finite request.
  Source: `04-calculus.tex:46–77,90–158`. -/
  coverageBox : Set (ComplexSpace n)
  coverageBox_open : IsOpen coverageBox
  coverageBox_germ : (fun j => (b j : ℂ)) ∈ coverageBox
  plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (toFlagRawJet.toCore nodes_pos) R
  plan_joins : ∀ R, (plan R).working.retainedJoins = R.retainedJoins
  /-- The chart's plan keeps all items already paid at the selected joins.
  Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313. -/
  plan_held : PreparationKeepsHeld (toFlagRawJet.toCore nodes_pos) (fun R => (plan R).working)
  ordinary_room : ∀ R t, (fun j => (t j : ℂ)) ∈ (plan R).working.ordinary.larger →
    t ∈ (toFlagRawJet.toCore nodes_pos).ordinaryDomain
  ordinary_chart : ∀ R, (plan R).working.ordinary.larger ⊆ E.domain
  /-- The closed ordinary room of every plan lies in the domain of the
  background coefficients. Source: 04-calculus.tex:46–53,141–158. -/
  ordinary_chart_closure : ∀ R, closure (plan R).working.ordinary.larger ⊆ E.domain
  plan_coverageBox : ∀ R, (plan R).working.ordinary.larger ⊆ coverageBox
  coherenceOrder : ℕ
  coherence : PacketCoherence (toFlagRawJet.toCore nodes_pos) coherenceOrder plan
  plan_comparisons : ∀ R, (plan R).comparisons = []
  plan_later : ∀ O R, LaterRequestExtension O R → LaterRequestExtension O (plan R).working
  /-- A later request of a planned request whose ordinary room lies in the planned room and fits
  it there (`OrdinaryRoomFits` at the planned request with that room) is planned on that same
  room: the chart plans plan on the request's room whenever the coefficients they read are
  analytic around it. With `R'.ordinary = (plan R₀).working.ordinary` this is the kept room of a
  successor; a smaller room is the room of a same-path rebase.
  Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–77`. -/
  plan_keeps : ∀ R₀ R', LaterRequestExtension (plan R₀).working R' →
    R'.ordinary.larger ⊆ (plan R₀).working.ordinary.larger →
    OrdinaryRoomFits (toFlagRawJet.toCore nodes_pos) ((plan R₀).working.withRoom R'.ordinary) R' →
    (plan R').working.ordinary = R'.ordinary
  /-- For such a request the chart plan adds no requirement that its room does not fit: the
  room fits the planned request as it fits the request itself (the plan's labels beyond the
  planned request are those of the request or children of its new transitions below their
  budgets, its ordinary domain requirements are the request's, and a chart core lists no item
  domains). Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:46–77,101–158`. -/
  plan_fits : ∀ R₀ R', LaterRequestExtension (plan R₀).working R' →
    R'.ordinary.larger ⊆ (plan R₀).working.ordinary.larger →
    OrdinaryRoomFits (toFlagRawJet.toCore nodes_pos) ((plan R₀).working.withRoom R'.ordinary) R' →
    OrdinaryRoomFits (toFlagRawJet.toCore nodes_pos) ((plan R₀).working.withRoom R'.ordinary)
      (plan R').working
  /-- A chart plan adds no transition. A terminal label the plan adds, other than the
  label of a domain use the request already lists, is a window child, below the
  budget, of a transition of the request, on this core's tree at that transition's
  prefix or on a background tree at the zero prefix. A terminal domain use the plan
  adds is such a child or a fixed use of every plan.
  Source: `04-calculus.tex:34–39,147–158`; `03-separation.tex:91–112`. -/
  plan_items :
    ∀ R : PacketRequest m n k b,
      (∀ t ∈ (plan R).working.transitions, t ∈ R.transitions) ∧
      (∀ x ∈ (plan R).working.labels, x ∉ R.labels →
        x.2.1 = Fin.last m →
        (∀ u ∈ R.domainUses, (u.sign, u.label) ≠ x) →
        ∃ t ∈ R.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
          ((t.sign = x.1 ∧
              a ∈ (toFlagRawJet.toCore nodes_pos).tree.children x.1 t.band t.prefixValues ∧
              x.2 = PacketLabel.child t.band t.prefixValues a) ∨
            ∃ j l : Fin m,
              a ∈ ((toFlagRawJet.toCore nodes_pos).backgroundAtlas l).tree.children x.1 j 0 ∧
              x.2 = PacketLabel.child j 0 a)) ∧
      (∀ u ∈ (plan R).working.domainUses, u ∉ R.domainUses →
        u.label.1 = Fin.last m →
        (∀ L, u ∈ (plan L).working.domainUses) ∨
        ∃ t ∈ R.transitions, ∃ a : ℝ, a < max 0 t.budget + 1 ∧
          ((t.sign = u.sign ∧
              a ∈ (toFlagRawJet.toCore nodes_pos).tree.children u.sign t.band t.prefixValues ∧
              u.label = PacketLabel.child t.band t.prefixValues a) ∨
            ∃ j l : Fin m,
              a ∈ ((toFlagRawJet.toCore nodes_pos).backgroundAtlas l).tree.children u.sign j 0 ∧
              u.label = PacketLabel.child j 0 a))
  growthBound : PacketRequest m n k b → ℝ
  /-- The growth constants read only the shape of a request. Source: `03-separation.tex:93–103`;
  `04-calculus.tex:245–313`. -/
  growthBound_sameShape : ∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' →
    growthBound R = growthBound R'
  /-- Planned responses on the controlled families whose tests carry the chart rooms
  (`04-calculus.tex:46–52,128–133`). -/
  planned : PlannedResponsesOn (toFlagRawJet.toCore nodes_pos) plan
    (fun _ _ T => ∀ i, ChartTestRooms E (T.test i)) growthBound
  chart_bounds : ChartFamilyBounds toFlagRawJet nodes_pos plan
  columnStructure : NumericalChartColumnStructure toFlagRawJet nodes_pos plan
  /-- The jet order the chart's estimates read on controlled families; the plans carry it. -/
  growthJetOrder : ℕ := 0
  plan_growthJetOrder : ∀ R, growthJetOrder ≤ (plan R).working.jetOrder := by
    intro _; exact Nat.zero_le _
  /-- The side weight the chart's estimates read on controlled families; the plans carry it. -/
  growthSideWeight : ℝ := 0
  plan_growthSideWeight : ∀ R, growthSideWeight ≤ (plan R).working.minimumSideWeight := by
    intro _; exact (PacketRequest.minimumSideWeight_positive _).le
  growth : FamilyLabelGrowthFrom toFlagRawJet nodes_pos growthJetOrder growthSideWeight growthBound
  /-- A common coverage threshold for each controlled family, before cutting its rooms. -/
  family_coverage : ChartFamilyCoverage toFlagRawJet nodes_pos plan
  /-- Coverage at common finite controls on the fixed ordinary box. -/
  coverage : ChartControlledCoverage toFlagRawJet nodes_pos coverageBox plan
  /-- Coverage of the controlled families of every request inside a given one of jet order at least
  one fixed floor, with rooms inside one fixed box that fit the request, above a side-weight floor
  chosen per request (`ChartCoverageAll`). Source: `04-calculus.tex:46–54,128–134`; `03-separation.tex:91–98`. -/
  coverage_chart : ChartCoverageAll toFlagRawJet nodes_pos

namespace ChartDispersal

/-- The packet core of a chart dispersal. -/
abbrev core (X : ChartDispersal A word array E) : PacketCore (FlagLift F) F n b :=
  X.toFlagRawJet.toCore X.nodes_pos

end ChartDispersal

end Hilbert16.OneRateLayers

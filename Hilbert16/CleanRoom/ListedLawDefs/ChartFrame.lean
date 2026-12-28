import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.RequestRooms.AngularRooms
/-! # Definitions of the service of the frame

The definitions of `Hilbert16.CleanRoom.Calculus.ChartFrame` which the law of a list reads: the strip tests, the trials
of a chart at the points of a reference family, one serving of the frame on them, and the property that a chart serves
its frame along controlled families. They stand below the joint law (`Hilbert16.CleanRoom.JointLaw`), so that the law of
a list can be named there. The theorems about them stay in `Hilbert16.CleanRoom.Calculus.ChartFrame`; the one theorem
here (`StripTests.SlowAfter.reindex`) is read by the selected trials (`FrameTrials.reindex`).
Source: `04-calculus.tex:46–77,95–127,223–241,663–694,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The marks of the first band are the real determination of the chart at every real input.
Source: `02-flags.tex:305–336`; `04-calculus.tex:95–109,675–687`. -/
def FirstMarks (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) : Prop :=
  ∀ φ sign x, x ∈ C.realDomain → mark φ sign C.firstBand = C.realLift x

/-- Ordinary tests which are holomorphic on one common strip, with common bounds there. The
functions do not depend on the order of a finite request.
Source: `04-calculus.tex:46–57,695–786`. -/
structure StripTests (n : ℕ) (b : Space n) (ι : Type) where
  width : ℝ
  width_positive : 0 < width
  value : ι → ℂ → ComplexSpace n
  reference : ι → ℝ → Space n
  start : ι → ℝ
  test : ∀ N : ℕ, ι → OrdinaryTest n b N
  test_value : ∀ N i, (test N i).value = value i
  test_reference : ∀ N i, (test N i).real_reference = reference i
  test_start : ∀ N i, (test N i).start = start i
  test_domain : ∀ N i, (test N i).domain = interpolationStrip width
  test_width : ∀ N i, (test N i).halfWidth = width
  bound : ℝ
  bound_positive : 0 < bound
  value_bound : ∀ i z, z ∈ interpolationStrip width → ‖value i z‖ ≤ bound
  slope_bound : ∀ i z, z ∈ interpolationStrip width → ‖deriv (value i) z‖ ≤ bound
  jetBound : ℕ → ℝ
  jet_bound : ∀ i j a (u : ℝ), ‖realJet a (fun v => (reference i v j : ℂ)) u‖ ≤ jetBound a

/-- Selected members of a family of strip tests. -/
def StripTests.reindex {ι κ : Type} (O : StripTests n b ι) (index : κ → ι) : StripTests n b κ where
  width := O.width
  width_positive := O.width_positive
  value a := O.value (index a)
  reference a := O.reference (index a)
  start a := O.start (index a)
  test N a := O.test N (index a)
  test_value N a := O.test_value N (index a)
  test_reference N a := O.test_reference N (index a)
  test_start N a := O.test_start N (index a)
  test_domain N a := O.test_domain N (index a)
  test_width N a := O.test_width N (index a)
  bound := O.bound
  bound_positive := O.bound_positive
  value_bound a := O.value_bound (index a)
  slope_bound a := O.slope_bound (index a)
  jetBound := O.jetBound
  jet_bound a := O.jet_bound (index a)

/-- The positive real jets of the tests are at most one vanishing modulus for each order from the given starts on, on
the whole forward range: no window about anchors. Source: `04-calculus.tex:46–57,660–664,735–760`. -/
def StripTests.SlowAfter {ι : Type} (O : StripTests n b ι) (start : ι → ℝ) : Prop :=
  ∀ a : ℕ, 0 < a → ∃ small : VanishingModulus, ∀ i j (u : ℝ), start i ≤ u →
    ‖realJet a (fun v => (O.reference i v j : ℂ)) u‖ ≤ small.value u

theorem StripTests.SlowAfter.reindex {ι κ : Type} {O : StripTests n b ι} {start : ι → ℝ} (h : O.SlowAfter start)
    (index : κ → ι) : (O.reindex index).SlowAfter (fun a => start (index a)) := by
  intro a positive
  obtain ⟨small, bound⟩ := h a positive
  exact ⟨small, fun i => bound (index i)⟩

/-- The real input of an ordinary reference over a free path.
Source: `04-calculus.tex:36–57,795–811`. -/
def freePathInput (P : FreePath F) (x : ℝ → Space n) (t : ℝ) : Space (n + k) :=
  Fin.append (x t) (fun j => (Complex.exp (P.freeLog t j)).re)

/-- Trials of a chart at points of a reference family. Each trial has its own point in the
usable band of its reference member and its own ordinary test, and it runs over the free path of
that member. Its start lies before the point, and from there on its real input is in the real
room of the chart. Its positive jets are at most one vanishing modulus from its start on. At the point the
real backgrounds of the chart along the trial have the prescribed finite jets of the reference
backgrounds. The reference family may belong to another
ordinary point and to a chart with other backgrounds.
Source: `04-calculus.tex:46–77,223–241,663–694,695–709,795–855,927–939`. -/
structure FrameTrials (C : PacketCore Tag F n b) (near : Set (ComplexSpace n)) (order : ℕ)
    {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι) where
  tests : StripTests n b ι
  box : Set (ComplexSpace n)
  box_compact : IsCompact box
  box_near : box ⊆ near
  range : ∀ i, MapsTo (tests.value i) (interpolationStrip tests.width) box
  sign : ι → Bool
  band : ι → Fin m
  point : ι → ℂ
  usable : ∀ i, point i ∈ usablePacketBand (A.test i) (sign i) (band i)
  upward : ∀ i, 0 ≤ signedHeight (sign i) (point i)
  start : ι → ℝ
  start_before : ∀ i, start i < (point i).re
  start_after : ∀ i, (A.test i).workingAnchor - R₁.backstep ≤ start i
  tests_started : ∀ i, tests.start i ≤ start i
  slow : tests.SlowAfter start
  real_room : ∀ i (t : ℝ), start i < t →
    freePathInput (A.test i).path (tests.reference i) t ∈ C.realDomain
  background_jets : ∀ i l a, a ≤ order →
    realJet a (fun t => (C.realBackgroundFunction
      (freePathInput (A.test i).path (tests.reference i) t) l : ℂ)) (point i).re =
        realJet a (fun t => ((A.test i).path.referenceBackground t l : ℂ)) (point i).re

/-- Selected trials over the selected reference members. -/
def FrameTrials.reindex {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι κ : Type}
    {A : ControlledPacketTests F b₁ R₁ ι} (X : FrameTrials C near order A) (index : κ → ι) :
    FrameTrials C near order (A.reindex index) where
  tests := X.tests.reindex index
  box := X.box
  box_compact := X.box_compact
  box_near := X.box_near
  range a := X.range (index a)
  sign a := X.sign (index a)
  band a := X.band (index a)
  point a := X.point (index a)
  usable a := X.usable (index a)
  upward a := X.upward (index a)
  start a := X.start (index a)
  start_before a := X.start_before (index a)
  start_after a := X.start_after (index a)
  tests_started a := X.tests_started (index a)
  slow := X.slow.reindex index
  real_room a := X.real_room (index a)
  background_jets a := X.background_jets (index a)

/-- A trial leads its start by a step at a threshold: it starts more than the step after the cut of its member, the
threshold is ready a step before its start and at its start, and from a step before its start on its real input lies
in the real room and all trials are slow at one modulus of each order.
Source: `02-flags.tex:305–336`; `04-calculus.tex:46–77,223–241,663–694,795–855`. -/
def FrameTrials.LeadsBy {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} (X : FrameTrials C near order A)
    (far : RateThreshold m) (step : ℝ) (i : ι) : Prop :=
  (A.test i).workingAnchor - R₁.backstep < X.start i - step ∧ far.Ready (A.test i).path (X.start i - step) ∧
    far.Ready (A.test i).path (X.start i) ∧ X.tests.SlowAfter (fun i => X.start i - step) ∧
    ∀ t : ℝ, X.start i - step < t → freePathInput (A.test i).path (X.tests.reference i) t ∈ C.realDomain

/-- A trial is served at a threshold with a lead: the threshold is ready at its point, and either its start lies past the
cut of its member, the threshold is ready there and its point lies more than the lead past it, or it leads its start by a
step at least the lead.
Source: `02-flags.tex:305–336`; `04-calculus.tex:46–77,223–241,663–694,795–855`. -/
def FrameTrials.ServedWith {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} (X : FrameTrials C near order A)
    (far : RateThreshold m) (lead : ℝ) (i : ι) : Prop :=
  far.Ready (A.test i).path (X.point i).re ∧
    (((A.test i).workingAnchor - R₁.backstep < X.start i ∧ far.Ready (A.test i).path (X.start i) ∧
        X.start i + lead < (X.point i).re) ∨
      ∃ step : ℝ, lead ≤ step ∧ X.LeadsBy far step i)

/-- The first derivative of a function at an input vanishes in the free directions of the nodes before a band and is at
most `K exp (K f)` in the others. Source: `04-calculus.tex:110–127,197–213,944–963`. -/
def GrowthAt (F : FlagSignature m k) {d : ℕ} (h : ComplexSpace (d + k) → ℂ) (x : ComplexSpace (d + k)) (j : Fin m)
    (K f : ℝ) : Prop :=
  DifferentiableAt ℝ h x ∧
    (∀ v : ComplexSpace (d + k), (∀ a, v (Fin.castAdd k a) = 0) → (∀ l, j ≤ F.freeNode l → v (Fin.natAdd d l) = 0) →
      fderiv ℝ h x v = 0) ∧
    ∀ v : ComplexSpace (d + k), (∀ l, F.freeNode l < j → v (Fin.natAdd d l) = 0) →
      ‖fderiv ℝ h x v‖ ≤ K * Real.exp (K * f) * ‖v‖

/-- The complex input of a trial at its point. -/
def FrameTrials.input {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} (X : FrameTrials C near order A)
    (i : ι) : ComplexSpace (n + k) :=
  Fin.append (X.tests.value i (X.point i)) fun l => Complex.exp ((A.test i).path.freeLog (X.point i) l)

/-- A family carries the actual real backgrounds of the chart along its worked rays.
Source: `02-flags.tex:659–697,729–772`; `04-calculus.tex:46–77,795–797`. -/
def FrameReferences (C : PacketCore Tag F n b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) : Prop :=
  ∀ i (t : ℝ), (A.test i).workingAnchor - W.backstep < t →
    packetRealSourcePath (A.test i) t ∈ C.realDomain ∧
      (A.test i).path.referenceBackground t =
        C.realBackgroundFunction (packetRealSourcePath (A.test i) t)

/-- One evaluation of the backgrounds and logarithms of the chart on a family of trials. The
actual family keeps the free paths and the ordinary tests. Its real backgrounds, its rooms and its
determinations are those of the chart. It starts before the points of the trials and has them in
its usable bands, where its real logarithms and rates are those of the reference. A point above the
lower edge of a good collar of the reference lies above the whole collar in the actual rooms, so
that it stays in its band when the collars are narrowed later. The join angles, the marks of the free nodes
and the side power do not depend on the trials, so two servings of one path have the same joins.
The lifts are functions of the free path, and the first band has the real lift. The own logarithm of the band of
every trial grows at its input with one constant of the serving: its first derivative vanishes in the free directions
of the nodes before the band and is at most `K exp (K f)` in the others.
Source: `02-flags.tex:348–364,659–697`; `03-separation.tex:106–112,191–205`;
`04-calculus.tex:46–77,93–122,223–241,795–855`. -/
structure FrameServing (C : PacketCore Tag F n b)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (power : ℝ) {near : Set (ComplexSpace n)} {order : ℕ}
    (W : PacketRequest m n k b) {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    {A : ControlledPacketTests F b₁ R₁ ι} (X : FrameTrials C near order A) where
  actual : ControlledPacketTests F b W ι
  free_log : ∀ i, (actual.test i).path.freeLog = (A.test i).path.freeLog
  anchor : ∀ i, (actual.test i).path.anchor = (A.test i).path.anchor
  marks : ∀ i, (actual.test i).path.uncappedAnchor = freeMarks (A.test i).path
  free_reference : ∀ i l, (actual.test i).path.referenceLog (F.freeNode l) = (A.test i).path.referenceLog (F.freeNode l)
  joins : ∀ i, (actual.test i).geometry.epsilon = W.maximumJoinEpsilon
  side_power : ∀ i, (actual.test i).geometry.sidePower = power
  buffers : ∀ i, (actual.test i).geometry.bufferPower ≤ 8
  ordinary : ∀ i, (actual.test i).ordinary = X.tests.test W.jetOrder i
  started : ∀ i, X.start i ≤ (actual.test i).geometry.commonStart
  before : ∀ i, (actual.test i).geometry.commonStart < (X.point i).re
  references : FrameReferences C actual
  logarithm_eq : ∀ i l, (actual.test i).path.referenceLog l (X.point i).re =
    (A.test i).path.referenceLog l (X.point i).re
  rate_eq : ∀ i l, (actual.test i).path.rate l (X.point i).re = (A.test i).path.rate l (X.point i).re
  usable : ∀ i, X.point i ∈ usablePacketBand (actual.test i) (X.sign i) (X.band i)
  clear : ∀ i p, ((A.test i).geometry.room (X.sign i) p).good (X.point i).re -
      ((A.test i).geometry.room (X.sign i) p).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i) →
    ((actual.test i).geometry.room (X.sign i) p).good (X.point i).re +
      ((actual.test i).geometry.room (X.sign i) p).collarWidth (X.point i).re < signedHeight (X.sign i) (X.point i)
  ready : ∀ i, RateReady actual.threshold (actual.test i).path (X.point i).re
  angular : actual.InAngularRooms
  taylor : Nonempty (OrdinaryTaylorControl actual W.taylorOrder)
  seed : ∀ i, PacketFlagEvaluation C (actual.test i)
  lifts : ∀ i, (seed i).lift = mark (A.test i).path.freeLog
  real_lift : ∀ i sign (t : ℝ), (actual.test i).workingAnchor - W.backstep < t →
    (seed i).lift sign C.firstBand = C.realLift (packetRealSourcePath (actual.test i) t)
  growth : ℝ
  growth_pos : 0 < growth
  grows : ∀ i (r : RepresentativeAt (C.logarithm (X.sign i) (X.band i) (X.band i))
      (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i)),
    GrowthAt F ((C.logarithm (X.sign i) (X.band i) (X.band i)).value r.representative) (X.input i) (X.band i) growth
      ((A.test i).path.referenceLog (X.band i) (X.point i).re)

/-- The service of a chart with given determinations, order and side power, on the trials at the points of every
controlled family with free paths explicit from their cuts. The reference rooms have a smaller side power, which leaves room for the
different backgrounds. For each bound of the orders one positive ceiling of the angles is fixed, and the requests with
orders at most the bound and angles below it are served. Every such request fixes a neighbourhood of the ordinary point which holds the boxes of the
trials, the side weight and the orders asked of the reference family, whose join angles are at most a quarter of the ceilings of the
request, at the retained joins as well. After the reference family and its trials one common threshold in the
numerical rates and gaps is chosen, and the trials at all points beyond it are served together. The served paths start
no later than the reference paths. A lead is fixed with the request: the served trials have their points more than the
lead past their starts or lead their starts by a step at least the lead (`FrameTrials.ServedWith`), and a trial which
leads its start by a step at least the lead (`FrameTrials.LeadsBy`) is served from its start on.
Source: `02-flags.tex:305–336,659–697,729–774`; `03-separation.tex:91–98`;
`04-calculus.tex:36–77,95–127,128–134,223–241,494–537,663–694,795–855,927–939`. -/
def ServesTrialsAt (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag)
    (order : ℕ) (power : ℝ) (near : Set (ComplexSpace n)) (jets : ℕ) (W : PacketRequest m n k b) (side lead : ℝ) :
    Prop :=
  ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι),
    side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
    jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
    (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
    ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
    ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
      X.box ⊆ W.ordinary.larger → ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ (κ : Type) (index : κ → ι),
          (∀ a, X.ServedWith far lead (index a)) →
          ∃ S : FrameServing C mark power W (X.reindex index),
            (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
            ∀ step : ℝ, lead ≤ step → ∀ a, X.LeadsBy far step (index a) →
              (S.actual.test a).geometry.commonStart = X.start (index a)

/-- The service of the frame of one request: the service of `ServesTrialsAt` in an open neighbourhood of the ordinary
point, at a number of jets, with a lead fixed with the class of the request: the orders, the rooms and the words of a
request are fixed before the ceiling of its angles, and the same lead serves every request which agrees with it before
the ceiling (`PacketRequest.SameBeforeCeiling`) and has its angles at most those of the request, at every backstep and
side weight, with a neighbourhood, a side weight and a number of jets fixed with that request.
Source: `02-flags.tex:305–336,659–697,729–774`; `03-separation.tex:91–98,191–204`;
`04-calculus.tex:36–77,95–127,128–134,223–241,494–537,663–694,795–855,927–939`. -/
def ServesFrameAt (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag)
    (order : ℕ) (power : ℝ) (W : PacketRequest m n k b) : Prop :=
  ∃ lead : ℝ, 0 ≤ lead ∧ ∀ W' : PacketRequest m n k b, W.SameBeforeCeiling W' →
    (∀ j, W'.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
    ∃ (near : Set (ComplexSpace n)) (side : ℝ) (jets : ℕ), IsOpen near ∧ complexify b ∈ near ∧
      ServesTrialsAt C mark order power near jets W' side lead

/-- A request at its own backstep is the request. -/
theorem withBackstep_own (W : PacketRequest m n k b) : W.withBackstep W.backstep le_rfl = W := by
  cases W
  rfl

/-- A request at a larger backstep agrees with it before the ceiling. -/
theorem sameBeforeCeiling_withBackstep (W : PacketRequest m n k b) (back : ℝ) (longer : W.backstep ≤ back) :
    W.SameBeforeCeiling (W.withBackstep back longer) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The service of the frame of a request serves it at every backstep at least its own with one lead. -/
theorem ServesFrameAt.backsteps {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {W : PacketRequest m n k b} (h : ServesFrameAt C mark order power W) :
    ∃ lead : ℝ, 0 ≤ lead ∧ ∀ (back : ℝ) (longer : W.backstep ≤ back),
      ∃ (near : Set (ComplexSpace n)) (side : ℝ) (jets : ℕ), IsOpen near ∧ complexify b ∈ near ∧
        ServesTrialsAt C mark order power near jets (W.withBackstep back longer) side lead := by
  obtain ⟨lead, lead0, serve⟩ := h
  exact ⟨lead, lead0, fun back longer => serve _ (sameBeforeCeiling_withBackstep W back longer) fun _ => le_rfl⟩

/-- The service of the frame of a request serves the request itself. -/
theorem ServesFrameAt.self {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {W : PacketRequest m n k b} (h : ServesFrameAt C mark order power W) :
    ∃ (lead : ℝ) (near : Set (ComplexSpace n)) (side : ℝ) (jets : ℕ), 0 ≤ lead ∧ IsOpen near ∧ complexify b ∈ near ∧
      ServesTrialsAt C mark order power near jets W side lead := by
  obtain ⟨lead, lead0, serve⟩ := h
  obtain ⟨near, side, jets, opened, contains, families⟩ :=
    serve W (PacketRequest.SameBeforeCeiling.refl W) fun _ => le_rfl
  exact ⟨lead, near, side, jets, lead0, opened, contains, families⟩

/-- The service of the frame: for each bound of the orders one positive ceiling of the angles is fixed, and every
request with orders at most the bound and angles below the ceiling is served. -/
def ServesFrame (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag)
    (order : ℕ) (power : ℝ) : Prop :=
  OrderCeilings (ServesFrameAt C mark order power)

/-- A chart serves with the same determinations and order at every allowed side power. -/
def ServesFramePowers (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag)
    (order : ℕ) (upper : ℝ) : Prop :=
  ∀ power : ℝ, 2 < power → power ≤ upper → ServesFrame C mark order power

/-- The chart serves its frame on the trials at the points of every controlled family with tuned
free paths. The determination of a band is fixed by the free path, before the request and the family.
The order of the common real jets and the side power of the chart belong to the chart; the neighbourhood of the
ordinary point which holds the trials may depend on the request.
Source: `02-flags.tex:305–336,659–697,729–774`; `03-separation.tex:91–98`;
`04-calculus.tex:36–77,95–127,223–241,663–694,795–855,927–939`. -/
def ChartFrameServed (C : PacketCore Tag F n b) : Prop :=
  ∃ (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ),
    2 < power ∧ ServesFramePowers C mark order power ∧ FirstMarks C mark

end Hilbert16.CleanRoom

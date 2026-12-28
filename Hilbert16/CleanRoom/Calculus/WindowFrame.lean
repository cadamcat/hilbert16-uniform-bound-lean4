import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedWindowTrialData
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Serving on fixed strips with small jets on the path-anchor windows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Trials of a controlled family with small positive jets on its original
path-anchor windows. Background agreement is required through the finite
identifying order at the trial points.
Source: `04-calculus.tex:48–57,663–673,795–855`. -/
structure WindowFrameTrials (C : PacketCore Tag F n b) (near : Set (ComplexSpace n)) (order : ℕ)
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
  slow : tests.SlowAbout (fun i => (A.test i).path.anchor) start
  real_room : ∀ i (t : ℝ), start i < t →
    freePathInput (A.test i).path (tests.reference i) t ∈ C.realDomain
  background_jets : ∀ i l a, a ≤ order →
    realJet a (fun t => (C.realBackgroundFunction
      (freePathInput (A.test i).path (tests.reference i) t) l : ℂ)) (point i).re =
        realJet a (fun t => ((A.test i).path.referenceBackground t l : ℂ)) (point i).re

/-- Selected trials over the selected reference members. -/
def WindowFrameTrials.reindex {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι κ : Type}
    {A : ControlledPacketTests F b₁ R₁ ι} (X : WindowFrameTrials C near order A) (index : κ → ι) :
    WindowFrameTrials C near order (A.reindex index) where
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
in the real room and the trials are slow on the original anchor windows.
Source: `02-flags.tex:305–336`; `04-calculus.tex:46–77,223–241,663–694,795–855`. -/
def WindowFrameTrials.LeadsBy {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} (X : WindowFrameTrials C near order A)
    (far : RateThreshold m) (step : ℝ) (i : ι) : Prop :=
  (A.test i).workingAnchor - R₁.backstep < X.start i - step ∧ far.Ready (A.test i).path (X.start i - step) ∧
    far.Ready (A.test i).path (X.start i) ∧ X.tests.SlowAbout (fun i => (A.test i).path.anchor) (fun i => X.start i - step) ∧
    ∀ t : ℝ, X.start i - step < t → freePathInput (A.test i).path (X.tests.reference i) t ∈ C.realDomain

/-- A trial is served at a threshold with a lead: the threshold is ready at its point, and either its start lies past the
cut of its member, the threshold is ready there and its point lies more than the lead past it, or it leads its start by a
step at least the lead.
Source: `02-flags.tex:305–336`; `04-calculus.tex:46–77,223–241,663–694,795–855`. -/
def WindowFrameTrials.ServedWith {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} (X : WindowFrameTrials C near order A)
    (far : RateThreshold m) (lead : ℝ) (i : ι) : Prop :=
  far.Ready (A.test i).path (X.point i).re ∧
    (((A.test i).workingAnchor - R₁.backstep < X.start i ∧ far.Ready (A.test i).path (X.start i) ∧
        X.start i + lead < (X.point i).re) ∨
      ∃ step : ℝ, lead ≤ step ∧ X.LeadsBy far step i)

/-- A lead by a step at a threshold is a lead at every threshold which is ready wherever it is. -/
theorem WindowFrameTrials.LeadsBy.mono {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}
    {X : WindowFrameTrials C near order A} {far far' : RateThreshold m} {step : ℝ} {i : ι} (h : X.LeadsBy far step i)
    (use : ∀ (P : FreePath F) (u : ℝ), far.Ready P u → far'.Ready P u) : X.LeadsBy far' step i :=
  ⟨h.1, use _ _ h.2.1, use _ _ h.2.2.1, h.2.2.2⟩

/-- A lead by a step at a threshold is a lead at every threshold whose comparisons are among its comparisons. -/
theorem WindowFrameTrials.LeadsBy.weaken {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}
    {X : WindowFrameTrials C near order A} {far far' : RateThreshold m} {step : ℝ} {i : ι} (h : X.LeadsBy far step i)
    (sub : ∀ e ∈ far'.comparisons, e ∈ far.comparisons) : X.LeadsBy far' step i :=
  ⟨h.1, fun e he => h.2.1 e (sub e he), fun e he => h.2.2.1 e (sub e he), h.2.2.2⟩

/-- A trial which leads its start by a step starts, less the step, after the anchor of its member moved back by any
backstep at least that of the reference request: the working anchor lies after the anchor of the path. -/
theorem WindowFrameTrials.LeadsBy.anchor_lt {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}
    {X : WindowFrameTrials C near order A} {far : RateThreshold m} {step : ℝ} {i : ι} (h : X.LeadsBy far step i)
    {back : ℝ} (longer : R₁.backstep ≤ back) : (A.test i).path.anchor - back < X.start i - step := by
  have tuned := (A.test i).working_anchor_after_tuning
  linarith [h.1]

section ServedWith

variable {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
  {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {X : WindowFrameTrials C near order A}
  {far far' : RateThreshold m} {lead lead' : ℝ} {i : ι}

theorem WindowFrameTrials.ServedWith.ready (h : X.ServedWith far lead i) : far.Ready (A.test i).path (X.point i).re := h.1

/-- A trial with room past its start, which lies past the cut, is served at every threshold ready at its start and its
point. -/
theorem WindowFrameTrials.ServedWith.of_room (ready : far.Ready (A.test i).path (X.point i).re)
    (cut : (A.test i).workingAnchor - R₁.backstep < X.start i) (readyStart : far.Ready (A.test i).path (X.start i))
    (room : X.start i + lead < (X.point i).re) : X.ServedWith far lead i :=
  ⟨ready, Or.inl ⟨cut, readyStart, room⟩⟩

/-- A trial which leads its start by a step at least the lead is served at every threshold ready at its point. -/
theorem WindowFrameTrials.ServedWith.of_leads (ready : far.Ready (A.test i).path (X.point i).re) {step : ℝ}
    (le : lead ≤ step) (leads : X.LeadsBy far step i) : X.ServedWith far lead i :=
  ⟨ready, Or.inr ⟨step, le, leads⟩⟩

/-- A trial served with a lead is served with every smaller lead. -/
theorem WindowFrameTrials.ServedWith.lead_le (h : X.ServedWith far lead i) (le : lead' ≤ lead) : X.ServedWith far lead' i :=
  ⟨h.1, h.2.imp (fun room => ⟨room.1, room.2.1, by linarith [room.2.2]⟩) fun ⟨step, ls, leads⟩ =>
    ⟨step, le.trans ls, leads⟩⟩

/-- A trial served at a threshold is served at every threshold which is ready wherever it is. -/
theorem WindowFrameTrials.ServedWith.mono (h : X.ServedWith far lead i)
    (use : ∀ (P : FreePath F) (u : ℝ), far.Ready P u → far'.Ready P u) : X.ServedWith far' lead i :=
  ⟨use _ _ h.1, h.2.imp (fun room => ⟨room.1, use _ _ room.2.1, room.2.2⟩) fun ⟨step, ls, leads⟩ =>
    ⟨step, ls, leads.mono use⟩⟩

/-- A trial served at a threshold is served at every threshold whose comparisons are among its comparisons. -/
theorem WindowFrameTrials.ServedWith.weaken (h : X.ServedWith far lead i)
    (sub : ∀ e ∈ far'.comparisons, e ∈ far.comparisons) : X.ServedWith far' lead i :=
  ⟨fun e he => h.1 e (sub e he), h.2.imp (fun room => ⟨room.1, fun e he => room.2.1 e (sub e he), room.2.2⟩)
    fun ⟨step, ls, leads⟩ => ⟨step, ls, leads.weaken sub⟩⟩

end ServedWith

/-- The complex input of a trial at its point. -/
def WindowFrameTrials.input {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} (X : WindowFrameTrials C near order A)
    (i : ι) : ComplexSpace (n + k) :=
  Fin.append (X.tests.value i (X.point i)) fun l => Complex.exp ((A.test i).path.freeLog (X.point i) l)

/-- Read the same tests from later starts. The original anchor windows
and the input at each trial point are preserved. -/
def WindowFrameTrials.later {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}
    (X : WindowFrameTrials C near order A) (start : ι → ℝ)
    (later : ∀ i, X.start i ≤ start i) (before : ∀ i, start i < (X.point i).re) :
    WindowFrameTrials C near order A where
  tests := X.tests
  box := X.box
  box_compact := X.box_compact
  box_near := X.box_near
  range := X.range
  sign := X.sign
  band := X.band
  point := X.point
  usable := X.usable
  upward := X.upward
  start := start
  start_before := before
  start_after := fun i => (X.start_after i).trans (later i)
  tests_started := fun i => (X.tests_started i).trans (later i)
  slow := X.slow.later later
  real_room := fun i t past => X.real_room i t ((later i).trans_lt past)
  background_jets := X.background_jets

/-- An actual served family of window-controlled trials, with its path,
angular and growth receipts at the target. -/
structure WindowFrameServing (C : PacketCore Tag F n b)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (power : ℝ) {near : Set (ComplexSpace n)} {order : ℕ}
    (W : PacketRequest m n k b) {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    {A : ControlledPacketTests F b₁ R₁ ι} (X : WindowFrameTrials C near order A) where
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
  threshold_rateGap : ∀ e ∈ actual.threshold.comparisons, RateGapExpression e.1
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

/-- View prepared target data as trials over the same selected earlier reference. -/
def PreparedWindowTrialData.toFrame
    {n₁ : ℕ} {b₁ : Space n₁} {R : PacketRequest m n₁ k b₁}
    {ι κ : Type} {A : ControlledPacketTests F b₁ R ι}
    {C : PacketCore Tag F n b} {near box : Set (ComplexSpace n)} {order J : ℕ} {M E : ℝ} {N : Set (Space n)}
    {T : TargetData C order J M E N A κ} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
    {P : PreparedBeforeData A reserve nonnegative} {lower : κ → ℝ}
    (V : PreparedWindowTrialData T P box lower) (compact : IsCompact box) (inside : box ⊆ near) :
    WindowFrameTrials C near order (P.reference.reindex T.member) where
  tests := V.strips
  box := box
  box_compact := compact
  box_near := inside
  range := V.range
  sign := T.sign
  band := T.band
  point := T.point
  usable := V.usable
  upward := fun a => (T.upward a).le
  start := lower
  start_before := V.before
  start_after := fun a => by
    have h := V.after a
    rw [(P.reference.test (T.member a)).geometry_backstep] at h
    exact h
  tests_started := fun a => (congrFun V.start a).le
  slow := V.slow
  real_room := V.realRoom
  background_jets := V.background

end Hilbert16.CleanRoom

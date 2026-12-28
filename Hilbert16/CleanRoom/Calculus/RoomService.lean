import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # A served chart with one neighbourhood for all finite requests

The source shrinks the ordinary neighbourhood with the finite request. The later finite requests of one coupled
calculation read one neighbourhood, because the fixed labels of the calculation stay in their common ordinary ranges
on the whole domain. A served chart has the room service in a neighbourhood when the same neighbourhood serves every
finite request, and the real backgrounds have bounded real jets of every order there. The bounds, the side weight, the
orders and the far thresholds depend on the request.
The complex continuation of packet data puts a new test on the free path of an evaluated family. The new test has the
rooms of the service, so three facts of these rooms are fixed with the request, before the family: the side weight, the
buffer power, and a depth to which the first rooms reach below the real ray. The depth is read from the free path and
the real input alone; it is asked to be positive only at the real inputs of the served tests.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,276–277,1335–1350`;
`04-calculus.tex:34–77,223–241,663–713,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The service of one finite request at the trials whose boxes lie in a given neighbourhood. A lead is fixed with the
request; the served trials have their points more than the lead past their starts or lead their starts by a step at
least the lead (`FrameTrials.ServedWith`).
Source: `02-flags.tex:305–336,659–697`; `03-separation.tex:91–98`; `04-calculus.tex:36–77,223–241,795–855`. -/
def ServesRequestIn (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (W : PacketRequest m n k b) : Prop :=
  ∃ (side lead : ℝ) (jets : ℕ), 0 ≤ lead ∧ ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι),
    side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
    jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
    (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
    ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
    ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials K near' order A), X.box ⊆ near →
      X.box ⊆ W.ordinary.larger → ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ (κ : Type) (index : κ → ι),
          (∀ a, X.ServedWith far lead (index a)) →
          Nonempty (FrameServing K mark power W (X.reindex index))

/-- The service of one finite request at a number of jets fixed before the request, at the trials whose boxes lie in a
given neighbourhood, with the starts of the trials: a lead is fixed with the request, and a trial which leads its start by
a step at least the lead (`FrameTrials.LeadsBy`) is served from its start on.
Source: `02-flags.tex:305–336,659–697`; `03-separation.tex:91–98`; `04-calculus.tex:36–77,199–202,223–241,795–855`. -/
def ServesStartsAt (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (jets : ℕ) (W : PacketRequest m n k b) (side lead : ℝ) : Prop :=
  ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι),
    side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
    jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
    (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
    ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
    ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials K near' order A), X.box ⊆ near →
      X.box ⊆ W.ordinary.larger → ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ (κ : Type) (index : κ → ι),
          (∀ a, X.ServedWith far lead (index a)) →
          ∃ S : FrameServing K mark power W (X.reindex index),
            (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
            ∀ step : ℝ, lead ≤ step → ∀ a, X.LeadsBy far step (index a) →
              (S.actual.test a).geometry.commonStart = X.start (index a)

/-- The service of one finite request at a number of jets fixed before the request, with the starts of the trials, at
some side weight and lead.
Source: `02-flags.tex:305–336,659–697`; `03-separation.tex:91–98`; `04-calculus.tex:36–77,199–202,223–241,795–855`. -/
def ServesStartsWith (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (jets : ℕ) (W : PacketRequest m n k b) : Prop :=
  ∃ side lead : ℝ, 0 ≤ lead ∧ ServesStartsAt K mark order power near jets W side lead

/-- The service of one finite request with the starts of the trials, with a lead fixed with the class of the request:
the same lead serves every request which agrees with it before the ceiling of its angles and has its angles at most
those of the request, at every backstep and side weight, with a side weight fixed with that request.
Source: `02-flags.tex:305–336,659–697`; `03-separation.tex:91–98,191–204`;
`04-calculus.tex:36–77,199–202,223–241,795–855`. -/
def ServesStartsLed (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (jets : ℕ) (W : PacketRequest m n k b) : Prop :=
  ∃ lead : ℝ, 0 ≤ lead ∧ ∀ W' : PacketRequest m n k b, W.SameBeforeCeiling W' →
    (∀ j, W'.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) → ∃ side : ℝ,
    ServesStartsAt K mark order power near jets W' side lead

/-- The service of one finite request with the bounds of the rooms at its own backstep, at some side weight and lead.
Source: `02-flags.tex:305–336,581–634,659–697`; `03-separation.tex:91–147`;
`04-calculus.tex:36–77,199–202,223–241,795–855`. -/
def ServesRoomsOwn (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (depth : RayDepth K) (jets : ℕ) (W : PacketRequest m n k b) : Prop :=
  ∃ side lead : ℝ, 0 ≤ lead ∧ ServesRoomsAt K mark order power near depth jets W side lead

/-- The service with the rooms at the request's own backstep. -/
theorem ServesRoomsWith.self {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near : Set (ComplexSpace n)} {depth : RayDepth K} {jets : ℕ} {W : PacketRequest m n k b}
    (h : ServesRoomsWith K mark order power near depth jets W) :
    ServesRoomsOwn K mark order power near depth jets W := by
  obtain ⟨lead, lead0, families⟩ := h.atSelectedSide
  exact ⟨h.selectedSide, lead, lead0, families⟩

/-- The service of the frame of a request at the request's own backstep. -/
theorem _root_.Hilbert16.CleanRoom.ServesFrameAt.own {K : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {W : PacketRequest m n k b}
    (h : ServesFrameAt K mark order power W) :
    ∃ (near : Set (ComplexSpace n)) (side lead : ℝ) (jets : ℕ), IsOpen near ∧ complexify b ∈ near ∧ 0 ≤ lead ∧
      ServesTrialsAt K mark order power near jets W side lead := by
  obtain ⟨lead, lead0, serve⟩ := h
  obtain ⟨near, side, jets, opened, contains, families⟩ :=
    serve W (PacketRequest.SameBeforeCeiling.refl W) fun _ => le_rfl
  exact ⟨near, side, lead, jets, opened, contains, lead0, families⟩

/-- The service of the frame of a request holds the trials in an open neighbourhood of the ordinary point, with their
starts, at one number of jets. -/
theorem _root_.Hilbert16.CleanRoom.ServesFrameAt.startsWith {K : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {W : PacketRequest m n k b}
    (h : ServesFrameAt K mark order power W) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ), IsOpen near ∧ complexify b ∈ near ∧
      ServesStartsWith K mark order power near jets W := by
  obtain ⟨near, side, lead, jets, opened, contains, lead0, serve⟩ := h.own
  exact ⟨near, jets, opened, contains, side, lead, lead0, serve⟩

/-- A service with the starts at a number of jets serves at every larger number. -/
theorem ServesStartsWith.moreJets {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {jets jets' : ℕ} {W : PacketRequest m n k b}
    (h : ServesStartsWith K mark order power near jets W) (le : jets ≤ jets') :
    ServesStartsWith K mark order power near jets' W := by
  obtain ⟨side, lead, lead0, serve⟩ := h
  exact ⟨side, lead, lead0, fun A weight joins jet taylor => serve A weight joins (le.trans jet) (le.trans taylor)⟩

theorem ServesStartsWith.mono {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near near' : Set (ComplexSpace n)} {jets : ℕ} {W : PacketRequest m n k b}
    (serves : ServesStartsWith K mark order power near jets W) (inside : near' ⊆ near) :
    ServesStartsWith K mark order power near' jets W := by
  obtain ⟨side, lead, lead0, serve⟩ := serves
  exact ⟨side, lead, lead0, fun A weight joins jet taylor back angular tuned inner less powers _ X held fit =>
    serve A weight joins jet taylor back angular tuned inner less powers X (held.trans inside) fit⟩

/-- A service with the starts at one order of the background jets serves at every larger order.
Source: `04-calculus.tex:46–77,795–855`. -/
theorem ServesStartsWith.raise {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order order' : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {jets : ℕ} {W : PacketRequest m n k b}
    (h : ServesStartsWith K mark order power near jets W) (le : order ≤ order') :
    ServesStartsWith K mark order' power near jets W := by
  obtain ⟨side, lead, lead0, serve⟩ := h
  refine ⟨side, lead, lead0, fun A weight joins jet taylor back angular tuned inner less powers near' X held fit => ?_⟩
  let X' : FrameTrials K near' order A :=
    { X with background_jets := fun i l a ha => X.background_jets i l a (ha.trans le) }
  obtain ⟨far, common, serving⟩ := serve A weight joins jet taylor back angular tuned inner less powers X' held fit
  refine ⟨far, common, fun κ index ready => ?_⟩
  obtain ⟨S, pathS, startS⟩ := serving κ index ready
  exact ⟨{ S with }, pathS, startS⟩

/-- The service of the frame of a request with the starts of the trials forgotten. -/
theorem _root_.Hilbert16.CleanRoom.ServesFrameAt.requestIn {K : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {W : PacketRequest m n k b}
    (_h : ServesFrameAt K mark order power W) (near : Set (ComplexSpace n)) (side lead : ℝ) (jets : ℕ)
    (lead0 : 0 ≤ lead) (serve : ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials K near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger → ∃ far : RateThreshold m, CommonFar A far ∧
          ∀ (κ : Type) (index : κ → ι),
            (∀ a, X.ServedWith far lead (index a)) →
            ∃ S : FrameServing K mark power W (X.reindex index),
              (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
              ∀ step : ℝ, lead ≤ step → ∀ a, X.LeadsBy far step (index a) →
                (S.actual.test a).geometry.commonStart = X.start (index a)) :
    ServesRequestIn K mark order power near W := by
  refine ⟨side, lead, jets, lead0, ?_⟩
  intro n₁ b₁ R₁ ι A weight joins jet taylor back angular tuned inner less powers near' X held fit
  obtain ⟨far, common, served⟩ := serve A weight joins jet taylor back angular tuned inner less powers X held fit
  exact ⟨far, common, fun κ index ready => (served κ index ready).nonempty⟩

/-- The service of one finite request at a number of jets fixed before the request: the reference families with orders
at least the number are served, at the trials served with a lead fixed with the request (`FrameTrials.ServedWith`). Source: `02-flags.tex:305–336,659–697`; `03-separation.tex:91–98`;
`04-calculus.tex:36–77,199–202,223–241,795–855`. -/
def ServesRequestWith (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ)
    (power : ℝ) (near : Set (ComplexSpace n)) (jets : ℕ) (W : PacketRequest m n k b) : Prop :=
  ∃ side lead : ℝ, 0 ≤ lead ∧ ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι),
    side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
    jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
    (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
    ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
    ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials K near' order A), X.box ⊆ near →
      X.box ⊆ W.ordinary.larger → ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ (κ : Type) (index : κ → ι),
          (∀ a, X.ServedWith far lead (index a)) →
          Nonempty (FrameServing K mark power W (X.reindex index))

theorem ServesRequestWith.served {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {jets : ℕ} {W : PacketRequest m n k b}
    (h : ServesRequestWith K mark order power near jets W) : ServesRequestIn K mark order power near W := by
  obtain ⟨side, lead, lead0, serve⟩ := h
  exact ⟨side, lead, jets, lead0, serve⟩

/-- A service at a number of jets serves at every larger number. -/
theorem ServesRequestWith.moreJets {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {jets jets' : ℕ} {W : PacketRequest m n k b}
    (h : ServesRequestWith K mark order power near jets W) (le : jets ≤ jets') :
    ServesRequestWith K mark order power near jets' W := by
  obtain ⟨side, lead, lead0, serve⟩ := h
  exact ⟨side, lead, lead0, fun A weight joins jet taylor => serve A weight joins (le.trans jet) (le.trans taylor)⟩

/-- The starts of the trials can be forgotten. -/
theorem ServesStartsWith.requestWith {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {jets : ℕ} {W : PacketRequest m n k b}
    (h : ServesStartsWith K mark order power near jets W) : ServesRequestWith K mark order power near jets W := by
  obtain ⟨side, lead, lead0, serve⟩ := h
  refine ⟨side, lead, lead0, fun A weight joins jet taylor back angular tuned inner less powers _ X held fit => ?_⟩
  obtain ⟨far, common, served⟩ := serve A weight joins jet taylor back angular tuned inner less powers X held fit
  exact ⟨far, common, fun κ index ready => (served κ index ready).nonempty⟩

/-- The service of one finite request at a number of jets, at a given side weight and lead: the reference families with
orders at least the number are served at the trials served with the lead (`FrameTrials.ServedWith`).
Source: `02-flags.tex:305–336,659–697`; `03-separation.tex:91–98`; `04-calculus.tex:36–77,199–202,223–241,795–855`. -/
def ServesRequestAt (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ)
    (power : ℝ) (near : Set (ComplexSpace n)) (jets : ℕ) (W : PacketRequest m n k b) (side lead : ℝ) : Prop :=
  ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι),
    side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
    jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
    (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
    ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
    ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials K near' order A), X.box ⊆ near →
      X.box ⊆ W.ordinary.larger → ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ (κ : Type) (index : κ → ι),
          (∀ a, X.ServedWith far lead (index a)) →
          Nonempty (FrameServing K mark power W (X.reindex index))

/-- The starts of the trials can be forgotten, at the same side weight and lead. -/
theorem ServesStartsAt.requestAt {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {jets : ℕ} {W : PacketRequest m n k b} {side lead : ℝ}
    (h : ServesStartsAt K mark order power near jets W side lead) :
    ServesRequestAt K mark order power near jets W side lead :=
  fun A weight joins jet taylor back angular tuned inner less powers _ X held fit => by
    obtain ⟨far, common, served⟩ := h A weight joins jet taylor back angular tuned inner less powers X held fit
    exact ⟨far, common, fun κ index ready => (served κ index ready).nonempty⟩

/-- The service of one finite request with the bounds of the rooms. The side weight of the served tests is at most the
one asked of the reference family. Every trial starts at most one backstep of the request before the anchor of its path,
since the served tests keep the path and work from its anchor on; the reference family may have any backstep. A lead
is fixed with the request, and a trial which leads its start by a step at least the lead (`FrameTrials.LeadsBy`) is
served from its start on.
Source: `02-flags.tex:305–336,581–634,659–697`; `03-separation.tex:91–147`;
`04-calculus.tex:36–77,223–241,795–855`. -/
def ServesRoomsIn (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (depth : RayDepth K) (W : PacketRequest m n k b) : Prop :=
  ∃ (side lead : ℝ) (jets : ℕ), 0 ≤ lead ∧ ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι),
    side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
    jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → A.InAngularRooms →
    (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
    ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
    ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials K near' order A), X.box ⊆ near →
      X.box ⊆ W.ordinary.larger → (∀ i, (A.test i).path.anchor - W.backstep ≤ X.start i) →
      ∃ far : RateThreshold m, CommonFar A far ∧ ∃ D : ℝ, 0 < D ∧
        ∀ (κ : Type) (index : κ → ι),
          (∀ a, X.ServedWith far lead (index a)) →
          ∃ S : FrameServing K mark power W (X.reindex index), RoomBounds S side depth D ∧
            (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
            ∀ step : ℝ, lead ≤ step → ∀ a, X.LeadsBy far step (index a) →
              (S.actual.test a).geometry.commonStart = X.start (index a)

theorem ServesRoomsWith.served {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near : Set (ComplexSpace n)} {depth : RayDepth K} {jets : ℕ} {W : PacketRequest m n k b}
    (h : ServesRoomsWith K mark order power near depth jets W) : ServesRoomsIn K mark order power near depth W := by
  obtain ⟨side, lead, lead0, serve⟩ := h.self
  exact ⟨side, lead, jets, lead0, serve⟩

/-- A service with the bounds of the rooms at a number of jets serves at every larger number. -/
theorem ServesRoomsWith.moreJets {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {depth : RayDepth K} {jets jets' : ℕ}
    {W : PacketRequest m n k b} (h : ServesRoomsWith K mark order power near depth jets W) (le : jets ≤ jets') :
    ServesRoomsWith K mark order power near depth jets' W := by
  obtain ⟨lead, lead0, serve⟩ := h
  refine ⟨lead, lead0, fun W' same below => ?_⟩
  obtain ⟨side, families⟩ := serve W' same below
  exact ⟨side, fun A weight joins jet taylor => families A weight joins (le.trans jet) (le.trans taylor)⟩

/-- The bounds of the rooms can be forgotten. -/
theorem ServesRoomsIn.forget {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near : Set (ComplexSpace n)} {depth : RayDepth K} {W : PacketRequest m n k b}
    (serves : ServesRoomsIn K mark order power near depth W) : ServesRequestIn K mark order power near W := by
  obtain ⟨side, lead, jets, lead0, serve⟩ := serves
  refine ⟨side, lead, jets, lead0, fun A weight joins jet taylor back angular tuned inner less powers _ X held fit => ?_⟩
  have starts (i : _) : (A.test i).path.anchor - W.backstep ≤ X.start i := by
    have := (A.test i).working_anchor_after_tuning
    have := X.start_after i
    linarith
  obtain ⟨far, common, _, _, served⟩ := serve A weight joins jet taylor angular tuned inner less powers X held fit starts
  exact ⟨far, common, fun κ index ready => (served κ index ready).nonempty⟩

/-- The bounds of the rooms can be forgotten at the same number of jets. -/
theorem ServesRoomsWith.forget {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near : Set (ComplexSpace n)} {depth : RayDepth K} {jets : ℕ} {W : PacketRequest m n k b}
    (serves : ServesRoomsWith K mark order power near depth jets W) :
    ServesRequestWith K mark order power near jets W := by
  obtain ⟨side, lead, lead0, serve⟩ := serves.self
  refine ⟨side, lead, lead0, fun A weight joins jet taylor back angular tuned inner less powers _ X held fit => ?_⟩
  have starts (i : _) : (A.test i).path.anchor - W.backstep ≤ X.start i := by
    have := (A.test i).working_anchor_after_tuning
    have := X.start_after i
    linarith
  obtain ⟨far, common, _, _, served⟩ := serve A weight joins jet taylor angular tuned inner less powers X held fit starts
  exact ⟨far, common, fun κ index ready => (served κ index ready).nonempty⟩

/-- A service of one request with the bounds of the rooms at a side weight and a lead serves it with the starts of the
trials at the same side weight and lead. -/
theorem ServesRoomsAt.startsAt {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {depth : RayDepth K} {jets : ℕ} {W : PacketRequest m n k b}
    {side lead : ℝ} (serve : ServesRoomsAt K mark order power near depth jets W side lead) :
    ServesStartsAt K mark order power near jets W side lead := by
  intro n₁ b₁ R₁ ι A weight joins jet taylor back angular tuned inner less powers near' X held fit
  have starts (i : _) : (A.test i).path.anchor - W.backstep ≤ X.start i := by
    have := (A.test i).working_anchor_after_tuning
    have := X.start_after i
    linarith
  obtain ⟨far, common, _, _, served⟩ := serve A weight joins jet taylor angular tuned inner less powers X held fit starts
  refine ⟨far, common, fun κ index ready => ?_⟩
  obtain ⟨S, -, path, start⟩ := served κ index ready
  exact ⟨S, path, start⟩

/-- A service of one request with the bounds of the rooms serves it with the starts of the trials, at the same number of
jets. -/
theorem ServesRoomsWith.startsWith {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {depth : RayDepth K} {jets : ℕ} {W : PacketRequest m n k b}
    (serves : ServesRoomsWith K mark order power near depth jets W) :
    ServesStartsWith K mark order power near jets W := by
  obtain ⟨side, lead, lead0, serve⟩ := serves.self
  exact ⟨side, lead, lead0, serve.startsAt⟩

/-- A service of one request with the bounds of the rooms with a lead fixed before the backstep serves it with the
starts of the trials, with the same lead, at the same number of jets. -/
theorem ServesRoomsWith.startsLed {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {depth : RayDepth K} {jets : ℕ} {W : PacketRequest m n k b}
    (serves : ServesRoomsWith K mark order power near depth jets W) :
    ServesStartsLed K mark order power near jets W := by
  obtain ⟨lead, lead0, serve⟩ := serves
  refine ⟨lead, lead0, fun W' same below => ?_⟩
  obtain ⟨side, families⟩ := serve W' same below
  exact ⟨side, families.startsAt⟩

/-- A service of one request with the bounds of the rooms in an open neighbourhood of the ordinary point serves the frame
of the request, with the starts of the trials and the same lead before the backstep.
Source: `02-flags.tex:305–336,659–697`; `04-calculus.tex:36–77,795–855`. -/
theorem ServesRoomsWith.servesFrameAt {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {depth : RayDepth K} {jets : ℕ} {W : PacketRequest m n k b}
    (serves : ServesRoomsWith K mark order power near depth jets W) (opened : IsOpen near)
    (contains : complexify b ∈ near) : ServesFrameAt K mark order power W := by
  obtain ⟨lead, lead0, serve⟩ := serves
  refine ⟨lead, lead0, fun W' same below => ?_⟩
  obtain ⟨side, families⟩ := serve W' same below
  exact ⟨near, side, jets, opened, contains, families.startsAt⟩

/-- The cap comparisons of a family from one start at each accuracy: the starts of the finitely many leading children
add up. -/
theorem _root_.Hilbert16.Blueprint.FamilyCapControl.exists_with {R : PacketRequest m n k b} {ι : Type}
    {test : ι → PacketTest F n b R} (h : FamilyCapControl test) : ∃ U : ℝ → ℝ, FamilyCapControlWith test U := by
  classical
  let start : Fin m → Fin m → Fin m → ℝ → ℝ := fun d e c ε =>
    if hyp : e.val = d.val + 1 ∧ e < c ∧ LeadingChild F d c ∧ (∀ j, e ≤ j → j ≤ c → j ∈ Set.range F.freeNode) ∧ 0 < ε
    then Classical.choose (h d e c hyp.1 hyp.2.1 hyp.2.2.1 hyp.2.2.2.1 ε hyp.2.2.2.2) else 0
  refine ⟨fun ε => ∑ d, ∑ e, ∑ c, |start d e c ε|, fun d e c next order child run ε positive i u after ready => ?_⟩
  have eq : start d e c ε = Classical.choose (h d e c next order child run ε positive) :=
    dif_pos ⟨next, order, child, run, positive⟩
  have le : start d e c ε ≤ ∑ d', ∑ e', ∑ c', |start d' e' c' ε| := by
    refine (le_abs_self _).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun d' => ∑ e', ∑ c', |start d' e' c' ε|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ d))
    refine le_trans ?_ (Finset.single_le_sum (f := fun e' => ∑ c', |start d e' c' ε|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ e))
    exact Finset.single_le_sum (f := fun c' => |start d e c' ε|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
  exact Classical.choose_spec (h d e c next order child run ε positive) i u (by rw [← eq]; exact le.trans after) ready

/-- The clauses of `WithinControls` which bound the constants of a family: all of them but the slowness on the whole
forward range, the explicit paths and the Taylor control. -/
structure _root_.Hilbert16.Blueprint.ControlledPacketTests.WithinHard {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (K : FamilyControls m) : Prop where
  common : A.commonBound ≤ K.common
  polylog : A.polylogBound ≤ K.polylog
  buffer : A.bufferBound ≤ K.buffer
  start : A.startFloor ≤ K.start
  anchor : A.anchorFloor ≤ K.anchor
  side : R.minimumSideWeight ≤ K.angles.side
  rooms : ∀ i, (A.test i).InAngularRoomsAt K.angles
  rates : ∀ e, e ∈ K.threshold.comparisons ↔ e ∈ A.threshold.comparisons ∧ RateGapExpression e.1
  error : ∀ u, A.geometry_error.value u ≤ K.error.value u
  smallJets : ∀ L u, (A.smallJets L).value u ≤ (K.smallJets L).value u
  cap : FamilyCapControlWith A.test K.cap
  drift : OrdinaryRoomDriftWith A.test K.drift
  taylor : OrdinaryDerivativeTaylorWith (fun i => (A.test i).ordinary)
    (fun i sign j => ((A.test i).geometry.room sign j).domain) R.taylorOrder K.taylor

/-- A family within controls is within their hard clauses. -/
theorem _root_.Hilbert16.Blueprint.ControlledPacketTests.WithinControls.hard {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {K : FamilyControls m} (h : A.WithinControls K) : A.WithinHard K :=
  ⟨h.common, h.polylog, h.buffer, h.start, h.anchor, h.side, h.rooms, h.rates, h.error, h.smallJets, h.cap, h.drift,
    h.taylor⟩

/-- A family within the hard clauses of controls, slow on its forward range at their modulus, explicit from its working
starts, with the consecutive floor ready after its common starts, with buffer powers at most eight and with a Taylor
control at their constant and below their small jets, is within the controls. -/
theorem _root_.Hilbert16.Blueprint.ControlledPacketTests.WithinHard.controls {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {K : FamilyControls m} (h : A.WithinHard K)
    (slow : ∀ i j a, 0 < a → a ≤ R.taylorOrder → ∀ u : ℝ, (A.test i).workingAnchor - R.backstep ≤ u →
      ‖realJet a (fun v => ((A.test i).ordinary.real_reference v j : ℂ)) u‖ ≤ K.slow.value u)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (floor : FloorAfterStarts A)
    (buffers : ∀ i, (A.test i).geometry.bufferPower ≤ 8)
    (jets : ∃ T : OrdinaryTaylorControl A R.taylorOrder, T.constant ≤ K.jets ∧
      ∀ L u, (T.smallJets L).value u ≤ (K.smallJets L).value u) : A.WithinControls K :=
  ⟨h.common, h.polylog, h.buffer, h.start, h.anchor, h.side, h.rooms, h.rates, h.error, h.smallJets, h.cap, slow,
    explicit, floor, buffers, jets, h.drift, h.taylor⟩

/-- The vanishing modulus which is zero everywhere. -/
def zeroModulus : VanishingModulus :=
  ⟨fun _ => 0, fun _ => le_rfl, tendsto_const_nhds⟩

/-- The sum of two vanishing moduli. -/
def addModulus (μ ν : VanishingModulus) : VanishingModulus where
  value u := μ.value u + ν.value u
  nonnegative u := add_nonneg (μ.nonnegative u) (ν.nonnegative u)
  tends_zero := by simpa only [add_zero] using μ.tends_zero.add ν.tends_zero

/-- Every family in the angular rooms is within the hard clauses of controls: its own. -/
theorem _root_.Hilbert16.Blueprint.ControlledPacketTests.exists_hard {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} (angular : A.InAngularRooms) : ∃ c : FamilyControls m, A.WithinHard c := by
  classical
  obtain ⟨p, side, rooms⟩ := angular
  obtain ⟨D, drift⟩ := A.ordinary_room_drift
  obtain ⟨K, K0, taylor⟩ := A.ordinary_derivative_taylor
  obtain ⟨U, cap⟩ := A.cap_control.exists_with
  refine ⟨⟨A.commonBound, A.polylogBound, A.bufferBound, A.startFloor, A.anchorFloor, p,
    ⟨A.threshold.comparisons.filter fun e => decide (RateGapExpression e.1)⟩, A.geometry_error, A.smallJets, U,
    zeroModulus, 0, D, K⟩,
    le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, side, rooms, fun e => ?_, fun _ => le_rfl, fun _ _ => le_rfl, cap, drift,
    ⟨K0, taylor⟩⟩
  exact ⟨fun h => ⟨(List.mem_filter.mp h).1, of_decide_eq_true (List.mem_filter.mp h).2⟩,
    fun h => List.mem_filter.mpr ⟨h.1, decide_eq_true h.2⟩⟩

/-- Every family in the angular rooms which is slow on its whole forward range, explicit from its working starts, has
the consecutive floor ready after its common starts, has buffer powers at most eight and has a Taylor control is
within controls: its own.
Source: `02-flags.tex:389–404`; `03-separation.tex:91–112`; `04-calculus.tex:34–62,660–664,735–786`. -/
theorem _root_.Hilbert16.Blueprint.ControlledPacketTests.exists_controls {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} (angular : A.InAngularRooms) (slow : SlowForward A)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)) (floor : FloorAfterStarts A)
    (buffers : ∀ i, (A.test i).geometry.bufferPower ≤ 8)
    (taylor : Nonempty (OrdinaryTaylorControl A R.taylorOrder)) :
    ∃ c : FamilyControls m, A.WithinControls c := by
  obtain ⟨c, hard⟩ := Hilbert16.Blueprint.ControlledPacketTests.exists_hard angular
  obtain ⟨μ, slowμ⟩ := slow
  obtain ⟨T⟩ := taylor
  let c' : FamilyControls m :=
    { c with
      smallJets := fun L => addModulus (c.smallJets L) (T.smallJets L)
      slow := μ
      jets := T.constant }
  have hard' : A.WithinHard c' :=
    { hard with smallJets := fun L u => (hard.smallJets L u).trans (le_add_of_nonneg_right ((T.smallJets L).nonnegative u)) }
  exact ⟨c', hard'.controls slowμ explicit floor buffers
    ⟨T, le_rfl, fun L u => le_add_of_nonneg_left ((c.smallJets L).nonnegative u)⟩⟩

/-- Bounds of strip tests fixed before the trials: the width, a bound of the values and slopes, bounds of the real
jets, and for each positive order a modulus of the real jets at every time. Source: `04-calculus.tex:46–57,695–786`. -/
structure StripBounds where
  width : ℝ
  bound : ℝ
  jets : ℕ → ℝ
  slow : ℕ → VanishingModulus

/-- Strip tests with given bounds: the given width, values and slopes at most the given bound, and real jets at most the
given bounds. -/
def _root_.Hilbert16.CleanRoom.StripTests.HasBounds {ι : Type} (O : StripTests n b ι) (c : StripBounds) : Prop :=
  O.width = c.width ∧ O.bound ≤ c.bound ∧ ∀ a, |O.jetBound a| ≤ c.jets a

/-- Strip tests slow at every time with the moduli of given bounds: the real jets of each positive order are at most
its modulus. -/
def _root_.Hilbert16.CleanRoom.StripTests.SlowWith {ι : Type} (O : StripTests n b ι) (c : StripBounds) : Prop :=
  ∀ a, 0 < a → ∀ i j (u : ℝ), ‖realJet a (fun v => (O.reference i v j : ℂ)) u‖ ≤ (c.slow a).value u

/-- The bounds of strip tests themselves, with no slowness. -/
def _root_.Hilbert16.CleanRoom.StripTests.bounds {ι : Type} (O : StripTests n b ι) : StripBounds :=
  ⟨O.width, O.bound, fun a => |O.jetBound a|, fun _ => ⟨fun _ => 0, fun _ => le_rfl, tendsto_const_nhds⟩⟩

theorem _root_.Hilbert16.CleanRoom.StripTests.hasBounds {ι : Type} (O : StripTests n b ι) : O.HasBounds O.bounds :=
  ⟨rfl, le_rfl, fun _ => le_rfl⟩

/-- The service of one finite request with the bounds of the rooms and the hard controls of the served families, at a
number of jets fixed before the request. For the controls of the reference family, a compact box in the neighbourhood and
bounds of its strip tests, a lead and the controls of the served families apart from their flag error are fixed before
the family; the flag error is fixed with the family, before its trials. The trials lie in the box, and their strip tests
have the bounds and are slow at every time with their moduli. The served paths start no later than the reference
paths. A trial which leads its start by a step at least the lead (`FrameTrials.LeadsBy`) is served from its start on.
Source: `02-flags.tex:305–336,581–634,659–697`; `03-separation.tex:91–147`;
`04-calculus.tex:36–77,199–202,223–241,540–605,795–855`. -/
def ServesControlledRoomsAt (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ)
    (power : ℝ) (near : Set (ComplexSpace n)) (depth : RayDepth K) (jets : ℕ) (W : PacketRequest m n k b)
    (side lead : ℝ) : Prop :=
  ∀ (controls : FamilyControls m) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
    box ⊆ W.ordinary.larger → ∀ strip : StripBounds, ∃ served : FamilyControls m,
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
    side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
    jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → A.WithinControls controls →
    (∀ i, TunedFreeRules (A.test i).path) →
    ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) → ∃ error : VanishingModulus,
    ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials K near' order A), X.box ⊆ box → X.tests.HasBounds strip →
      X.tests.SlowWith strip → (∀ i, (A.test i).path.anchor - W.backstep ≤ X.start i) →
      ∃ far : RateThreshold m, CommonFar A far ∧ ∃ D : ℝ, 0 < D ∧
        ∀ (κ : Type) (index : κ → ι),
          (∀ a, X.ServedWith far lead (index a)) →
          ∃ S : FrameServing K mark power W (X.reindex index), RoomBounds S side depth D ∧
            S.actual.WithinHard { served with error := error } ∧
            (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
            ∀ step : ℝ, lead ≤ step → ∀ a, X.LeadsBy far step (index a) →
              (S.actual.test a).geometry.commonStart = X.start (index a)

/-- The service of one request with the controls of the served families, with a lead fixed with the class of the
request before the controls: the same lead serves every request which agrees with it before the ceiling of its angles
and has its angles at most those of the request, at every backstep and side weight, with a side weight fixed with that
request. Source: `02-flags.tex:305–336,581–634,659–697`; `03-separation.tex:91–147,191–204`;
`04-calculus.tex:36–77,199–202,223–241,540–605,795–855`. -/
def ServesControlledRoomsWith (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ)
    (power : ℝ) (near : Set (ComplexSpace n)) (depth : RayDepth K) (jets : ℕ) (W : PacketRequest m n k b) : Prop :=
  ∃ lead : ℝ, 0 ≤ lead ∧ ∀ W' : PacketRequest m n k b, W.SameBeforeCeiling W' →
    (∀ j, W'.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) → ∃ side : ℝ,
    ServesControlledRoomsAt K mark order power near depth jets W' side lead

/-- A service with the controls at a number of jets serves at every larger number. -/
theorem ServesControlledRoomsWith.moreJets {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {depth : RayDepth K} {jets jets' : ℕ}
    {W : PacketRequest m n k b} (h : ServesControlledRoomsWith K mark order power near depth jets W)
    (le : jets ≤ jets') : ServesControlledRoomsWith K mark order power near depth jets' W := by
  obtain ⟨lead, lead0, serve⟩ := h
  refine ⟨lead, lead0, fun W' same below => ?_⟩
  obtain ⟨side, families⟩ := serve W' same below
  refine ⟨side, fun controls box compact inside fit strip => ?_⟩
  obtain ⟨served, families⟩ := families controls box compact inside fit strip
  exact ⟨served, fun A weight joins jet taylor => families A weight joins (le.trans jet) (le.trans taylor)⟩

/-- The number of jets of the reference families along which slow backgrounds are bounded. -/
def SlowBackgroundsIn.jets {K : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {J : ℕ}
    (slow : SlowBackgroundsIn K near J) : ℕ :=
  Classical.choose slow

/-- The same request with its angles lowered to a positive ceiling. -/
def _root_.Hilbert16.Blueprint.PacketRequest.lowerAngles (R : PacketRequest m n k b) (ceiling : Fin m → ℝ)
    (positive : ∀ j, 0 < ceiling j) : PacketRequest m n k b :=
  { R with
    maximumJoinEpsilon := fun j => min (R.maximumJoinEpsilon j) (ceiling j)
    maximumJoinEpsilon_positive := fun j => lt_min (R.maximumJoinEpsilon_positive j) (positive j) }

theorem _root_.Hilbert16.Blueprint.PacketRequest.lowerAngles_below (R : PacketRequest m n k b)
    (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j) (j : Fin m) :
    (R.lowerAngles ceiling positive).maximumJoinEpsilon j ≤ ceiling j :=
  min_le_right _ _

/-- Rooms served at all angles, at a number of jets for each bound of the orders, are served below the ceiling one. -/
theorem ServiceRooms.of_all {V : ServedChart C} {near : Set (ComplexSpace n)} {depth : RayDepth V.chart}
    (jets : ℕ → ℕ) (serve : ∀ (T : ℕ) (power : ℝ), 2 < power → power ≤ V.power →
      ∀ (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
        ServesRoomsWith V.chart V.mark V.order power near depth (jets T) W) :
    ServiceRooms V near :=
  ⟨depth, fun _ => 1, fun _ => one_pos, fun T => ⟨jets T, fun power low high W jet taylor _ => serve T power low high W jet taylor⟩⟩

/-- Rooms below one ceiling are the rooms of the service. -/
theorem OneCeilingRooms.serviceRooms {V : ServedChart C} {near : Set (ComplexSpace n)} (one : OneCeilingRooms V near) :
    ServiceRooms V near :=
  one

/-- Rooms served at all angles, at a number of jets for each bound of the orders, are served below the ceiling one. -/
theorem OneCeilingRooms.of_all {V : ServedChart C} {near : Set (ComplexSpace n)} {depth : RayDepth V.chart}
    (jets : ℕ → ℕ) (serve : ∀ (T : ℕ) (power : ℝ), 2 < power → power ≤ V.power →
      ∀ (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
        ServesRoomsWith V.chart V.mark V.order power near depth (jets T) W) :
    OneCeilingRooms V near :=
  ServiceRooms.of_all jets serve

/-- The rooms of a service with chosen depth, ceiling and numbers of jets for each bound of the orders. -/
theorem ServiceRooms.choice {V : ServedChart C} {near : Set (ComplexSpace n)} (rooms : ServiceRooms V near) :
    ∃ depth : RayDepth V.chart, ∃ ceiling : Fin m → ℝ, ∃ jets : ℕ → ℕ, (∀ j, 0 < ceiling j) ∧
      ∀ (T : ℕ) (power : ℝ), 2 < power → power ≤ V.power →
        ∀ (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
          (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) →
            ServesRoomsWith V.chart V.mark V.order power near depth (jets T) W := by
  obtain ⟨depth, ceiling, positive, serve⟩ := rooms
  choose jets served using serve
  exact ⟨depth, ceiling, jets, positive, served⟩

/-- The depth of the rooms of a service. -/
def RoomService.depth {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) : RayDepth V.chart :=
  Classical.choose S.rooms.choice

/-- The one ceiling of the angles of a service, fixed before the orders. -/
def RoomService.oneCeiling {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) : Fin m → ℝ :=
  Classical.choose (Classical.choose_spec S.rooms.choice)

/-- The ceiling of the angles of a service at a bound of the orders: the one ceiling. -/
def RoomService.ceiling {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) (_T : ℕ) :
    Fin m → ℝ :=
  S.oneCeiling

/-- The number of jets of a service, for each bound of the orders: it is fixed before the angles. -/
def RoomService.jets {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) (T : ℕ) : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec S.rooms.choice)) T

theorem RoomService.ceiling_positive {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near)
    (T : ℕ) (j : Fin m) : 0 < S.ceiling T j :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec S.rooms.choice))).1 j

/-- The ceiling of a service is the same for every bound of the orders. -/
theorem RoomService.ceiling_const {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) (T : ℕ) :
    S.ceiling T = S.ceiling 0 :=
  rfl

/-- The ceiling of a service is the same for every bound of the orders. -/
theorem RoomService.ceiling_eq {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near)
    (_one : OneCeilingRooms V near) (T : ℕ) : S.ceiling T = S.ceiling 0 :=
  rfl

/-- The rooms of a service are below one ceiling. -/
theorem RoomService.oneCeilingRooms {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) :
    OneCeilingRooms V near :=
  S.rooms

/-- The rooms of a service below the ceilings of the orders, at its depth and its numbers of jets. -/
theorem RoomService.roomsWith {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) :
    OrderJetCeilings (ServesRoomsWith V.chart V.mark V.order V.power near S.depth) :=
  fun T => ⟨S.ceiling T, S.jets T, S.ceiling_positive T,
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec S.rooms.choice))).2 T V.power V.room le_rfl⟩

/-- The rooms of a service below the ceilings of the orders, at its depth. -/
theorem RoomService.roomsCeilings {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) :
    OrderCeilings (ServesRoomsIn V.chart V.mark V.order V.power near S.depth) :=
  S.roomsWith.forget fun _ _ h => h.served

/-- A request below the ceilings of a service: its orders are at most some bound and its angles below the ceiling of
the bound. -/
def RoomService.Below {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near)
    (W : PacketRequest m n k b) : Prop :=
  BelowCeilings S.ceiling W

/-- The rooms of each finite request with orders at most a bound and angles below the ceiling of the bound, at the
depth of the service. -/
theorem RoomService.servesRoomsWith {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near)
    (T : ℕ) (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T) (taylor : W.taylorOrder ≤ T)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling T j) :
    ServesRoomsWith V.chart V.mark V.order V.power near S.depth (S.jets T) W :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec S.rooms.choice))).2
    T V.power V.room le_rfl W jet taylor below

/-- The rooms of the service at a smaller side power, with the same room and orders. -/
theorem RoomService.servesRoomsWithPower {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near)
    (T : ℕ) {power : ℝ} (low : 2 < power) (high : power ≤ V.power)
    (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T) (taylor : W.taylorOrder ≤ T)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling T j) :
    ServesRoomsWith V.chart V.mark V.order power near S.depth (S.jets T) W :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec S.rooms.choice))).2 T power low high W jet taylor below

/-- The rooms of each finite request with orders at most a bound and angles below the ceiling of the bound, at the
depth of the service. -/
theorem RoomService.servesRooms {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) (T : ℕ)
    (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T) (taylor : W.taylorOrder ≤ T)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling T j) :
    ServesRoomsIn V.chart V.mark V.order V.power near S.depth W :=
  (S.servesRoomsWith T W jet taylor below).served

/-- The service of each finite request with orders at most a bound and angles below the ceiling of the bound, at the
number of jets of the bound, without the bounds of the rooms. -/
theorem RoomService.servesWith {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) (T : ℕ)
    (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T) (taylor : W.taylorOrder ≤ T)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling T j) :
    ServesRequestWith V.chart V.mark V.order V.power near (S.jets T) W :=
  (S.servesRoomsWith T W jet taylor below).forget

/-- The service of each finite request with orders at most a bound and angles below the ceiling of the bound, at the
number of jets of the bound, with the starts of the trials. -/
theorem RoomService.servesStartsWith {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) (T : ℕ)
    (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T) (taylor : W.taylorOrder ≤ T)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling T j) :
    ServesStartsWith V.chart V.mark V.order V.power near (S.jets T) W :=
  (S.servesRoomsWith T W jet taylor below).startsWith

/-- The service of each finite request with orders at most a bound and angles below the ceiling of the bound, at the
number of jets of the bound, with the starts of the trials and a lead fixed before the backstep. -/
theorem RoomService.servesStartsLed {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) (T : ℕ)
    (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T) (taylor : W.taylorOrder ≤ T)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling T j) :
    ServesStartsLed V.chart V.mark V.order V.power near (S.jets T) W :=
  (S.servesRoomsWith T W jet taylor below).startsLed

/-- The service of each finite request with orders at most a bound and angles below the ceiling of the bound, without
the bounds of the rooms. -/
theorem RoomService.serves {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) (T : ℕ)
    (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T) (taylor : W.taylorOrder ≤ T)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling T j) :
    ServesRequestIn V.chart V.mark V.order V.power near W :=
  (S.servesRooms T W jet taylor below).forget

/-- The service of the requests below the ceilings of the orders, without the bounds of the rooms. -/
theorem RoomService.servesAll {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) :
    OrderCeilings (ServesRequestIn V.chart V.mark V.order V.power near) :=
  S.roomsWith.forget fun _ _ h => h.forget.served

/-- The service of the requests below the ceilings of the orders, at the numbers of jets of the bounds, without the
bounds of the rooms. -/
theorem RoomService.servesAllWith {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) :
    OrderJetCeilings (ServesRequestWith V.chart V.mark V.order V.power near) :=
  S.roomsWith.mono fun _ _ h => h.forget

/-- The service of the requests below the ceilings of the orders, at the numbers of jets of the bounds, with the starts
of the trials. -/
theorem RoomService.servesAllStartsWith {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) :
    OrderJetCeilings (ServesStartsWith V.chart V.mark V.order V.power near) :=
  S.roomsWith.mono fun _ _ h => h.startsWith

/-- One neighbourhood serves in particular each request with orders at most a bound and angles below the ceiling of
the bound. -/
theorem RoomService.forget {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) :
    SlowBackgrounds V.chart ∧ ∀ (T : ℕ) (W : PacketRequest m n k b), W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ S.ceiling T j) →
      ∃ near' : Set (ComplexSpace n), IsOpen near' ∧ complexify b ∈ near' ∧
        ServesRequestIn V.chart V.mark V.order V.power near' W := by
  refine ⟨fun J => ?_, fun T W jet taylor below => ?_⟩
  · obtain ⟨jets, bound⟩ := S.slow J
    exact ⟨near, jets, S.neighbourhood, bound⟩
  · exact ⟨near, S.neighbourhood.opened, S.neighbourhood.contains, S.serves T W jet taylor below⟩

/-! ### Smaller neighbourhoods -/

theorem ServesRequestIn.mono {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near near' : Set (ComplexSpace n)} {W : PacketRequest m n k b}
    (serves : ServesRequestIn K mark order power near W) (inside : near' ⊆ near) :
    ServesRequestIn K mark order power near' W := by
  obtain ⟨side, lead, jets, lead0, serve⟩ := serves
  exact ⟨side, lead, jets, lead0, fun A weight joins jet taylor back angular tuned inner less powers _ X held fit =>
    serve A weight joins jet taylor back angular tuned inner less powers X (held.trans inside) fit⟩

theorem ServesRoomsIn.mono {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near near' : Set (ComplexSpace n)} {depth : RayDepth K} {W : PacketRequest m n k b}
    (serves : ServesRoomsIn K mark order power near depth W) (inside : near' ⊆ near) :
    ServesRoomsIn K mark order power near' depth W := by
  obtain ⟨side, lead, jets, lead0, serve⟩ := serves
  exact ⟨side, lead, jets, lead0, fun A weight joins jet taylor angular tuned inner less powers _ X held fit starts =>
    serve A weight joins jet taylor angular tuned inner less powers X (held.trans inside) fit starts⟩

theorem ServesRequestWith.mono {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near near' : Set (ComplexSpace n)} {jets : ℕ} {W : PacketRequest m n k b}
    (serves : ServesRequestWith K mark order power near jets W) (inside : near' ⊆ near) :
    ServesRequestWith K mark order power near' jets W := by
  obtain ⟨side, lead, lead0, serve⟩ := serves
  exact ⟨side, lead, lead0, fun A weight joins jet taylor back angular tuned inner less powers _ X held fit =>
    serve A weight joins jet taylor back angular tuned inner less powers X (held.trans inside) fit⟩

theorem ServesRoomsWith.mono {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} {near near' : Set (ComplexSpace n)} {depth : RayDepth K} {jets : ℕ} {W : PacketRequest m n k b}
    (serves : ServesRoomsWith K mark order power near depth jets W) (inside : near' ⊆ near) :
    ServesRoomsWith K mark order power near' depth jets W := by
  obtain ⟨lead, lead0, serve⟩ := serves
  refine ⟨lead, lead0, fun W' same below => ?_⟩
  obtain ⟨side, families⟩ := serve W' same below
  exact ⟨side, fun A weight joins jet taylor angular tuned inner less powers _ X held fit starts =>
    families A weight joins jet taylor angular tuned inner less powers X (held.trans inside) fit starts⟩

theorem ServiceRooms.mono {V : ServedChart C} {near near' : Set (ComplexSpace n)} (rooms : ServiceRooms V near)
    (inside : near' ⊆ near) : ServiceRooms V near' := by
  obtain ⟨depth, ceiling, positive, serve⟩ := rooms
  refine ⟨depth, ceiling, positive, fun T => ?_⟩
  obtain ⟨jets, served⟩ := serve T
  exact ⟨jets, fun p low high W jet taylor below => (served p low high W jet taylor below).mono inside⟩

theorem OneCeilingRooms.mono {V : ServedChart C} {near near' : Set (ComplexSpace n)} (one : OneCeilingRooms V near)
    (inside : near' ⊆ near) : OneCeilingRooms V near' :=
  ServiceRooms.mono one inside

theorem SlowBackgroundsIn.mono {K : PacketCore Tag F n b} {near near' : Set (ComplexSpace n)} {J : ℕ}
    (slow : SlowBackgroundsIn K near J) (inside : near' ⊆ near) : SlowBackgroundsIn K near' J := by
  obtain ⟨jets, bound⟩ := slow
  exact ⟨jets, fun A jet taylor tuned O box compact fit range flat =>
    bound A jet taylor tuned O box compact (fit.trans inside) range flat⟩

/-- The room service holds in every smaller neighbourhood of the ordinary point.
Source: `03-separation.tex:91–98`; `04-calculus.tex:34–57`. -/
theorem RoomService.mono {V : ServedChart C} {near near' : Set (ComplexSpace n)} (S : RoomService V near)
    (opened : IsOpen near') (contains : complexify b ∈ near') (inside : near' ⊆ near) : RoomService V near' :=
  ⟨⟨opened, contains, fun x here => S.neighbourhood.real x (inside here)⟩, fun J => (S.slow J).mono inside,
    S.rooms.mono inside⟩

/-- One neighbourhood for the backgrounds and one for the service give the room service.
Source: `04-calculus.tex:34–77,663–694`. -/
theorem RoomService.of_parts {V : ServedChart C} {near₁ near₂ : Set (ComplexSpace n)}
    (first : RealNeighbourhood V.chart near₁) (slow : ∀ J, SlowBackgroundsIn V.chart near₁ J)
    (opened : IsOpen near₂) (contains : complexify b ∈ near₂)
    (rooms : ServiceRooms V near₂) : RoomService V (near₁ ∩ near₂) :=
  ⟨⟨first.opened.inter opened, ⟨first.contains, contains⟩, fun x here => first.real x here.1⟩,
    fun J => (slow J).mono inter_subset_left, rooms.mono inter_subset_right⟩

/-! ### One neighbourhood for each bound of the orders -/

/-- For every bound of the orders, one positive ceiling of the angles and one number of jets are fixed, and every
request with its orders at most the bound and its angles below the ceiling has the property at the bound and at that
number of jets. -/
def OrderJetCeilingsAt (P : ℕ → ℕ → PacketRequest m n k b → Prop) : Prop :=
  ∀ T : ℕ, ∃ (ceiling : Fin m → ℝ) (jets : ℕ), (∀ j, 0 < ceiling j) ∧
    ∀ W : PacketRequest m n k b, W.jetOrder ≤ T → W.taylorOrder ≤ T →
      (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) → P T jets W

namespace OrderJetCeilingsAt

variable {P Q : ℕ → ℕ → PacketRequest m n k b → Prop}

/-- The ceiling of the angles at one bound of the orders. -/
def ceiling (h : OrderJetCeilingsAt P) (T : ℕ) : Fin m → ℝ :=
  Classical.choose (h T)

/-- The number of jets at one bound of the orders. -/
def jets (h : OrderJetCeilingsAt P) (T : ℕ) : ℕ :=
  Classical.choose (Classical.choose_spec (h T))

theorem ceiling_positive (h : OrderJetCeilingsAt P) (T : ℕ) (j : Fin m) : 0 < h.ceiling T j :=
  (Classical.choose_spec (Classical.choose_spec (h T))).1 j

theorem «at» (h : OrderJetCeilingsAt P) (T : ℕ) (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T)
    (taylor : W.taylorOrder ≤ T) (below : ∀ j, W.maximumJoinEpsilon j ≤ h.ceiling T j) : P T (h.jets T) W :=
  (Classical.choose_spec (Classical.choose_spec (h T))).2 W jet taylor below

theorem mono (h : OrderJetCeilingsAt P) (f : ∀ T J W, P T J W → Q T J W) : OrderJetCeilingsAt Q := fun T => by
  obtain ⟨ceiling, jets, positive, holds⟩ := h T
  exact ⟨ceiling, jets, positive, fun W jet taylor below => f T jets W (holds W jet taylor below)⟩

/-- A property with one ceiling and one number of jets for each bound is one which does not look at the bound. -/
theorem of_orderJetCeilings {R : ℕ → PacketRequest m n k b → Prop} (h : OrderJetCeilings R) :
    OrderJetCeilingsAt fun _ => R := fun T => h T

end OrderJetCeilingsAt

/-- The rooms of the service with one neighbourhood for each bound of the orders: one depth and ONE positive ceiling of
the angles, fixed before the orders, and for each bound one number of jets.
Source: `02-flags.tex:581–634,659–697`; `03-separation.tex:91–147,276–277`;
`04-calculus.tex:34–77,223–241,494–537,660–673`. -/
def ServiceRoomsAt (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) : Prop :=
  ∃ depth : RayDepth V.chart, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∀ T : ℕ, ∃ jets : ℕ,
    ∀ power : ℝ, 2 < power → power ≤ V.power → ∀ W : PacketRequest m n k b,
      W.jetOrder ≤ T → W.taylorOrder ≤ T → (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) →
        ServesRoomsWith V.chart V.mark V.order power (near T) depth jets W

/-- A served chart whose service reads, for each bound of the orders, one neighbourhood of the ordinary point at every
finite request with orders at most the bound and at its slow backgrounds up to the bound. The source fixes the finite
request first and its neighbourhoods after it. Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,223–241,663–694`. -/
structure RoomServices (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) : Prop where
  neighbourhood : ∀ T, RealNeighbourhood V.chart (near T)
  slow : ∀ T, ∀ J ≤ T, SlowBackgroundsIn V.chart (near T) J
  rooms : ServiceRoomsAt V near

namespace RoomServices

variable {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)}

/-- The depth of the rooms of a service. -/
def depth (S : RoomServices V near) : RayDepth V.chart :=
  Classical.choose S.rooms

/-- The one ceiling of the angles of the service, fixed before the orders. -/
def oneCeiling (S : RoomServices V near) : Fin m → ℝ :=
  Classical.choose (Classical.choose_spec S.rooms)

/-- The ceiling of the angles of the service at one bound of the orders: the one ceiling. -/
def ceiling (S : RoomServices V near) (_T : ℕ) : Fin m → ℝ :=
  S.oneCeiling

/-- The number of jets of the service at one bound of the orders. -/
def jets (S : RoomServices V near) (T : ℕ) : ℕ :=
  Classical.choose ((Classical.choose_spec (Classical.choose_spec S.rooms)).2 T)

theorem ceiling_positive (S : RoomServices V near) (T : ℕ) (j : Fin m) : 0 < S.ceiling T j :=
  (Classical.choose_spec (Classical.choose_spec S.rooms)).1 j

/-- The ceiling of the service is the same for every bound of the orders. -/
theorem ceiling_const (S : RoomServices V near) (T : ℕ) : S.ceiling T = S.ceiling 0 :=
  rfl

theorem roomsWith (S : RoomServices V near) :
    OrderJetCeilingsAt fun T => ServesRoomsWith V.chart V.mark V.order V.power (near T) S.depth :=
  fun T => ⟨S.ceiling T, S.jets T, S.ceiling_positive T,
    (Classical.choose_spec ((Classical.choose_spec (Classical.choose_spec S.rooms)).2 T)) V.power V.room le_rfl⟩

/-- A request below the ceiling of one bound of the orders. -/
def BelowAt (S : RoomServices V near) (T : ℕ) (W : PacketRequest m n k b) : Prop :=
  W.jetOrder ≤ T ∧ W.taylorOrder ≤ T ∧ ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling T j

/-- A request below the ceilings of the service. -/
def Below (S : RoomServices V near) (W : PacketRequest m n k b) : Prop :=
  BelowCeilings S.ceiling W

theorem Below.exists {S : RoomServices V near} {W : PacketRequest m n k b} (h : S.Below W) : ∃ T, S.BelowAt T W := h

theorem servesRoomsWith (S : RoomServices V near) {T : ℕ} {W : PacketRequest m n k b} (below : S.BelowAt T W) :
    ServesRoomsWith V.chart V.mark V.order V.power (near T) S.depth (S.jets T) W :=
  (Classical.choose_spec ((Classical.choose_spec (Classical.choose_spec S.rooms)).2 T))
    V.power V.room le_rfl W below.1 below.2.1 below.2.2

/-- The rooms of a service at a smaller side power in the neighbourhood of the bound of the orders. -/
theorem servesRoomsWithPower (S : RoomServices V near) {T : ℕ} {W : PacketRequest m n k b}
    (below : S.BelowAt T W) {power : ℝ} (low : 2 < power) (high : power ≤ V.power) :
    ServesRoomsWith V.chart V.mark V.order power (near T) S.depth (S.jets T) W :=
  (Classical.choose_spec ((Classical.choose_spec (Classical.choose_spec S.rooms)).2 T))
    power low high W below.1 below.2.1 below.2.2

theorem servesRooms (S : RoomServices V near) {T : ℕ} {W : PacketRequest m n k b} (below : S.BelowAt T W) :
    ServesRoomsIn V.chart V.mark V.order V.power (near T) S.depth W :=
  (S.servesRoomsWith below).served

theorem servesWith (S : RoomServices V near) {T : ℕ} {W : PacketRequest m n k b} (below : S.BelowAt T W) :
    ServesRequestWith V.chart V.mark V.order V.power (near T) (S.jets T) W :=
  (S.servesRoomsWith below).forget

theorem serves (S : RoomServices V near) {T : ℕ} {W : PacketRequest m n k b} (below : S.BelowAt T W) :
    ServesRequestIn V.chart V.mark V.order V.power (near T) W :=
  (S.servesRooms below).forget

/-- The service of the requests below the ceilings of each bound, at the numbers of jets of the bounds. -/
theorem servesAllWith (S : RoomServices V near) :
    OrderJetCeilingsAt fun T => ServesRequestWith V.chart V.mark V.order V.power (near T) :=
  S.roomsWith.mono fun _ _ _ h => h.forget

/-- The service holds in smaller neighbourhoods of the ordinary point.
Source: `03-separation.tex:91–98`; `04-calculus.tex:34–57`. -/
theorem mono (S : RoomServices V near) {near' : ℕ → Set (ComplexSpace n)} (opened : ∀ T, IsOpen (near' T))
    (contains : ∀ T, complexify b ∈ near' T) (inside : ∀ T, near' T ⊆ near T) : RoomServices V near' :=
  ⟨fun T => ⟨opened T, contains T, fun x here => (S.neighbourhood T).real x (inside T here)⟩,
    fun T J le => (S.slow T J le).mono (inside T),
    ⟨S.depth, S.oneCeiling, S.ceiling_positive 0, fun T => ⟨S.jets T, fun _ low high W jet taylor below =>
      (S.servesRoomsWithPower ⟨jet, taylor, below⟩ low high).mono (inside T)⟩⟩⟩

end RoomServices

/-- A service in one neighbourhood serves in it at every bound of the orders. -/
theorem RoomService.services {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) :
    RoomServices V fun _ => near :=
  ⟨fun _ => S.neighbourhood, fun _ J _ => S.slow J,
    ⟨S.depth, S.oneCeiling, S.ceiling_positive 0, fun T => ⟨S.jets T, fun _ low high => S.servesRoomsWithPower T low high⟩⟩⟩

#print axioms ServesRoomsWith.servesFrameAt
#print axioms Hilbert16.CleanRoom.ServesFrameAt.requestIn
#print axioms Hilbert16.CleanRoom.ServesFrameAt.startsWith
#print axioms ServesStartsAt.requestAt
#print axioms ServesStartsWith.requestWith
#print axioms ServesStartsWith.moreJets
#print axioms ServesStartsWith.mono
#print axioms ServesStartsWith.raise
#print axioms ServesRoomsWith.startsWith
#print axioms RoomService.servesAllStartsWith
#print axioms RoomService.servesStartsWith
#print axioms Hilbert16.Blueprint.FamilyCapControl.exists_with
#print axioms Hilbert16.Blueprint.ControlledPacketTests.exists_hard
#print axioms Hilbert16.Blueprint.ControlledPacketTests.exists_controls
#print axioms ServesControlledRoomsWith.moreJets
#print axioms OrderJetCeilingsAt.at
#print axioms OrderJetCeilingsAt.mono
#print axioms RoomServices.servesRoomsWith
#print axioms RoomServices.serves
#print axioms RoomServices.servesAllWith
#print axioms RoomServices.mono
#print axioms RoomService.services
#print axioms PacketRequest.lowerAngles
#print axioms ServesRequestWith.served
#print axioms ServesRequestWith.moreJets
#print axioms ServesRoomsWith.served
#print axioms ServesRoomsWith.moreJets
#print axioms ServesRoomsWith.forget
#print axioms ServiceRooms.of_all
#print axioms OneCeilingRooms.serviceRooms
#print axioms OneCeilingRooms.of_all
#print axioms ServiceRooms.choice
#print axioms RoomService.ceiling_eq
#print axioms RoomService.ceiling_const
#print axioms RoomService.oneCeilingRooms
#print axioms RoomServices.ceiling_const
#print axioms OneCeilingRooms.mono
#print axioms RoomService.roomsWith
#print axioms RoomService.servesRoomsWith
#print axioms RoomService.servesWith
#print axioms RoomService.servesAllWith
#print axioms RoomService.roomsCeilings
#print axioms RoomService.ceiling_positive
#print axioms RoomService.servesRooms
#print axioms RoomService.serves
#print axioms RoomService.servesAll
#print axioms RoomService.forget
#print axioms RoomService.mono
#print axioms RoomService.of_parts

end Hilbert16.CleanRoom.JointGrowth

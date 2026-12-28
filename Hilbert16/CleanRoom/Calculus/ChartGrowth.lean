import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.GraphGrowth
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.HigherJetTargetTrials
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Growth of the own logarithm of a chart at its trials

A chart grows on its frame when, for the trials of every controlled family with explicit free paths, one constant chosen
after the trials and before the points bounds the first derivatives of the own logarithm of the band of every far trial,
at the mark of the path and at the input of the trial: they vanish in the free directions of the nodes before the band
and are at most `K exp (K f)` in all others. The source proves more: ordinary derivatives are bounded and free ones
decay. Targets of small height with prescribed vertical jets are the inputs of trials, so the growth holds there.
Source: `04-calculus.tex:59–77,110–127,197–213,795–855,944–963`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The growth of the own logarithm of a chart at the far trials of every controlled family with explicit free paths, for
one request, with one constant after the trials and before the points.
Source: `04-calculus.tex:59–77,110–127,197–213,944–963`. -/
def FrameGrowthAt (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (W : PacketRequest m n k b) : Prop :=
  ∃ (near : Set (ComplexSpace n)) (side lead : ℝ) (jets : ℕ),
    IsOpen near ∧ complexify b ∈ near ∧ 0 ≤ lead ∧
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger →
        ∃ (far : RateThreshold m) (K : ℝ), CommonFar A far ∧ 0 < K ∧
          ∀ i, X.ServedWith far lead i →
            ∀ r : RepresentativeAt (C.logarithm (X.sign i) (X.band i) (X.band i))
                (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
              GrowthAt F ((C.logarithm (X.sign i) (X.band i) (X.band i)).value r.representative) (X.input i)
                (X.band i) K ((A.test i).path.referenceLog (X.band i) (X.point i).re)

/-- The growth of the own logarithm of a chart at the far trials of every controlled family with explicit free paths, for
every request with orders at most a bound and angles below one positive ceiling fixed after the bound.
Source: `04-calculus.tex:59–77,110–127,128–134,197–213,494–537,944–963`. -/
def FrameGrowth (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ) :
    Prop :=
  OrderCeilings (FrameGrowthAt C mark order power)

/-- The ceiling of the angles of a growth at one bound of the orders. -/
def FrameGrowth.ceiling {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (grow : FrameGrowth C mark order power) (T : ℕ) : Fin m → ℝ :=
  OrderCeilings.ceiling grow T

theorem FrameGrowth.ceiling_positive {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} (grow : FrameGrowth C mark order power) (T : ℕ) (j : Fin m) : 0 < grow.ceiling T j :=
  OrderCeilings.ceiling_positive grow T j

theorem FrameGrowth.at {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (grow : FrameGrowth C mark order power) (T : ℕ) (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T)
    (taylor : W.taylorOrder ≤ T) (below : ∀ j, W.maximumJoinEpsilon j ≤ grow.ceiling T j) :
    FrameGrowthAt C mark order power W :=
  OrderCeilings.at grow T W jet taylor below

/-- The growth of the own logarithm of a chart at the far trials in one neighbourhood for one request.
Source: `04-calculus.tex:59–77,110–127,197–213,944–963`. -/
def FrameGrowthIn (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (W : PacketRequest m n k b) : Prop :=
  ∃ (side lead : ℝ) (jets : ℕ), 0 ≤ lead ∧
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger →
        ∃ (far : RateThreshold m) (K : ℝ), CommonFar A far ∧ 0 < K ∧
          ∀ i, X.ServedWith far lead i →
            ∀ r : RepresentativeAt (C.logarithm (X.sign i) (X.band i) (X.band i))
                (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
              GrowthAt F ((C.logarithm (X.sign i) (X.band i) (X.band i)).value r.representative) (X.input i)
                (X.band i) K ((A.test i).path.referenceLog (X.band i) (X.point i).re)

/-- The growth of the own logarithm of a chart at the far trials in one neighbourhood for one request, at a number of
jets fixed before the request. Source: `04-calculus.tex:59–77,110–127,197–213,944–963`. -/
def FrameGrowthWith (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (jets : ℕ) (W : PacketRequest m n k b) : Prop :=
  ∃ side lead : ℝ, 0 ≤ lead ∧
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger →
        ∃ (far : RateThreshold m) (K : ℝ), CommonFar A far ∧ 0 < K ∧
          ∀ i, X.ServedWith far lead i →
            ∀ r : RepresentativeAt (C.logarithm (X.sign i) (X.band i) (X.band i))
                (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
              GrowthAt F ((C.logarithm (X.sign i) (X.band i) (X.band i)).value r.representative) (X.input i)
                (X.band i) K ((A.test i).path.referenceLog (X.band i) (X.point i).re)

/-- The growth of the own logarithm of a chart at the far trials in one neighbourhood for one request, at a number of
jets, a side weight and a lead. Source: `04-calculus.tex:59–77,110–127,197–213,944–963`. -/
def FrameGrowthLed (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (jets : ℕ) (W : PacketRequest m n k b) (side lead : ℝ) : Prop :=
  ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger →
        ∃ (far : RateThreshold m) (K : ℝ), CommonFar A far ∧ 0 < K ∧
          ∀ i, X.ServedWith far lead i →
            ∀ r : RepresentativeAt (C.logarithm (X.sign i) (X.band i) (X.band i))
                (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
              GrowthAt F ((C.logarithm (X.sign i) (X.band i) (X.band i)).value r.representative) (X.input i)
                (X.band i) K ((A.test i).path.referenceLog (X.band i) (X.point i).re)

/-- The growth on trials of one order holds on trials of every higher order. -/
theorem FrameGrowth.raise {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order order' : ℕ} {power : ℝ} (grow : FrameGrowth C mark order power) (le : order ≤ order') :
    FrameGrowth C mark order' power := by
  refine OrderCeilings.mono grow fun W served => ?_
  obtain ⟨near, side, lead, jets, opened, inside, lead0, families⟩ := served
  refine ⟨near, side, lead, jets, opened, inside, lead0, fun A weight joins jet taylor back angular tuned inner less
    powers near' X held fit => ?_⟩
  let X' : FrameTrials C near' order A :=
    { X with background_jets := fun i l a ha => X.background_jets i l a (ha.trans le) }
  exact families A weight joins jet taylor back angular tuned inner less powers X' held fit

/-- A chart which serves its frame at a side weight and a lead grows on it at them: one serving of all far trials
together carries one constant, chosen after the trials and before the points.
Source: `04-calculus.tex:59–77,110–127,197–213,795–855`. -/
theorem JointGrowth.ServesRequestAt.frameGrowthLed {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {jets : ℕ} {side lead : ℝ}
    (families : JointGrowth.ServesRequestAt C mark order power near jets W side lead) :
    FrameGrowthLed C mark order power near jets W side lead := by
  intro n₁ b₁ R₁ ι A weight joins jet taylor back angular tuned inner less powers near' X held fit
  obtain ⟨far, common, admits⟩ := families A weight joins jet taylor back angular tuned inner less powers X held fit
  obtain ⟨S⟩ := admits {i // X.ServedWith far lead i} Subtype.val fun a => a.2
  exact ⟨far, S.growth, common, S.growth_pos, fun i ready r => S.grows ⟨i, ready⟩ r⟩

/-- A chart which serves its frame grows on it: one serving of all far trials together carries one constant, chosen
after the trials and before the points. Source: `04-calculus.tex:59–77,110–127,197–213,795–855`. -/
theorem JointGrowth.ServesRequestIn.frameGrowthIn {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {jets : ℕ} (serve : JointGrowth.ServesRequestWith C mark order power near jets W) :
    FrameGrowthWith C mark order power near jets W := by
  obtain ⟨side, lead, lead0, families⟩ := serve
  refine ⟨side, lead, lead0, fun A weight joins jet taylor back angular tuned inner less powers near' X held fit => ?_⟩
  obtain ⟨far, common, admits⟩ := families A weight joins jet taylor back angular tuned inner less powers X held fit
  obtain ⟨S⟩ := admits {i // X.ServedWith far lead i} Subtype.val fun a => a.2
  exact ⟨far, S.growth, common, S.growth_pos, fun i ready r => S.grows ⟨i, ready⟩ r⟩

/-- A chart which serves its frame grows on it. -/
theorem ServesFrame.frameGrowth {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} (serve : ServesFrame C mark order power) : FrameGrowth C mark order power := by
  refine OrderCeilings.mono serve fun W served => ?_
  obtain ⟨near, side, lead, jets, opened, inside, lead0, families⟩ := served.own
  obtain ⟨side', lead', lead'0, h⟩ :=
    JointGrowth.ServesRequestIn.frameGrowthIn
      (JointGrowth.ServesStartsWith.requestWith (jets := jets) ⟨side, lead, lead0, families⟩)
  exact ⟨near, side', lead', jets, opened, inside, lead'0, h⟩

/-- Targets of small height with prescribed vertical jets, at a given side weight and lead of the growth: the own
logarithm of a growing chart grows at the input over the target, with one constant for all far targets. Source: `04-calculus.tex:46–77,663–709,795–855,944–963`. -/
theorem FrameGrowthLed.targetGrowth_at {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near room : Set (ComplexSpace n)} {W : PacketRequest m n k b} {jets : ℕ}
    {side lead : ℝ} (lead0 : 0 ≤ lead)
    (grow : FrameGrowthLed C mark order power near jets W side lead) (inside : room ⊆ W.ordinary.larger) {N : Set (Space n)}
    (trials : HigherJetTrials C near room N) :
      ∀ (keep K : ℕ), order ≤ keep + 1 → ∀ M E : ℝ, 0 < M → 0 ≤ E → ∃ least : ℝ, 0 < least ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ (κ : Type) (T : TargetData C order (higherOrder keep K) M E N A κ), T.SlowAll →
        (∀ a, |(T.point a).im| ≤ least) → ∀ d : κ → ℕ → ComplexSpace n,
        (∀ a k, 0 < k → k ≤ K → ∀ j, ‖d a k j - realJet k (realTaylor (higherOrder keep K)
          (fun t => (T.curve a t j : ℂ)) (T.point a).re) (T.point a).im‖ ≤
            E * |(T.point a).im| ^ (higherPower keep K + 1)) →
        ∃ (far : RateThreshold m) (Kg : ℝ), CommonFar A far ∧ 0 < Kg ∧
          ∀ a, far.Ready (A.test (T.member a)).path (T.point a).re →
            (A.test (T.member a)).workingAnchor - R₁.backstep < T.lower a →
            far.Ready (A.test (T.member a)).path (T.lower a) → T.lower a + lead < (T.point a).re →
            ∀ r : RepresentativeAt (C.logarithm (T.sign a) (T.band a) (T.band a))
                (mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a))
                (Fin.append (T.target a) fun l => Complex.exp ((A.test (T.member a)).path.freeLog (T.point a) l)),
              GrowthAt F ((C.logarithm (T.sign a) (T.band a) (T.band a)).value r.representative)
                (Fin.append (T.target a) fun l => Complex.exp ((A.test (T.member a)).path.freeLog (T.point a) l))
                (T.band a) Kg ((A.test (T.member a)).path.referenceLog (T.band a) (T.point a).re) := by
  intro keep K orders M E M0 E0
  obtain ⟨least, least0, make⟩ := trials order keep K orders M E M0 E0
  refine ⟨least, least0, fun {n₁ b₁ R₁ ι} A weight joins jet tay back angular tuned inner less powers κ T slow low
    d close => ?_⟩
  obtain ⟨X, boxed₀, signs, bands, points, inputs, -, -, -, starts⟩ := make A κ T slow low d close
  have boxed : X.box ⊆ W.ordinary.larger := boxed₀.trans inside
  obtain ⟨p, side_, rooms⟩ := angular
  obtain ⟨far, Kg, common, Kg0, grows⟩ := grow (A.reindex T.member) weight joins jet tay back
    ⟨p, side_, fun a => rooms (T.member a)⟩ (fun a => tuned (T.member a)) inner less
    (fun a => powers (T.member a)) X X.box_near boxed
  refine ⟨far, Kg, common, Kg0, fun a ready cutA readyLower roomA r => ?_⟩
  have pt : X.point a = T.point a := congrFun points a
  have st : X.start a = T.lower a := congrFun starts a
  have sg : X.sign a = T.sign a := congrFun signs a
  have bd : X.band a = T.band a := congrFun bands a
  have input := inputs a
  have h := grows a (FrameTrials.ServedWith.of_room (by rw [pt]; exact ready) (by rw [st]; exact cutA)
    (by rw [st]; exact readyLower) (by rw [st, pt]; exact roomA))
  revert h
  change (∀ r : RepresentativeAt (C.logarithm (X.sign a) (X.band a) (X.band a))
      (mark (A.test (T.member a)).path.freeLog (X.sign a) (X.band a)) (X.input a),
    GrowthAt F ((C.logarithm (X.sign a) (X.band a) (X.band a)).value r.representative) (X.input a)
      (X.band a) Kg ((A.test (T.member a)).path.referenceLog (X.band a) (X.point a).re)) → _
  rw [sg, bd, pt, input]
  intro h
  exact h r

/-- Targets of small height with prescribed vertical jets: the own logarithm of a growing chart grows at the input over
the target, with one constant for all far targets. Source: `04-calculus.tex:46–77,663–709,795–855,944–963`. -/
theorem FrameGrowthIn.targetGrowth_at {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near room : Set (ComplexSpace n)} {W : PacketRequest m n k b} {jets : ℕ}
    (grow : FrameGrowthWith C mark order power near jets W) (inside : room ⊆ W.ordinary.larger) {N : Set (Space n)}
    (trials : HigherJetTrials C near room N) :
    ∃ side lead : ℝ, 0 ≤ lead ∧
      ∀ (keep K : ℕ), order ≤ keep + 1 → ∀ M E : ℝ, 0 < M → 0 ≤ E → ∃ least : ℝ, 0 < least ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ (κ : Type) (T : TargetData C order (higherOrder keep K) M E N A κ), T.SlowAll →
        (∀ a, |(T.point a).im| ≤ least) → ∀ d : κ → ℕ → ComplexSpace n,
        (∀ a k, 0 < k → k ≤ K → ∀ j, ‖d a k j - realJet k (realTaylor (higherOrder keep K)
          (fun t => (T.curve a t j : ℂ)) (T.point a).re) (T.point a).im‖ ≤
            E * |(T.point a).im| ^ (higherPower keep K + 1)) →
        ∃ (far : RateThreshold m) (Kg : ℝ), CommonFar A far ∧ 0 < Kg ∧
          ∀ a, far.Ready (A.test (T.member a)).path (T.point a).re →
            (A.test (T.member a)).workingAnchor - R₁.backstep < T.lower a →
            far.Ready (A.test (T.member a)).path (T.lower a) → T.lower a + lead < (T.point a).re →
            ∀ r : RepresentativeAt (C.logarithm (T.sign a) (T.band a) (T.band a))
                (mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a))
                (Fin.append (T.target a) fun l => Complex.exp ((A.test (T.member a)).path.freeLog (T.point a) l)),
              GrowthAt F ((C.logarithm (T.sign a) (T.band a) (T.band a)).value r.representative)
                (Fin.append (T.target a) fun l => Complex.exp ((A.test (T.member a)).path.freeLog (T.point a) l))
                (T.band a) Kg ((A.test (T.member a)).path.referenceLog (T.band a) (T.point a).re) := by
  obtain ⟨side, lead, lead0, families⟩ := grow
  exact ⟨side, lead, lead0, FrameGrowthLed.targetGrowth_at lead0 families inside trials⟩

/-- The growth at targets of small height for one request of a growing chart. -/
theorem FrameGrowth.targetGrowth {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} (grow : FrameGrowth C mark order power) (T : ℕ) (W : PacketRequest m n k b)
    (jet : W.jetOrder ≤ T) (taylor : W.taylorOrder ≤ T) (below : ∀ j, W.maximumJoinEpsilon j ≤ grow.ceiling T j) :
    ∃ (side lead : ℝ) (jets : ℕ) (N : Set (Space n)), 0 ≤ lead ∧ IsOpen N ∧ b ∈ N ∧
      ∀ (keep K : ℕ), order ≤ keep + 1 → ∀ M E : ℝ, 0 < M → 0 ≤ E → ∃ least : ℝ, 0 < least ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
        ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
        ∀ (κ : Type) (T : TargetData C order (higherOrder keep K) M E N A κ), T.SlowAll →
        (∀ a, |(T.point a).im| ≤ least) → ∀ d : κ → ℕ → ComplexSpace n,
        (∀ a k, 0 < k → k ≤ K → ∀ j, ‖d a k j - realJet k (realTaylor (higherOrder keep K)
          (fun t => (T.curve a t j : ℂ)) (T.point a).re) (T.point a).im‖ ≤
            E * |(T.point a).im| ^ (higherPower keep K + 1)) →
        ∃ (far : RateThreshold m) (Kg : ℝ), CommonFar A far ∧ 0 < Kg ∧
          ∀ a, far.Ready (A.test (T.member a)).path (T.point a).re →
            (A.test (T.member a)).workingAnchor - R₁.backstep < T.lower a →
            far.Ready (A.test (T.member a)).path (T.lower a) → T.lower a + lead < (T.point a).re →
            ∀ r : RepresentativeAt (C.logarithm (T.sign a) (T.band a) (T.band a))
                (mark (A.test (T.member a)).path.freeLog (T.sign a) (T.band a))
                (Fin.append (T.target a) fun l => Complex.exp ((A.test (T.member a)).path.freeLog (T.point a) l)),
              GrowthAt F ((C.logarithm (T.sign a) (T.band a) (T.band a)).value r.representative)
                (Fin.append (T.target a) fun l => Complex.exp ((A.test (T.member a)).path.freeLog (T.point a) l))
                (T.band a) Kg ((A.test (T.member a)).path.referenceLog (T.band a) (T.point a).re) := by
  obtain ⟨near, side, lead, jets, openNear, inNear, lead0, families⟩ := grow.at T W jet taylor below
  obtain ⟨N, openN, inN, trials⟩ := exists_higherJetTargetTrials C openNear inNear W.ordinary.larger_open
    (W.ordinary.closure_inside (subset_closure W.ordinary.contains_germ))
  obtain ⟨side', lead', lead'0, h⟩ :=
    FrameGrowthIn.targetGrowth_at (jets := jets) ⟨side, lead, lead0, families⟩ subset_rfl trials
  exact ⟨side', lead', jets, N, lead'0, openN, inN, h⟩

/-- A chart serves its frame and grows on it: for the trials of every controlled family with explicit free paths, one
threshold and one constant, chosen after the trials and before the points, give the servings of the trials served
with a lead fixed with the request, with the start clause, and the growth of the own logarithms at them. Source: `04-calculus.tex:59–77,110–127,197–213,795–855,944–963`. -/
def ServesGrowingTrialsAt (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ)
    (power : ℝ) (near : Set (ComplexSpace n)) (jets : ℕ) (W : PacketRequest m n k b) (side lead : ℝ) : Prop :=
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger →
        ∃ (far : RateThreshold m) (K : ℝ), CommonFar A far ∧ 0 < K ∧
          (∀ (κ : Type) (index : κ → ι), (∀ a, X.ServedWith far lead (index a)) →
            ∃ S : FrameServing C mark power W (X.reindex index),
              (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
              ∀ step : ℝ, lead ≤ step → ∀ a, X.LeadsBy far step (index a) →
                (S.actual.test a).geometry.commonStart = X.start (index a)) ∧
          ∀ i, X.ServedWith far lead i →
            ∀ r : RepresentativeAt (C.logarithm (X.sign i) (X.band i) (X.band i))
                (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
              GrowthAt F ((C.logarithm (X.sign i) (X.band i) (X.band i)).value r.representative) (X.input i)
                (X.band i) K ((A.test i).path.referenceLog (X.band i) (X.point i).re)

/-- A chart serves its frame and grows on it at one request, with a lead fixed with the class of the request: the same
lead serves every request which agrees with it before the ceiling of its angles and has its angles at most those of the
request, at every backstep and side weight, with a neighbourhood, a side weight and a number of jets fixed with that
request. Source: `03-separation.tex:191–204`; `04-calculus.tex:59–77,110–127,197–213,795–855,944–963`. -/
def ServesGrowingAt (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ)
    (power : ℝ) (W : PacketRequest m n k b) : Prop :=
  ∃ lead : ℝ, 0 ≤ lead ∧ ∀ W' : PacketRequest m n k b, W.SameBeforeCeiling W' →
    (∀ j, W'.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
    ∃ (near : Set (ComplexSpace n)) (side : ℝ) (jets : ℕ), IsOpen near ∧ complexify b ∈ near ∧
      ServesGrowingTrialsAt C mark order power near jets W' side lead

/-- A chart serves its frame and grows on it for every request with orders at most a bound and angles below one
positive ceiling fixed after the bound.
Source: `04-calculus.tex:59–77,110–127,128–134,197–213,494–537,795–855,944–963`. -/
def ServesGrowing (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ)
    (power : ℝ) : Prop :=
  OrderCeilings (ServesGrowingAt C mark order power)

/-- The ceiling of the angles of a growing service at one bound of the orders. -/
def ServesGrowing.ceiling {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (h : ServesGrowing C mark order power) (T : ℕ) : Fin m → ℝ :=
  OrderCeilings.ceiling h T

theorem ServesGrowing.ceiling_positive {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} (h : ServesGrowing C mark order power) (T : ℕ) (j : Fin m) : 0 < h.ceiling T j :=
  OrderCeilings.ceiling_positive h T j

theorem ServesGrowing.at {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ}
    {power : ℝ} (h : ServesGrowing C mark order power) (T : ℕ) (W : PacketRequest m n k b) (jet : W.jetOrder ≤ T)
    (taylor : W.taylorOrder ≤ T) (below : ∀ j, W.maximumJoinEpsilon j ≤ h.ceiling T j) :
    ServesGrowingAt C mark order power W :=
  OrderCeilings.at h T W jet taylor below

/-- A chart which serves its frame and grows on it serves its frame. -/
theorem ServesGrowing.serves {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} (h : ServesGrowing C mark order power) : ServesFrame C mark order power := by
  refine OrderCeilings.mono h fun W served => ?_
  obtain ⟨lead, lead0, serve⟩ := served
  refine ⟨lead, lead0, fun W' same below => ?_⟩
  obtain ⟨near, side, jets, opened, inside, families⟩ := serve W' same below
  refine ⟨near, side, jets, opened, inside, fun A weight joins jet taylor shorter angular tuned inner less
    powers near' X held fit => ?_⟩
  obtain ⟨far, -, common, -, serving, -⟩ :=
    families A weight joins jet taylor shorter angular tuned inner less powers X held fit
  exact ⟨far, common, serving⟩

/-- A chart which serves its frame and grows on it grows on its frame. -/
theorem ServesGrowing.grows {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} (h : ServesGrowing C mark order power) : FrameGrowth C mark order power := by
  refine OrderCeilings.mono h fun W served => ?_
  obtain ⟨lead, lead0, serve⟩ := served
  obtain ⟨near, side, jets, opened, inside, families⟩ :=
    serve W (PacketRequest.SameBeforeCeiling.refl W) fun _ => le_rfl
  refine ⟨near, side, lead, jets, opened, inside, lead0, fun A weight joins jet taylor back angular tuned inner less
    powers near' X held fit => ?_⟩
  obtain ⟨far, K, common, K0, -, growth⟩ :=
    families A weight joins jet taylor back angular tuned inner less powers X held fit
  exact ⟨far, K, common, K0, growth⟩

#print axioms FrameGrowth.raise
#print axioms JointGrowth.ServesRequestIn.frameGrowthIn
#print axioms JointGrowth.ServesRequestAt.frameGrowthLed
#print axioms FrameGrowthLed.targetGrowth_at
#print axioms FrameGrowthIn.targetGrowth_at
#print axioms FrameGrowth.targetGrowth
#print axioms ServesGrowing.serves
#print axioms ServesGrowing.grows

end Hilbert16.CleanRoom

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Definitions of the room service of a served chart

The definitions of `Hilbert16.CleanRoom.Calculus.RoomService` which the law of a list reads: the depth below the real
ray, the bounds of the served rooms, the service of one request with these bounds, slow backgrounds in a neighbourhood,
the rooms of the service below ceilings or below one ceiling, and the room service. They stand below the joint law
(`Hilbert16.CleanRoom.JointLaw`); the theorems about them stay in `Hilbert16.CleanRoom.Calculus.RoomService`.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,276–277,1335–1350`;
`04-calculus.tex:34–77,223–241,663–713,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A depth below the real ray. It reads the free path, the real column and the real input, and it is continuous where
the free coordinates are positive, as they are at every real input of a test. It is positive at the real inputs of the
served tests (`RoomBounds.positive`). Source: `03-separation.tex:276–277`; `04-calculus.tex:675–687,905–922`. -/
structure RayDepth (K : PacketCore Tag F n b) where
  value : (ℂ → Fin k → ℂ) → ℝ → Space (n + k) → ℝ
  continuous : ∀ P : FreePath F, TunedFreeRules P →
    ContinuousOn (fun x : ℝ × Space (n + k) => value P.freeLog x.1 x.2) {x | ∀ l, 0 < x.2 (Fin.natAdd n l)}

/-- The bounds of the rooms of served tests which do not depend on the reference family: the side weight and the buffer
power. The depth is positive at the real inputs of the served tests, and the first rooms reach below the real ray to
it, up to one constant of the serving.
Source: `02-flags.tex:581–634`; `03-separation.tex:36–54,114–147,276–277`; `04-calculus.tex:46–52`. -/
structure RoomBounds {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    {near : Set (ComplexSpace n)} {order : ℕ} {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {X : FrameTrials K near order A}
    (S : FrameServing K mark power W X) (side : ℝ) (depth : RayDepth K) (D : ℝ) : Prop where
  weight : ∀ i, (S.actual.test i).geometry.sideWeight ≤ side
  buffer : ∀ i, (S.actual.test i).geometry.bufferPower ≤ 8
  positive : ∀ i u, (S.actual.test i).geometry.commonStart < u →
    0 < depth.value (S.actual.test i).path.freeLog u (packetRealSourcePath (S.actual.test i) u)
  first : ∀ i sign (j : Fin m), j.val = 0 → ∀ u, (S.actual.test i).geometry.commonStart < u →
    ((S.actual.test i).geometry.room sign j).lower u ≤ -(min (1 / (S.actual.test i).path.rate j u)
      (depth.value (S.actual.test i).path.freeLog u (packetRealSourcePath (S.actual.test i) u)) / D)

/-- The service of one finite request with the bounds of the rooms, at a number of jets fixed before the request, a
side weight and a lead.
Source: `02-flags.tex:305–336,581–634,659–697`; `03-separation.tex:91–147`;
`04-calculus.tex:36–77,199–202,223–241,795–855`. -/
def ServesRoomsAt (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (depth : RayDepth K) (jets : ℕ) (W : PacketRequest m n k b) (side lead : ℝ) :
    Prop :=
  ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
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

/-- The service of one finite request with the bounds of the rooms, at a number of jets fixed before the request. The
lead is fixed with the class of the request: the same lead serves every request which agrees with it before the ceiling
of its angles and has its angles at most those of the request, at every backstep and side weight, with a side weight
fixed with that request.
Source: `02-flags.tex:305–336,581–634,659–697`; `03-separation.tex:91–147,191–204`;
`04-calculus.tex:36–77,199–202,223–241,795–855`. -/
def ServesRoomsWith (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (depth : RayDepth K) (jets : ℕ) (W : PacketRequest m n k b) : Prop :=
  ∃ lead : ℝ, 0 ≤ lead ∧ ∀ W' : PacketRequest m n k b, W.SameBeforeCeiling W' →
    (∀ j, W'.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) → ∃ side : ℝ,
    ServesRoomsAt K mark order power near depth jets W' side lead

/-- The side weight selected for the whole request of a room service, before the reference family.
Source: `03-separation.tex:43–54,91–97,139–145`; `04-calculus.tex:299–303`. -/
def ServesRoomsWith.selectedSide {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near : Set (ComplexSpace n)} {depth : RayDepth C} {jets : ℕ} {W : PacketRequest m n k b}
    (service : ServesRoomsWith C mark order power near depth jets W) : ℝ :=
  ((Classical.choose_spec service).2 W (PacketRequest.SameBeforeCeiling.refl W) (fun _ => le_rfl)).choose

/-- The selected side weight serves every reference family of the request and bounds the served weights. -/
theorem ServesRoomsWith.atSelectedSide {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near : Set (ComplexSpace n)} {depth : RayDepth C} {jets : ℕ} {W : PacketRequest m n k b}
    (service : ServesRoomsWith C mark order power near depth jets W) :
    ∃ lead : ℝ, 0 ≤ lead ∧ ServesRoomsAt C mark order power near depth jets W service.selectedSide lead :=
  ⟨service.choose, service.choose_spec.1,
    (service.choose_spec.2 W (PacketRequest.SameBeforeCeiling.refl W) (fun _ => le_rfl)).choose_spec⟩

/-- The real backgrounds have bounded real jets up to one order along the strip tests with values in a given
neighbourhood, slow after their starts. Source: `04-calculus.tex:46–57,663–694`. -/
def SlowBackgroundsIn (K : PacketCore Tag F n b) (near : Set (ComplexSpace n)) (J : ℕ) : Prop :=
  ∃ jets : ℕ, ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι), jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder →
    (∀ i, TunedFreeRules (A.test i).path) →
    ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near →
      (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) → O.SlowAfter O.start →
      ∃ (M : ℝ) (H : RateThreshold m), 0 < M ∧ CommonFar A H ∧
        ∀ i (lower t : ℝ), lower < t → (A.test i).workingAnchor - R₁.backstep ≤ lower →
          O.start i ≤ lower → FreeRay K (A.test i).path lower → H.Ready (A.test i).path t →
          ∀ l a, a ≤ J → |iteratedDeriv a (fun s : ℝ => K.realBackgroundFunction
            (freePathInput (A.test i).path (O.reference i) s) l) t| ≤ M

/-- The rooms of the service in one neighbourhood of the ordinary point: one depth and ONE positive ceiling of the
angles, fixed before the orders, and for each bound of the orders one number of jets for all finite requests with orders
at most the bound and angles below the ceiling. The joins are fixed first and every further derivative order follows on
the same path, so the angles do not shrink with the orders; the number of jets is fixed before the angles of the
request.
Source: `02-flags.tex:581–634,659–697`; `03-separation.tex:91–147,276–277`;
`04-calculus.tex:34–77,128–134,199–202,223–241,494–537,660–673,795–855`. -/
def ServiceRooms (V : ServedChart C) (near : Set (ComplexSpace n)) : Prop :=
  ∃ depth : RayDepth V.chart, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∀ T : ℕ, ∃ jets : ℕ,
    ∀ power : ℝ, 2 < power → power ≤ V.power → ∀ W : PacketRequest m n k b,
      W.jetOrder ≤ T → W.taylorOrder ≤ T → (∀ j, W.maximumJoinEpsilon j ≤ ceiling j) →
        ServesRoomsWith V.chart V.mark V.order power near depth jets W

/-- The rooms of the service below one ceiling of the angles fixed before the orders: the rooms of the service. -/
def OneCeilingRooms (V : ServedChart C) (near : Set (ComplexSpace n)) : Prop :=
  ServiceRooms V near

/-- A served chart whose service reads one neighbourhood of the ordinary point at every finite request and every order.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,223–241,663–694`. -/
structure RoomService (V : ServedChart C) (near : Set (ComplexSpace n)) : Prop where
  neighbourhood : RealNeighbourhood V.chart near
  slow : ∀ J, SlowBackgroundsIn V.chart near J
  rooms : ServiceRooms V near

end Hilbert16.CleanRoom.JointGrowth

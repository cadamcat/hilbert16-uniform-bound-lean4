import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularChartLaw
import Hilbert16.CleanRoom.Calculus.BoundedRows
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartGrowth
import Hilbert16.CleanRoom.Calculus.CloseBandsSupply
import Hilbert16.CleanRoom.Calculus.CloseColumns
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.FirstBandDepth
import Hilbert16.CleanRoom.Calculus.FirstBandSlack
import Hilbert16.CleanRoom.Calculus.FirstBandTube
import Hilbert16.CleanRoom.Calculus.FrameMembers
import Hilbert16.CleanRoom.Calculus.GapBoundBands
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.LabelPull
import Hilbert16.CleanRoom.Calculus.LabelSlotChart
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackTwoPath
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.MemberRestart
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedNativeContour
import Hilbert16.CleanRoom.Calculus.PreparedNumericalSlack
import Hilbert16.CleanRoom.Calculus.ProvisionalBands
import Hilbert16.CleanRoom.Calculus.ProvisionalFirstTube
import Hilbert16.CleanRoom.Calculus.ProvisionalGeometry
import Hilbert16.CleanRoom.Calculus.ProvisionalMember
import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomGaps
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedGeometry
import Hilbert16.CleanRoom.Calculus.SolvedMember
import Hilbert16.CleanRoom.Calculus.SolvedPhase
import Hilbert16.CleanRoom.Calculus.SolvedRequests
import Hilbert16.CleanRoom.Calculus.SolvedSlotCore
import Hilbert16.CleanRoom.Calculus.SolvedThresholds
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.StripHardConstants
import Hilbert16.CleanRoom.Calculus.StripVerticalJets
import Hilbert16.CleanRoom.Calculus.TagInclusion
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TaylorReferenceBackground
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialGrowth
import Hilbert16.CleanRoom.Calculus.TrialPointReads
import Hilbert16.CleanRoom.Calculus.TrialReadiness
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSlotSlow
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Compat
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
import Hilbert16.RequestRooms.AngularRooms
/-! # A core of the graph over a sheet room serves its frame

A core of the graph over a sheet room, whose backgrounds and logarithms contain those of the old chart pulled back along
the band sheets, serves its frame when the old chart grows on its frame, exactly as a solved slot over the room of the
graph does: the provisional family over its trials is a family of the graph over the sheet room, and the far targets,
the jets and the gaps of its solved determinations hold there. So the wide chart of the solved slots is served, and
every solved slot has a wide frame.
Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:91–147`;
`04-calculus.tex:36–127,223–241,663–694,795–855,905–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- The room service without the bounds of the rooms: one neighbourhood of the ordinary point serves, for each bound of
the orders, every finite request with orders at most the bound and angles below one positive ceiling fixed after the
bound, and the real backgrounds have bounded real jets of every order there.
The room service adds a depth of the first rooms below the real ray.
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,128–134,223–241,494–537,663–694`. -/
structure JointGrowth.RoomServes {T₁ : Type} {C : PacketCore T₁ F n b} (V : ServedChart C) (near : Set (ComplexSpace n)) :
    Prop where
  neighbourhood : RealNeighbourhood V.chart near
  slow : ∀ J, JointGrowth.SlowBackgroundsIn V.chart near J
  serves : OrderCeilings (JointGrowth.ServesRequestIn V.chart V.mark V.order V.power near)

/-- The room service serves in one neighbourhood below its ceiling. -/
theorem JointGrowth.RoomService.toServes {T₁ : Type} {C : PacketCore T₁ F n b} {V : ServedChart C}
    {near : Set (ComplexSpace n)} (S : JointGrowth.RoomService V near) : JointGrowth.RoomServes V near :=
  ⟨S.neighbourhood, S.slow, S.servesAll⟩

/-- The service in one neighbourhood with the rooms of one depth is the room service. -/
theorem JointGrowth.RoomServes.withRooms {T₁ : Type} {C : PacketCore T₁ F n b} {V : ServedChart C}
    {near : Set (ComplexSpace n)} (S : JointGrowth.RoomServes V near) (rooms : JointGrowth.ServiceRooms V near) :
    JointGrowth.RoomService V near :=
  ⟨S.neighbourhood, S.slow, rooms⟩

/-- A member on reindexed trials is a member on the trials at its index. -/
def FrameMember.ofReindex {T₁ : Type} {C : PacketCore T₁ F n b} {mark' : (ℂ → Fin k → ℂ) → Bool → Fin m → T₁}
    {power : ℝ} {W' : PacketRequest m n k b} {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι κ : Type} {A : ControlledPacketTests F b₁ R₁ ι} {Y : FrameTrials C near order A}
    {index : κ → ι} {x : κ} {weight' constant bound : ℝ} {polylog : ℕ} {error : VanishingModulus}
    (M : FrameMember C mark' power W' (Y.reindex index) x weight' constant bound polylog error) :
    FrameMember C mark' power W' Y (index x) weight' constant bound polylog error :=
  { M with }

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The data of a service of a solved request: one neighbourhood, a side weight, a lead and an order, chosen before the
family, which serve the trials served with the lead (`FrameTrials.ServedWith`) in the neighbourhood, the trials which
lead their starts from their starts on, with growth of the own logarithms at their points.
Source: `04-calculus.tex:59–77,110–127,197–213,795–855,944–963`. -/
def _root_.Hilbert16.CleanRoom.ServesGrowingIn (C : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag)
    (order : ℕ) (power : ℝ) (near : Set (ComplexSpace n)) (W : PacketRequest m n k b) : Prop :=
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

/-- The service of a solved request with growth of the own logarithms and the bounds of the rooms at one depth.
Source: `03-separation.tex:276–277`; `04-calculus.tex:59–77,110–127,197–213,675–687,795–855,905–963`. -/
def _root_.Hilbert16.CleanRoom.ServesGrowingRoomsIn (C : PacketCore Tag F n b)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ) (near : Set (ComplexSpace n))
    (depth : JointGrowth.RayDepth C) (W : PacketRequest m n k b) : Prop :=
  ∃ (side lead : ℝ) (jets : ℕ), 0 ≤ lead ∧
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger → (∀ i, (A.test i).path.anchor - W.backstep ≤ X.start i) →
        ∃ (far : RateThreshold m) (K D : ℝ), CommonFar A far ∧ 0 < K ∧ 0 < D ∧
          (∀ (κ : Type) (index : κ → ι), (∀ a, X.ServedWith far lead (index a)) →
            ∃ S : FrameServing C mark power W (X.reindex index), JointGrowth.RoomBounds S side depth D ∧
              (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
              ∀ step : ℝ, lead ≤ step → ∀ a, X.LeadsBy far step (index a) →
                (S.actual.test a).geometry.commonStart = X.start (index a)) ∧
          ∀ i, X.ServedWith far lead i →
            ∀ r : RepresentativeAt (C.logarithm (X.sign i) (X.band i) (X.band i))
                (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
              GrowthAt F ((C.logarithm (X.sign i) (X.band i) (X.band i)).value r.representative) (X.input i)
                (X.band i) K ((A.test i).path.referenceLog (X.band i) (X.point i).re)

/-- The service of a solved request with growth of the own logarithms and the bounds of the rooms at one depth, at a
number of jets fixed before the request.
Source: `03-separation.tex:276–277`; `04-calculus.tex:59–77,110–127,197–213,675–687,795–855,905–963`. -/
def _root_.Hilbert16.CleanRoom.ServesGrowingRoomsAt (C : PacketCore Tag F n b)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ) (near : Set (ComplexSpace n))
    (depth : JointGrowth.RayDepth C) (jets : ℕ) (W : PacketRequest m n k b) (side lead : ℝ) : Prop :=
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : FrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger → (∀ i, (A.test i).path.anchor - W.backstep ≤ X.start i) →
        ∃ (far : RateThreshold m) (K D : ℝ), CommonFar A far ∧ 0 < K ∧ 0 < D ∧
          (∀ (κ : Type) (index : κ → ι), (∀ a, X.ServedWith far lead (index a)) →
            ∃ S : FrameServing C mark power W (X.reindex index), JointGrowth.RoomBounds S side depth D ∧
              (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
              ∀ step : ℝ, lead ≤ step → ∀ a, X.LeadsBy far step (index a) →
                (S.actual.test a).geometry.commonStart = X.start (index a)) ∧
          ∀ i, X.ServedWith far lead i →
            ∀ r : RepresentativeAt (C.logarithm (X.sign i) (X.band i) (X.band i))
                (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
              GrowthAt F ((C.logarithm (X.sign i) (X.band i) (X.band i)).value r.representative) (X.input i)
                (X.band i) K ((A.test i).path.referenceLog (X.band i) (X.point i).re)

/-- The service of a solved request with growth of the own logarithms and the bounds of the rooms at one depth, at a
number of jets fixed before the request, with a lead fixed with the class of the request: the same lead serves every
request which agrees with it before the ceiling of its angles and has its angles at most those of the request, at every
backstep and side weight, with a side weight fixed with that request.
Source: `03-separation.tex:191–204,276–277`; `04-calculus.tex:59–77,110–127,197–213,675–687,795–855,905–963`. -/
def _root_.Hilbert16.CleanRoom.ServesGrowingRoomsWith (C : PacketCore Tag F n b)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ) (near : Set (ComplexSpace n))
    (depth : JointGrowth.RayDepth C) (jets : ℕ) (W : PacketRequest m n k b) : Prop :=
  ∃ lead : ℝ, 0 ≤ lead ∧ ∀ W' : PacketRequest m n k b, W.SameBeforeCeiling W' →
    (∀ j, W'.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) → ∃ side : ℝ,
    ServesGrowingRoomsAt C mark order power near depth jets W' side lead

/-- A service with growth and rooms at a side weight and a lead serves at every larger number of jets. -/
theorem _root_.Hilbert16.CleanRoom.ServesGrowingRoomsAt.moreJets {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)}
    {depth : JointGrowth.RayDepth C} {jets jets' : ℕ} {W : PacketRequest m n k b} {side lead : ℝ}
    (h : ServesGrowingRoomsAt C mark order power near depth jets W side lead) (le : jets ≤ jets') :
    ServesGrowingRoomsAt C mark order power near depth jets' W side lead :=
  fun A weight joins jet taylor => h A weight joins (le.trans jet) (le.trans taylor)

theorem _root_.Hilbert16.CleanRoom.ServesGrowingRoomsWith.served {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)}
    {depth : JointGrowth.RayDepth C} {jets : ℕ} {W : PacketRequest m n k b}
    (h : ServesGrowingRoomsWith C mark order power near depth jets W) :
    ServesGrowingRoomsIn C mark order power near depth W := by
  obtain ⟨lead, lead0, serve⟩ := h
  obtain ⟨side, families⟩ := serve W (PacketRequest.SameBeforeCeiling.refl W) fun _ => le_rfl
  exact ⟨side, lead, jets, lead0, families⟩

/-- A service with growth and rooms at a number of jets serves at every larger number. -/
theorem _root_.Hilbert16.CleanRoom.ServesGrowingRoomsWith.moreJets {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)}
    {depth : JointGrowth.RayDepth C} {jets jets' : ℕ} {W : PacketRequest m n k b}
    (h : ServesGrowingRoomsWith C mark order power near depth jets W) (le : jets ≤ jets') :
    ServesGrowingRoomsWith C mark order power near depth jets' W := by
  obtain ⟨lead, lead0, serve⟩ := h
  refine ⟨lead, lead0, fun W' same below => ?_⟩
  obtain ⟨side, families⟩ := serve W' same below
  exact ⟨side, families.moreJets le⟩

/-- A service with growth and rooms serves with the bounds of the rooms at the same number of jets. -/
theorem _root_.Hilbert16.CleanRoom.ServesGrowingRoomsWith.rooms {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)}
    {depth : JointGrowth.RayDepth C} {jets : ℕ} {W : PacketRequest m n k b}
    (h : ServesGrowingRoomsWith C mark order power near depth jets W) :
    JointGrowth.ServesRoomsWith C mark order power near depth jets W := by
  obtain ⟨lead, lead0, serve⟩ := h
  refine ⟨lead, lead0, fun W' same below => ?_⟩
  obtain ⟨side, families⟩ := serve W' same below
  refine ⟨side, fun A weight joins jet taylor angular tuned inner less powers near' X held fit starts => ?_⟩
  obtain ⟨far, -, D, common, -, D0, serving, -⟩ :=
    families A weight joins jet taylor angular tuned inner less powers X held fit starts
  exact ⟨far, common, D, D0, serving⟩

/-- A service with growth and rooms is a service with growth. -/
theorem _root_.Hilbert16.CleanRoom.ServesGrowingRoomsIn.growing {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)}
    {depth : JointGrowth.RayDepth C} {W : PacketRequest m n k b}
    (h : ServesGrowingRoomsIn C mark order power near depth W) : ServesGrowingIn C mark order power near W := by
  obtain ⟨side, lead, jets, lead0, families⟩ := h
  refine ⟨side, lead, jets, lead0, fun A weight joins jet taylor back angular tuned inner less powers near' X held fit => ?_⟩
  have starts (i : _) : (A.test i).path.anchor - W.backstep ≤ X.start i := by
    have := (A.test i).working_anchor_after_tuning
    have := X.start_after i
    linarith
  obtain ⟨far, K, D, common, K0, -, serving, grows⟩ :=
    families A weight joins jet taylor angular tuned inner less powers X held fit starts
  exact ⟨far, K, common, K0, fun κ index ready => (serving κ index ready).elim fun S h => ⟨S, h.2.1, h.2.2⟩, grows⟩

/-- A service with growth and rooms at a side weight and a lead serves its frame with growth at them. -/
theorem _root_.Hilbert16.CleanRoom.ServesGrowingRoomsAt.growingAt {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)}
    {depth : JointGrowth.RayDepth C} {jets : ℕ} {W : PacketRequest m n k b} {side lead : ℝ}
    (h : ServesGrowingRoomsAt C mark order power near depth jets W side lead) :
    ServesGrowingTrialsAt C mark order power near jets W side lead := by
  intro n₁ b₁ R₁ ι A weight joins jet taylor back angular tuned inner less powers near' X held fit
  have starts (i : _) : (A.test i).path.anchor - W.backstep ≤ X.start i := by
    have := (A.test i).working_anchor_after_tuning
    have := X.start_after i
    linarith
  obtain ⟨far, K, D, common, K0, -, serving, grows⟩ :=
    h A weight joins jet taylor angular tuned inner less powers X held fit starts
  exact ⟨far, K, common, K0, fun κ index ready => (serving κ index ready).elim fun S h => ⟨S, h.2.1, h.2.2⟩, grows⟩

/-- A service with growth and rooms serves with the bounds of the rooms. -/
theorem _root_.Hilbert16.CleanRoom.ServesGrowingRoomsIn.rooms {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)}
    {depth : JointGrowth.RayDepth C} {W : PacketRequest m n k b}
    (h : ServesGrowingRoomsIn C mark order power near depth W) :
    JointGrowth.ServesRoomsIn C mark order power near depth W := by
  obtain ⟨side, lead, jets, lead0, families⟩ := h
  refine ⟨side, lead, jets, lead0, fun A weight joins jet taylor angular tuned inner less powers near' X held fit starts => ?_⟩
  obtain ⟨far, -, D, common, -, D0, serving, -⟩ :=
    families A weight joins jet taylor angular tuned inner less powers X held fit starts
  exact ⟨far, common, D, D0, serving⟩

/-- The first lower edge of a cut member lies below the smaller of the inverse rate and the depth over the larger of
the constant of the members and the inverse of the smaller of one and the constant of the cut. -/
theorem cutFirst_le {r d K Dm D L : ℝ} (r0 : 0 < r) (d0 : 0 ≤ d) (d1 : d ≤ 1) (K0 : 0 < K) (Dm0 : 0 < Dm)
    (hD : D = max Dm (1 / min 1 K)) (low : L ≤ -(min (1 / r) d / Dm)) :
    max L (-(1 / max r (1 / K))) ≤ -(min (1 / r) d / D) := by
  have k0 : 0 < min 1 K := lt_min one_pos K0
  have DmD : Dm ≤ D := hD ▸ le_max_left _ _
  have kD : 1 / min 1 K ≤ D := hD ▸ le_max_right _ _
  have D0 : 0 < D := lt_of_lt_of_le Dm0 DmD
  have μ0 : 0 ≤ min (1 / r) d := le_min (by positivity) d0
  have μ1 : min (1 / r) d ≤ 1 := (min_le_right _ _).trans d1
  have μr : min (1 / r) d ≤ 1 / r := min_le_left _ _
  set μ := min (1 / r) d
  have h1 : μ / D ≤ μ / Dm := div_le_div_of_nonneg_left μ0 Dm0 DmD
  have h2 : μ / D ≤ μ * min 1 K := by
    rw [div_le_iff₀ D0]
    have one : 1 ≤ D * min 1 K := (div_le_iff₀ k0).mp kD
    linarith [mul_le_mul_of_nonneg_left one μ0]
  have h3 : μ * min 1 K ≤ 1 / max r (1 / K) := by
    rcases le_total r (1 / K) with h | h
    · rw [max_eq_right h, one_div_one_div]
      linarith [mul_le_mul_of_nonneg_right μ1 k0.le, min_le_right 1 K]
    · rw [max_eq_left h]
      linarith [mul_le_of_le_one_right μ0 (min_le_left 1 K)]
  exact max_le (low.trans (neg_le_neg h1)) (neg_le_neg (h2.trans h3))

/-- The depth of the first band below the real ray along the free paths, as a depth of a core of the graph.
Source: `03-separation.tex:276–277`; `04-calculus.tex:675–687,905–922`. -/
def firstRayDepth (Z : PacketCore G.graph.Lift F n b) : JointGrowth.RayDepth Z where
  value := fun φ t x => G.firstBandDepth φ t x
  continuous := fun P _ => (G.firstBandDepth_continuous P.freeLog).continuousOn

/-- The old request of the solved gaps for a served request: joins sixteen times those of the request, the Taylor
order at least twenty-four, and a backstep one beyond. Source: `04-calculus.tex:46–77,795–869`. -/
def roomOldRequest (Wq : PacketRequest m n k b) : PacketRequest m (n + q) k (Fin.append b u) :=
  plainRequest (concentricRoom (Fin.append b u) one_pos) (fun j => 16 * Wq.maximumJoinEpsilon j)
    (fun j => by have := Wq.maximumJoinEpsilon_positive j; positivity) 0 (max 24 Wq.taylorOrder) (Wq.backstep + 1)
    (by linarith [Wq.backstep_positive])

/-- A request with its orders replaced by equal ones is the request. -/
theorem withOrders_eq (W : PacketRequest m n k b) {a t : ℕ} (ha : W.jetOrder = a) (ht : W.taylorOrder = t) :
    ({ W with jetOrder := a, taylorOrder := t } : PacketRequest m n k b) = W := by
  subst ha
  subst ht
  rfl

/-- The old request at a lead has its backstep at most two beyond the request and the lead. -/
theorem roomOldRequest_backstep_le (Wq : PacketRequest m n k b) {lead : ℝ} (lead0 : 0 ≤ lead) :
    (roomOldRequest (q := q) (u := u) Wq).backstep ≤ Wq.backstep + lead + 2 := by
  change Wq.backstep + 1 ≤ Wq.backstep + lead + 2
  linarith

set_option maxHeartbeats 1600000 in
/-- A core of the graph over a sheet room serves one request in the neighbourhood of its slow backgrounds within a
concentric room, from the solved gaps of the old request read from a lead past the cuts, in a real neighbourhood which
contains that room; the backstep of the old request is two beyond the request and the lead, and the lead of the service
is one beyond the lead of the gaps. The first rooms of the served tests reach below the real ray to the depth of the
first band, up to one constant. The trials which lead their starts by a step of at least the lead of the service are
served from their starts on.
Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:91–147,461–482,1380–1389`;
`04-calculus.tex:36–127,223–241,663–694,795–855,905–1004`. -/
theorem roomChart_servesAt (anchors : PacketRegimeWitness C₀) (weight0 : 0 ≤ weight) (σ : G.SheetRoom)
    {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    {basePower : ℝ} (baseGt : 2 < basePower) (baseLe : basePower ≤ 2 + (min 4 G.outer - 2) / 3)
    (Wq : PacketRequest m n k b) {V : Set (Space n)} {sideG : ℝ} {joinG : Fin m → ℝ} {jetsG : ℕ} {lead : ℝ}
    (lead0 : 0 ≤ lead) (joinG0 : ∀ j, 0 < joinG j ∧ (j ∈ Finset.univ → 4 * Wq.maximumJoinEpsilon j ≤ joinG j))
    (gapsAt : G.RoomSolvedGapsLed σ ((roomOldRequest Wq).withBackstep (Wq.backstep + lead + 2)
      (roomOldRequest_backstep_le Wq lead0)) (max G.order (max 24 Wq.taylorOrder)) (max 24 Wq.taylorOrder)
      (Wq.backstep + lead + 1) V sideG joinG jetsG lead)
    {ρ : ℝ} (ρ0 : 0 < ρ)
    (roomInside : ∀ x : Space n, complexify x ∈ (concentricRoom b ρ0).larger → x ∈ V ∩ σ.ordinary)
    {nearP : Set (ComplexSpace n)}
    (slowP : JointGrowth.SlowBackgroundsIn Z nearP
      (max Wq.jetOrder jetsG + max Wq.taylorOrder jetsG + max 24 Wq.taylorOrder + 7 + 1)) :
    ∃ side : ℝ, ServesGrowingRoomsAt Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
      basePower (nearP ∩ (concentricRoom b ρ0).larger) (G.firstRayDepth Z)
      (max (max slowP.jets 2) (max 2 (max Wq.jetOrder jetsG + max Wq.taylorOrder jetsG + max 24 Wq.taylorOrder + 7)))
      Wq side (lead + 1) := by
  classical
  have realTag := slot.lift
  have fb : Z.firstBand = S.context.firstBand := Fin.ext (Z.firstBand_zero.trans S.context.firstBand_zero.symm)
  have fb0 : S.context.firstBand.val = 0 := S.context.firstBand_zero
  -- the powers
  set p₁ : ℝ := min 4 G.outer with hp₁
  have p₁gt : 2 < p₁ := lt_min (by norm_num) G.outer_large
  have p₁le4 : p₁ ≤ 4 := min_le_left _ _
  have p₁out : p₁ ≤ G.outer := min_le_right _ _
  set p₂ : ℝ := 2 + 2 * (p₁ - 2) / 3 with hp₂
  have baseLt : basePower < p₂ := by
    rw [hp₂]
    linarith only [baseLe, p₁gt]
  have p₂Lt : p₂ < p₁ := by rw [hp₂]; linarith
  -- the column constant of the solved geometries
  obtain ⟨κc, κc1, memberGeoms⟩ := G.exists_memberGeometries
  set Tq : ℕ := max 24 Wq.taylorOrder with hTq
  set ord : ℕ := max G.order Tq with hord
  -- the side weight, the least angle and the room of the provisional request, whose backstep is one beyond the
  -- request and the lead
  obtain ⟨weight₀, wLarge, wReq, wDom⟩ := nativeContour_sideWeight F (max Wq.minimumSideWeight sideG)
  obtain ⟨least, least0, leastHalf, leastJoins⟩ :=
    exists_leastAngle Wq.maximumJoinEpsilon Wq.maximumJoinEpsilon_positive
  let Rp : PacketRequest m n k b := { provisionalRequest Wq (concentricRoom b ρ0) sideG jetsG jetsG with
    backstep := Wq.backstep + lead + 1
    backstep_positive := by linarith [Wq.backstep_positive] }
  set Np : ℕ := Rp.jetOrder + Rp.taylorOrder + Tq + 7 with hNp
  have trialFamilies : G.TrialProvisionalIn σ Z Rp Np κc weight₀ least basePower p₂ p₁ Wq.maximumJoinEpsilon nearP
      (max slowP.jets 2) := G.exists_roomTrialProvisional_at anchors σ slot Rp
    (N := Np) (by omega) (by omega) (e := κc) (by linarith) (weight₀ := weight₀) (least := least)
    (basePower := basePower) (p₂ := p₂) (p₁ := p₁) (join := Wq.maximumJoinEpsilon) wLarge wReq
    (fun r j pos _ => wDom r j pos) (by linarith) baseLt p₂Lt p₁le4 p₁out least0 leastHalf
    (fun j => ⟨(leastJoins j).1, by linarith [(leastJoins j).2]⟩) (fun j => le_rfl) slowP
  set jetsP : ℕ := max slowP.jets 2 with hjetsP
  -- the side weight, the lead and the orders of the trials
  refine ⟨weight₀, ?_⟩
  intro n₁ b₁ R₁ ι A sides joins jetOrd taylorOrd angular explicit inner less powers near' Y held fit starts
  have tuned (i : ι) := (explicit i).tuned
  replace jetOrd : max jetsP (max 2 Np) ≤ R₁.jetOrder := jetOrd
  replace taylorOrd : max jetsP (max 2 Np) ≤ R₁.taylorOrder := taylorOrd
  have jP : jetsP ≤ R₁.jetOrder := (le_max_left _ _).trans jetOrd
  have tP : jetsP ≤ R₁.taylorOrder := (le_max_left _ _).trans taylorOrd
  have two₁ : 2 ≤ R₁.jetOrder := ((le_max_left 2 Np).trans (le_max_right jetsP _)).trans jetOrd
  have NpLe : Np ≤ R₁.taylorOrder := ((le_max_right 2 Np).trans (le_max_right jetsP _)).trans taylorOrd
  have shape : LeftSlack.BlockShape F := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  -- the trials which lead their starts by the lead of the service, with the whole family slow from there on, get
  -- provisional members from the lead before their starts
  let SlowSome : Prop := Y.tests.SlowAfter (fun i => Y.start i - (lead + 1))
  let early (i : ι) : Prop := SlowSome ∧ (A.test i).workingAnchor - R₁.backstep < Y.start i - (lead + 1) ∧
    ∀ t : ℝ, Y.start i - (lead + 1) < t → freePathInput (A.test i).path (Y.tests.reference i) t ∈ Z.realDomain
  let δ (i : ι) : ℝ := if early i then lead + 1 else 0
  have δ0 (i : ι) : 0 ≤ δ i := by
    by_cases h : early i
    · simp only [δ, if_pos h]
      linarith
    · simp only [δ, if_neg h]
      exact le_rfl
  have δσ (i : ι) : δ i ≤ lead + 1 := by
    by_cases h : early i
    · simp only [δ, if_pos h]
      exact le_rfl
    · simp only [δ, if_neg h]
      linarith
  have δe (i : ι) (h : early i) : δ i = lead + 1 := by simp only [δ, if_pos h]
  let start' (i : ι) : ℝ := Y.start i - δ i
  have startLe (i : ι) : start' i ≤ Y.start i := by
    simp only [start']
    linarith [δ0 i]
  have startAfter (i : ι) : (A.test i).workingAnchor - R₁.backstep ≤ start' i := by
    by_cases h : early i
    · simp only [start', δ, if_pos h]
      exact h.2.1.le
    · simp only [start', δ, if_neg h, sub_zero]
      exact Y.start_after i
  have startSlow : Y.tests.SlowAfter start' := by
    by_cases h : SlowSome
    · exact StripTests.SlowAfter.later h fun i => by
        simp only [start']
        linarith [δσ i]
    · have same : start' = Y.start := funext fun i => by
        have : ¬ early i := fun e => h e.1
        simp only [start', δ, if_neg this, sub_zero]
      rw [same]
      exact Y.slow
  have startReal (i : ι) (t : ℝ) (ht : start' i < t) :
      freePathInput (A.test i).path (Y.tests.reference i) t ∈ Z.realDomain := by
    by_cases h : early i
    · simp only [start', δ, if_pos h] at ht
      exact h.2.2 t ht
    · simp only [start', δ, if_neg h, sub_zero] at ht
      exact Y.real_room i t ht
  -- the trials twice: from their starts, and from the earlier starts
  let e2 : ι ⊕ ι → ι := Sum.elim id id
  let start2 : ι ⊕ ι → ℝ := Sum.elim Y.start start'
  have start2Le (x : ι ⊕ ι) : start2 x ≤ (Y.reindex e2).start x := by
    rcases x with i | i
    · exact le_rfl
    · exact startLe i
  have start2After (x : ι ⊕ ι) : ((A.reindex e2).test x).workingAnchor - R₁.backstep ≤ start2 x := by
    rcases x with i | i
    · exact Y.start_after i
    · exact startAfter i
  have start2Slow : (Y.reindex e2).tests.SlowAfter start2 :=
    (startSlow.reindex e2).later fun x => by
      rcases x with i | i
      · exact startLe i
      · exact le_rfl
  have start2Real (x : ι ⊕ ι) (t : ℝ) (ht : start2 x < t) :
      freePathInput ((A.reindex e2).test x).path ((Y.reindex e2).tests.reference x) t ∈ Z.realDomain := by
    rcases x with i | i
    · exact Y.real_room i t ht
    · exact startReal i t ht
  let Ye := (Y.reindex e2).earlier start2 start2Le start2After start2Slow start2Real
  have startsE (x : ι ⊕ ι) : ((A.reindex e2).test x).path.anchor - Rp.backstep ≤ Ye.start x := by
    rcases x with i | i
    · change (A.test i).path.anchor - (Wq.backstep + lead + 1) ≤ Y.start i
      linarith [starts i]
    · change (A.test i).path.anchor - (Wq.backstep + lead + 1) ≤ Y.start i - δ i
      linarith [starts i, δσ i]
  -- the provisional family over the trials
  obtain ⟨Hp, c, error, thin, M, commonP, cW, cP, cJ, cL, thin0, thinOne, thinWidth, M0, provisional⟩ :=
    trialFamilies (A.reindex e2) jP tP two₁ (by omega) (fun x => tuned (e2 x)) Ye (held.trans inter_subset_left)
      (held.trans inter_subset_right) startsE
  -- settings with a negative constant have no members
  by_cases cPos : 0 < c.constant + 4 + 100
  swap
  · have none (i : ι) (ready : Hp.Ready (A.test i).path (Y.point i).re) : False := by
      obtain ⟨lower₁, g₁, smooth₁, Pm₁, -⟩ := provisional PUnit (fun _ => Sum.inl i) (fun _ => (Y.point i).re)
        (fun _ => Y.start_before i) (fun _ => ready)
      have h := (Pm₁ PUnit.unit).wide.constant_positive
      rw [(Pm₁ PUnit.unit).wide_constant] at h
      exact cPos h
    refine ⟨Hp, 1, 1, fun e he => commonP e he, one_pos, one_pos, fun κ index ready => ?_,
      fun i readyI => (none i readyI.1).elim⟩
    have none' (a : κ) : False := none (index a) (ready a).1
    exact ⟨Classical.choice (FrameServing.ofMembers Y index (weight := weight₀) (constant := 0) (bound := 1)
      (polylog := 0) (error := error) ((le_max_left _ _).trans wReq) one_pos (fun a => (none' a).elim)
      (fun a => (none' a).elim) 1 one_pos (fun a => (none' a).elim)),
      ⟨fun a => (none' a).elim, fun a => (none' a).elim, fun a => (none' a).elim, fun a => (none' a).elim⟩,
      fun a => (none' a).elim, fun _ _ a => (none' a).elim⟩
  -- the trials with room after their starts get members from the lead before their points, the leading trials from
  -- the lead before their starts
  let κf := {i : ι // Y.start i + (lead + 1 / 2) < (Y.point i).re ∧
    Hp.Ready (A.test i).path ((Y.point i).re - (lead + 1 / 2))}
  let κe := {i : ι // early i ∧ Hp.Ready (A.test i).path (Y.start i - (lead + 1 / 2))}
  let idx : κf ⊕ κe → ι ⊕ ι := Sum.map Subtype.val Subtype.val
  let ix (a : κf ⊕ κe) : ι := e2 (idx a)
  let time : κf ⊕ κe → ℝ :=
    Sum.elim (fun a => (Y.point a.val).re - (lead + 1 / 2)) (fun a => Y.start a.val - (lead + 1 / 2))
  have timeAfter (a : κf ⊕ κe) : Ye.start (idx a) < time a := by
    rcases a with a | a
    · change Y.start a.val < (Y.point a.val).re - (lead + 1 / 2)
      linarith [a.property.1]
    · change Y.start a.val - δ a.val < Y.start a.val - (lead + 1 / 2)
      rw [δe a.val a.property.1]
      linarith
  have timeReady (a : κf ⊕ κe) : Hp.Ready ((A.reindex e2).test (idx a)).path (time a) := by
    rcases a with a | a
    · exact a.property.2
    · exact a.property.2
  obtain ⟨lower, g, smooth, Pm, B, testsB, famB, between, agree, jetsGB⟩ :=
    provisional (κf ⊕ κe) idx time timeAfter timeReady
  have testAt (a : κf ⊕ κe) : B.test a = (Pm a).test := congrFun testsB a
  have fitB : RoomBox σ Rp V := fun x hx => roomInside x hx
  -- the backgrounds of the members and of the provisional tests are bounded after their common starts
  have boundA (a : κf ⊕ κe) (u : ℝ) (j : Fin m) (past : ((A.reindex ix).test a).geometry.commonStart < u) :
      |((A.reindex ix).test a).path.referenceBackground u j| ≤ max A.commonBound M := by
    change (A.test (ix a)).geometry.commonStart < u at past
    rw [(A.test (ix a)).geometry_backstep] at past
    have h := reference_jet_le A (ix a) past j (a := 0) (Nat.zero_le _)
    change ‖((A.test (ix a)).path.referenceBackground u j : ℂ)‖ ≤ A.commonBound at h
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have boundB (a : κf ⊕ κe) (u : ℝ) (j : Fin m) (past : (B.test a).geometry.commonStart < u) :
      |(B.test a).path.referenceBackground u j| ≤ max A.commonBound M := by
    rw [testAt] at past ⊢
    have low : lower a < u := by
      have h₁ := (Pm a).lower_lt
      have h₂ := (Pm a).start_lt
      have h₃ : (Pm a).test.geometry.commonStart = (Pm a).wide.commonStart := (Pm a).cut_start
      linarith
    have h := jetsGB a u low j 0 (Nat.zero_le _)
    rw [iteratedDeriv_zero] at h
    exact h.trans (le_max_right _ _)
  have freeAll (a : κf ⊕ κe) : (B.test a).path.freeLog = ((A.reindex ix).test a).path.freeLog := by
    rw [testAt]
    rfl
  -- the consecutive floor passes from the members to the provisional tests, and a ready ray of its transfer
  obtain ⟨floorH, commonFloorH, floorB⟩ := LeftSlack.far_reads (A := A.reindex ix) (A' := B) shape freeAll boundA
    boundB (LeftSlack.consecutiveFloor m) LeftSlack.consecutiveFloor_rateGap
  obtain ⟨rayF, commonRayF, rayFReady⟩ := CommonFar.exists_readyRay A (far := floorH) commonFloorH
  obtain ⟨rayP, commonRayP, rayPReady⟩ := CommonFar.exists_readyRay A (far := Hp) fun e he => commonP e he
  -- the provisional tests whose floor transfer is ready from their earlier starts
  let κB := {a : κf ⊕ κe // ∀ u, Ye.start (idx a) ≤ u → floorH.Ready (A.test (ix a)).path u}
  let B' := B.reindex (Subtype.val : κB → κf ⊕ κe)
  have testAt' (a : κB) : B'.test a = (Pm a.val).test := testAt a.val
  have cutEq (a : κB) : (B'.test a).workingAnchor - Rp.backstep = (Pm a.val).wide.commonStart := by
    rw [testAt']
    exact add_sub_cancel_right _ _
  have floorB' (a : κB) (u : ℝ) (past : (B'.test a).geometry.commonStart < u) :
      (LeftSlack.consecutiveFloor m).Ready (B'.test a).path u := by
    have startB : Ye.start (idx a.val) < u := by
      have h₁ := (between a.val).1
      have h₂ := (Pm a.val).lower_lt
      have h₃ := (Pm a.val).start_lt
      have h₄ : (B.test a.val).geometry.commonStart = (Pm a.val).wide.commonStart := by
        rw [testAt]
        exact (Pm a.val).cut_start
      change (B.test a.val).geometry.commonStart < u at past
      linarith
    refine floorB a.val u ?_ past (a.property u startB.le)
    change (A.test (ix a.val)).geometry.commonStart < u
    rw [(A.test (ix a.val)).geometry_backstep]
    exact (start2After (idx a.val)).trans_lt startB
  have explicitB' (a : κB) : ExplicitPath (B'.test a).path ((B'.test a).workingAnchor - Rp.backstep) := by
    rw [cutEq, testAt']
    refine ((explicit (ix a.val)).of_same (Q := (Pm a.val).test.path) rfl rfl (explicit (ix a.val)).free_marks
      le_rfl (A.test (ix a.val)).path_backstep).mono ?_
    have h₁ := start2After (idx a.val)
    change (A.test (ix a.val)).workingAnchor - R₁.backstep ≤ Ye.start (idx a.val) at h₁
    have h₂ := (between a.val).1
    have h₃ := (Pm a.val).lower_lt
    have h₄ := (Pm a.val).start_lt
    linarith
  have famB' : G.RoomFamily σ B' :=
    { tuned := fun a => famB.tuned a.val
      references := fun a => famB.references a.val
      free := fun a => famB.free a.val
      angular := famB.angular.elim fun p hp => ⟨p, hp.1, fun a => hp.2 a.val⟩
      taylor := famB.taylor.map fun T => {
        constant := T.constant
        constant_positive := T.constant_positive
        smallJets := T.smallJets
        real_jet_bound := fun a => T.real_jet_bound a.val
        positive_jet_small := fun L a => T.positive_jet_small L a.val
        comparison := fun a => T.comparison a.val }
      powers := fun a => famB.powers a.val }
  -- the provisional family is slow on its whole forward range: its ordinary tests are the trials, slow after the starts
  have slowB : SlowForward B := by
    obtain ⟨μ, hμ⟩ := Ye.slow.upTo Rp.taylorOrder
    refine ⟨μ, fun a j e e0 eT u late => ?_⟩
    have cutEqB : (B.test a).workingAnchor - Rp.backstep = (Pm a).wide.commonStart := by
      rw [testAt]
      exact add_sub_cancel_right _ _
    have startLeU : Ye.start (idx a) ≤ u := by
      have h₁ := (Pm a).lower_lt
      have h₂ := (Pm a).start_lt
      have h₃ := (between a).1
      rw [cutEqB] at late
      linarith
    rw [testAt]
    change ‖realJet e (fun v => (((Ye.tests.reindex idx).test Rp.jetOrder a).real_reference v j : ℂ)) u‖ ≤ _
    rw [(Ye.tests.reindex idx).test_reference]
    exact hμ e e0 eT (idx a) j u startLeU
  -- the vertical jets of the ordinary tests of the provisional family
  obtain ⟨Dv, Dv0, vt⟩ := Ye.tests.vertical_taylor (higherOrder ord Tq)
  have ordJetsB : ∃ D : ℝ, 0 ≤ D ∧ ∀ a sign j z, z ∈ usablePacketBand (B.test a) sign j → ∀ e, 0 < e → e ≤ Tq →
      ∀ l, ‖realJet e (fun w : ℝ => (B.test a).ordinary.value ((z.re : ℂ) + Complex.I * w) l) z.im -
        realJet e (realTaylor (higherOrder ord Tq) (fun t => ((B.test a).ordinary.real_reference t l : ℂ)) z.re)
          z.im‖ ≤ D * |z.im| ^ (higherPower ord Tq + 1) := by
    refine ⟨Dv, Dv0, fun a sign j z usable e _ eK l => ?_⟩
    rw [testAt] at usable ⊢
    have thinZ : |z.im| < thin := (Pm a).thin_rooms sign j z (((Pm a).cut_rooms sign j).2 usable.1)
    have h := vt (idx a) l z.re z.im (thinZ.trans_le thinWidth) e (by unfold higherOrder; omega)
    change ‖realJet e (fun w : ℝ => ((Ye.tests.reindex idx).test Rp.jetOrder a).value
        ((z.re : ℂ) + Complex.I * w) l) z.im - realJet e (realTaylor (higherOrder ord Tq)
          (fun t => (((Ye.tests.reindex idx).test Rp.jetOrder a).real_reference t l : ℂ)) z.re) z.im‖ ≤ _
    rw [(Ye.tests.reindex idx).test_value, (Ye.tests.reindex idx).test_reference]
    refine h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (abs_nonneg _) (thinZ.le.trans thinOne) ?_) Dv0)
    unfold higherOrder
    omega
  -- the solved gaps of the provisional family, from the lead past its cuts
  obtain ⟨farG, Cg, Kgr, commonG, Cg0, Kgr0, solvedAt⟩ := gapsAt B' (le_max_right _ _)
    (fun j => (joinG0 j).2 (Finset.mem_univ j))
    (fun j => by
      change 4 * (4 * Wq.maximumJoinEpsilon j) ≤ 16 * Wq.maximumJoinEpsilon j
      linarith)
    (le_max_right _ _) (le_max_right _ _) le_rfl
    (by change Wq.backstep + lead + 1 < Wq.backstep + lead + 2; linarith) famB'
    (slowB.elim fun μ h => ⟨μ, fun a => h a.val⟩) explicitB' floorB' fitB
    (ordJetsB.elim fun D h => ⟨D, h.1, fun a => h.2 a.val⟩) (N := Np) (M := M)
    (by change Tq ≤ Np; rw [hNp]; omega) (by change 2 ≤ Tq; omega) M0.le
    (fun a => BandDetermination.ofReferenceTaylor (B'.test a).path Np (B'.test a).path.domain_open Subset.rfl)
    (fun _ _ _ => rfl)
  obtain ⟨Hup, commonUp, upAt⟩ := G.roomFarUpward_threshold famB' fitB commonG (distance := lead - Rp.backstep)
    (fun i sign j z usable upward target farther column inside =>
      solvedAt i sign j z usable upward target (by linarith) column inside)
  obtain ⟨Hlog, commonLog, logAt⟩ := controlledFamily_logsReady B' Cg0 (logAccuracy_pos c)
  obtain ⟨Xr, rowsF⟩ := exists_rowFloor F
  obtain ⟨X₀, Yl, X₀1, -, geomAt⟩ := memberGeoms cPos Cg0 (by omega : 24 ≤ Tq)
  -- the constant of the depth of the first rooms
  set Dm : ℝ := memberDepthConstant (c.constant + 4 + 100) thin (ordinaryBound Rp.ordinary) (firstSlackSize Cg Tq)
    with hDm
  have Dm0 : 0 < Dm := memberDepthConstant_pos cPos thin0 (firstSlackSize_pos Cg0 Tq)
  set Dfin : ℝ := max Dm (1 / min 1 (c.constant + 104)) with hDfin
  have Dfin0 : 0 < Dfin := lt_of_lt_of_le Dm0 (le_max_left _ _)
  let Hlvl : RateThreshold m := levelThreshold X₀ (max Yl (max Xr (rowLevel F M))) (rowGap F)
  let HB : RateThreshold m := ⟨Hup.comparisons ++ (Hlog.comparisons ++ Hlvl.comparisons)⟩
  have commonHB : CommonFar B' HB := commonUp.append (commonLog.append (commonFar_levelThreshold B' _ _ _))
  obtain ⟨KB, commonKB, slackKB⟩ := commonHB.ready_with_left_slack
  -- the trial readings of the reference family
  set Lr : ℝ := Cg + ((((Np - 7 : ℕ) : ℝ) + ((R₁.taylorOrder - 7 : ℕ) : ℝ)) * max M A.commonBound +
    A.commonBound) with hLr
  have Lr0 : 0 ≤ Lr := by
    have := A.commonBound_positive
    have : 0 ≤ max M A.commonBound := le_max_of_le_left M0.le
    positivity
  have cJoinPos : ∀ i, 0 < c.join i := fun i => by rw [cJ]; exact Wq.maximumJoinEpsilon_positive i
  obtain ⟨Hread, commonRead, readsA⟩ := controlledFamily_trialReads A (L := Lr) (w := c.weight) (inner := inner)
    (power := c.power) (width := 1) Lr0 (by have := c.weight_large; linarith) (by rw [cP]; exact less)
    c.power_upper c.power_lower one_pos c.join cJoinPos
  -- readiness passes from the members to the provisional tests after both cuts
  obtain ⟨Hls, commonLs, transfer⟩ := LeftSlack.far_reads (A := A.reindex fun a : κB => ix a.val) (A' := B') shape
    (fun a => freeAll a.val) (fun a => boundA a.val) (fun a => boundB a.val) KB (fun e he => commonKB e he)
  -- the common threshold
  let farAll : RateThreshold m :=
    ⟨rayP.comparisons ++ (rayF.comparisons ++ (KB.comparisons ++ (Hread.comparisons ++
      ((rateGapThreshold A).comparisons ++ Hls.comparisons))))⟩
  have commonAll : CommonFar A farAll := commonRayP.append (commonRayF.append (CommonFar.append
    (fun e he => commonKB e he) (commonRead.append (CommonFar.append (fun _ mem => (rateGapThreshold_shape A mem).1)
      (fun e he => commonLs e he)))))
  have parts {P : FreePath F} {t : ℝ} (h : farAll.Ready P t) :
      rayP.Ready P t ∧ rayF.Ready P t ∧ KB.Ready P t ∧ Hread.Ready P t ∧ (rateGapThreshold A).Ready P t ∧
        Hls.Ready P t := by
    obtain ⟨h₁, h⟩ := (RateThreshold.ready_append rayP _).mp h
    obtain ⟨h₂, h⟩ := (RateThreshold.ready_append rayF _).mp h
    obtain ⟨h₃, h⟩ := (RateThreshold.ready_append KB _).mp h
    obtain ⟨h₄, h⟩ := (RateThreshold.ready_append Hread _).mp h
    obtain ⟨h₅, h⟩ := (RateThreshold.ready_append (rateGapThreshold A) _).mp h
    exact ⟨h₁, h₂, h₃, h₄, h₅, h⟩
  -- the member at one provisional test, from a start a lead past its cut where the thresholds of the provisional
  -- family are ready on
  have memberAt (a' : κB) (s η : ℝ) (η0 : 0 < η) (readsFrom : (Pm a'.val).wide.commonStart + lead ≤ s)
      (lowerLt : lower a'.val < s) (lateS : Y.start (ix a'.val) ≤ s + 2 * η)
      (beforePoint : s + 2 * η < (Y.point (ix a'.val)).re)
      (beyond : ∀ u, s ≤ u → HB.Ready (B'.test a').path u)
      (readyRead : Hread.Ready (A.test (ix a'.val)).path (Y.point (ix a'.val)).re) :
      (∃ Mb : FrameMember Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
        c.power Wq Ye (idx a'.val) c.weight (c.constant + 104) (Cg + ((Tq - Wq.taylorOrder : ℕ) : ℝ) * M + M + 1)
        c.polylog error,
        Mb.test.geometry.commonStart = s + 2 * η ∧ Mb.test.path.start ≤ (A.test (ix a'.val)).path.start ∧
        Mb.test.geometry.sideWeight ≤ weight₀ ∧ Mb.test.geometry.bufferPower ≤ 8 ∧
        (∀ u, Mb.test.geometry.commonStart < u →
          0 < (G.firstRayDepth Z).value Mb.test.path.freeLog u (packetRealSourcePath Mb.test u)) ∧
        ∀ sign (j : Fin m), j.val = 0 → ∀ u, Mb.test.geometry.commonStart < u →
          (Mb.test.geometry.room sign j).lower u ≤ -(min (1 / Mb.test.path.rate j u)
            ((G.firstRayDepth Z).value Mb.test.path.freeLog u (packetRealSourcePath Mb.test u)) / Dfin)) ∧
      ∀ r : RepresentativeAt (Z.logarithm (Y.sign (ix a'.val)) (Y.band (ix a'.val)) (Y.band (ix a'.val)))
          (pathMark G.old S.context.firstBand (A.test (ix a'.val)).path.freeLog (Y.sign (ix a'.val))
            (Y.band (ix a'.val))) (Y.input (ix a'.val)),
        GrowthAt F ((Z.logarithm (Y.sign (ix a'.val)) (Y.band (ix a'.val)) (Y.band (ix a'.val))).value
            r.representative) (Y.input (ix a'.val)) (Y.band (ix a'.val)) Kgr
          ((A.test (ix a'.val)).path.referenceLog (Y.band (ix a'.val)) (Y.point (ix a'.val)).re) := by
    have later₂ : (Pm a'.val).wide.commonStart ≤ s := by linarith
    have beforeA : lower a'.val < (Y.point (ix a'.val)).re := by linarith
    have same := Y.curve_values (by norm_num) (ix a'.val) (smooth := smooth a'.val) beforeA (agree a'.val)
    -- the thresholds beyond the start
    have readyAt (v : ℝ) (hv : s ≤ v) := beyond v hv
    have upReady (v : ℝ) (hv : s ≤ v) : Hup.Ready (B'.test a').path v :=
      ((RateThreshold.ready_append Hup _).mp (readyAt v hv)).1
    have logReady (v : ℝ) (hv : s ≤ v) : Hlog.Ready (B'.test a').path v :=
      ((RateThreshold.ready_append Hlog _).mp ((RateThreshold.ready_append Hup _).mp (readyAt v hv)).2).1
    have lvlReady (v : ℝ) (hv : s ≤ v) : Hlvl.Ready (Pm a'.val).test.path v := by
      have h := ((RateThreshold.ready_append Hlog _).mp ((RateThreshold.ready_append Hup _).mp (readyAt v hv)).2).2
      rw [testAt'] at h
      exact h
    have lvl (v : ℝ) (hv : s < v) := levelThreshold_ready (lvlReady v hv.le)
    -- the far upward points
    have upAt' := upAt a'
    rw [testAt' a'] at upAt'
    have upReady' (v : ℝ) (hv : s ≤ v) : Hup.Ready (Pm a'.val).test.path v := by
      have h := upReady v hv
      rw [testAt'] at h
      exact h
    have farther (z : ℂ) (hz : s < z.re) : (Pm a'.val).test.workingAnchor + (lead - Rp.backstep) ≤ z.re := by
      change (Pm a'.val).wide.commonStart + Rp.backstep + (lead - Rp.backstep) ≤ z.re
      linarith
    have refJ (z : ℂ) (hz : s < z.re) : ∀ e, Tq < e → e ≤ Np → ∀ l,
        ‖realJet e (fun t => ((Pm a'.val).test.path.referenceBackground t l : ℂ)) z.re‖ ≤ M := by
      intro e _ he l
      simp only [Hilbert16.ImplicitRoots.realJet_ofReal, Complex.norm_real, Real.norm_eq_abs]
      exact jetsGB a'.val z.re (lowerLt.trans hz) l e (he.trans (Nat.le_succ _))
    have upFull := fun (sign : Bool) (j : Fin m) (z : ℂ) (hz : s < z.re)
        (usable : z ∈ usablePacketBand (Pm a'.val).test sign j) (upward : 0 < signedHeight sign z) =>
      upAt' sign j z (upReady' z.re hz.le) (farther z hz) usable upward (refJ z hz)
    -- the logarithms
    have logAt' := logAt a'
    rw [testAt' a'] at logAt'
    have logReady' (v : ℝ) (hv : s ≤ v) : Hlog.Ready (Pm a'.val).test.path v := by
      have h := logReady v hv
      rw [testAt'] at h
      exact h
    -- the horizontal phase
    have horiz : ∀ sign j, ∃ b' U : ℝ, ∀ z : ℂ, s < z.re → z ∈ usablePacketBand (Pm a'.val).test sign j →
        0 < signedHeight sign z → U < z.re →
        |fderiv ℝ (fun w => ((solvedDetermination G (Pm a'.val).test sign j).logarithm j w).im) z 1| ≤
          Real.exp (b' * (Pm a'.val).test.path.referenceLog j z.re) := by
      intro sign j
      obtain ⟨Dord, ordBound⟩ := RateFamily.exists_derivative_bound B
      have ordinary : ∀ w, w ∈ ((Pm a'.val).test.geometry.room sign j).domain →
          ‖deriv (Pm a'.val).test.ordinary.value w‖ ≤ Dord := by
        intro w hw
        have h := ordBound a'.val sign j w
        rw [testAt a'.val] at h
        exact h hw
      have one : 1 ≤ (Pm a'.val).test.geometry.jetOrder := by
        change 1 ≤ (Pm a'.val).cut.jetOrder
        rw [(Pm a'.val).cut_order]
        omega
      exact G.solvedLog_horizontal_upward (Pm a'.val).test
        (τ := pathMark G.old S.context.firstBand (Pm a'.val).test.path.freeLog sign j) (s := s) Kgr0.le one ordinary
        (fun w hw usable upward => by
          obtain ⟨h1, -, -, -, h5, -, -, -⟩ := upFull sign j w hw usable upward
          exact ⟨h1, (h5 j).1, (h5 j).2⟩)
        (fun w hw usable upward => by
          obtain ⟨-, -, -, -, -, -, -, h8⟩ := upFull sign j w hw usable upward
          exact h8)
    -- the geometry of the member
    obtain ⟨σ, G', commonStart, bgEq, logEq, weightEq, powerEq, joinEq, constantEq, bufferEq, errorEq, jetEq,
      polylogEq, firstLow, depthPos, rooms, classify, gaps, posUsable, negFlip, readsG⟩ := geomAt (Pm a'.val) le_rfl
      (fun r j pos _ => by rw [cW]; exact wDom r j pos) (by rw [cP]; exact baseLt) later₂ η0
      (fun v hv i => (lvl v hv).1 i)
      (fun v hv i => (le_max_left _ _).trans ((lvl v hv).2.1 i))
      (fun v hv => rowsF (Pm a'.val).test.path v M (lt_of_le_of_lt ((Pm a'.val).path_start.trans later₂) hv)
        (fun i => by
          have h := jetsGB a'.val v (lowerLt.trans hv) i 0 (by omega)
          rw [iteratedDeriv_zero] at h
          exact h)
        (lvl v hv).2.2 (fun i => (le_max_right _ _).trans ((lvl v hv).2.1 i)))
      (fun sign j z hz usable upward => by
        obtain ⟨h1, h2, h3, h4, -, -, -, -⟩ := upFull sign j z hz usable upward
        exact ⟨h1, h2, h3, h4⟩)
      (fun sign j z hz room D hD bg l jl => logAt' sign j z (logReady' z.re hz.le) room D hD bg l jl)
      horiz
    -- the member
    have cutPm (t : ℝ) (ht : s < t) : (Pm a'.val).test.workingAnchor - Rp.backstep < t := by
      change (Pm a'.val).wide.commonStart + Rp.backstep - Rp.backstep < t
      rw [add_sub_cancel_right]
      linarith
    have tagOld : ∀ s₁ : Bool, G.old (A.test (ix a'.val)).path.freeLog s₁ S.context.firstBand = G.tag := by
      obtain ⟨z, zre, usable, upward⟩ := exists_usable_above (Pm a'.val).test true fb0
        (cutPm ((Y.point (ix a'.val)).re) (by linarith))
      obtain ⟨-, -, -, -, -, -, h7, -⟩ := upFull true S.context.firstBand z (by rw [zre]; linarith) usable upward
      exact h7 fb0
    have firstMark (sign : Bool) (x : Space (n + k)) (hx : x ∈ Z.realDomain) :
        pathMark G.old S.context.firstBand (A.test (ix a'.val)).path.freeLog sign Z.firstBand = Z.realLift x := by
      rw [realTag x hx, fb]
      simp [pathMark, tagOld sign]
    have rootMark : G.old (A.test (ix a'.val)).path.freeLog true S.context.firstBand =
        G.old (A.test (ix a'.val)).path.freeLog false S.context.firstBand := (tagOld true).trans (tagOld false).symm
    have memberAll : (∃ Mb : FrameMember Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
        c.power Wq Ye (idx a'.val) c.weight (c.constant + 104) (Cg + ((Tq - Wq.taylorOrder : ℕ) : ℝ) * M + M + 1)
        c.polylog error, _) ∧
        Ye.point (idx a'.val) ∈ (G'.room (Ye.sign (idx a'.val)) (Ye.band (idx a'.val))).domain :=
      solvedMember G bgCover logCover Ye le_rfl (idx a'.val) (tuned (ix a'.val)) Wq fit (Pm a'.val) (agree a'.val)
      (between a'.val).1 (jetsGB a'.val) thinOne thinWidth η0 later₂ beforePoint commonStart bgEq logEq weightEq
      powerEq joinEq constantEq bufferEq errorEq jetEq polylogEq rooms classify Cg0 (by omega) gaps posUsable negFlip
      readsG cJ (by rw [cW]; exact (le_max_left _ _).trans wReq) (by linarith [c.power_upper])
      (by change Wq.jetOrder + Wq.taylorOrder ≤ Np; simp only [hNp]; change Wq.jetOrder + Wq.taylorOrder ≤
        max Wq.jetOrder jetsG + max Wq.taylorOrder jetsG + Tq + 7; omega)
      (by
        change (A.test (ix a'.val)).path.anchor ≤ s + 2 * η + Wq.backstep
        have := starts (ix a'.val)
        linarith)
      (by omega) (by omega) M0.le (Lr := Lr) le_rfl
      (readsA (ix a'.val) (Y.sign (ix a'.val)) (Y.band (ix a'.val)) (Y.point (ix a'.val)) (Y.usable (ix a'.val))
        readyRead (by rw [cW]; exact sides.trans (A.test (ix a'.val)).side_weight_guard) (powers (ix a'.val))
        (fun p => by
          rw [cJ]
          have h1 := (A.test (ix a'.val)).join_epsilon_guard p
          have h2 := joins p
          linarith))
      (by omega) (le_max_right _ _) Cg0
      (fun sign j z hz usable upward => by
        obtain ⟨h1, -, -, -, -, h6, -, -⟩ := upFull sign j z hz usable upward
        exact ⟨h1, fun l p hp => h6 l p (le_min (hp.trans (le_max_right _ _)) (hp.trans (le_max_right _ _)))⟩)
      (fun sign j z hz usable upward l => by
        obtain ⟨-, -, -, -, h5, -, -, -⟩ := upFull sign j z hz usable upward
        exact h5 l)
      (fun sign t ht l => by
        obtain ⟨z, zre, usable, upward⟩ := exists_usable_above (Pm a'.val).test sign fb0 (cutPm t ht)
        obtain ⟨-, h2, -, -, -, -, -, -⟩ := upFull sign S.context.firstBand z (by rw [zre]; exact ht) usable upward
        have h := ((h2 fb0).2.2 l).2
        rw [zre] at h
        exact h)
      rootMark
      (fun sign t ht => firstMark sign _ (Ye.real_room (idx a'.val) t ((between a'.val).1.trans ht)))
    obtain ⟨⟨memberI, pathEq, srcEq, startEq', weightEq', lowerEq'⟩, inG'⟩ := memberAll
    refine ⟨⟨memberI, startEq', by rw [pathEq]; exact le_rfl, (weightEq'.trans cW).le, memberI.buffer_le,
      fun u hu => ?_, fun sign j hj u hu => ?_⟩, ?_⟩
    · rw [startEq'] at hu
      show 0 < G.firstBandDepth memberI.test.path.freeLog u (packetRealSourcePath memberI.test u)
      rw [pathEq, srcEq]
      exact depthPos u (by linarith)
    · rw [startEq'] at hu
      show (memberI.test.geometry.room sign j).lower u ≤ -(min (1 / memberI.test.path.rate j u)
        (G.firstBandDepth memberI.test.path.freeLog u (packetRealSourcePath memberI.test u)) / Dfin)
      rw [lowerEq' sign j hj u, pathEq, srcEq]
      exact cutFirst_le (lt_of_lt_of_le one_pos (X₀1.trans ((lvl u (by linarith)).1 j)))
        (G.firstBandDepth_nonneg _ _ _) (G.firstBandDepth_le_one _ _ _) (by linarith) Dm0 hDfin
        (firstLow sign j hj u hu)
    -- the growth of the solved logarithm at the input of the trial
    have thinPoint (zero : signedHeight (Y.sign (ix a'.val)) (Y.point (ix a'.val)) = 0) :
        |(Y.point (ix a'.val)).im| < thin := by
      have im0 : (Y.point (ix a'.val)).im = 0 := by
        cases hs : Y.sign (ix a'.val) <;> simp [signedHeight, lateralSign, hs] at zero ⊢ <;> linarith
      rw [im0, abs_zero]
      exact thin0
    have growPm := growth_of_upward (Pm a'.val).test
      (H := solvedLogarithms G (Y.sign (ix a'.val)) (Y.band (ix a'.val)) (Y.band (ix a'.val)))
      (τ := pathMark G.old S.context.firstBand (Pm a'.val).test.path.freeLog (Y.sign (ix a'.val))
        (Y.band (ix a'.val))) (s := s)
      (K := Kgr) (region := (G'.room (Y.sign (ix a'.val)) (Y.band (ix a'.val))).domain)
      (G'.room (Y.sign (ix a'.val)) (Y.band (ix a'.val))).isOpen_domain
      (fun w hw => by have := ((rooms _ _ hw).2).1; linarith)
      (fun w hw up => posUsable _ _ w (rooms _ _ hw).2 up)
      (fun w hw usable upward => by
        obtain ⟨-, -, -, -, -, -, -, h8⟩ := upFull (Y.sign (ix a'.val)) (Y.band (ix a'.val)) w hw usable upward
        exact h8)
      inG' (Y.upward (ix a'.val))
      (fun zero => PacketTest.input_continuousAt (Pm a'.val).test ((Pm a'.val).ordinary_range _ (thinPoint zero)).1
        (by rw [(Pm a'.val).test_path, curvePath_domain]; exact mem_univ _))
    have inputEq : (Pm a'.val).test.input (Y.point (ix a'.val)) = Y.input (ix a'.val) := by
      change Fin.append (((Ye.tests.reindex idx).test Rp.jetOrder a'.val).value (Y.point (ix a'.val)))
          (fun l => Complex.exp ((Pm a'.val).test.path.freeLog (Y.point (ix a'.val)) l)) = _
      rw [(Ye.tests.reindex idx).test_value]
      rfl
    have refEq : (Pm a'.val).test.path.referenceLog (Y.band (ix a'.val)) (Y.point (ix a'.val)).re =
        (A.test (ix a'.val)).path.referenceLog (Y.band (ix a'.val)) (Y.point (ix a'.val)).re :=
      (same (Y.band (ix a'.val))).1
    have logIn : LocalLiftedInclusion (Z.logarithm (Y.sign (ix a'.val)) (Y.band (ix a'.val)) (Y.band (ix a'.val)))
        (solvedLogarithms G (Y.sign (ix a'.val)) (Y.band (ix a'.val)) (Y.band (ix a'.val))) := by
      unfold solvedLogarithms
      rw [W.logarithm]
      exact slot.logarithm _ _ _
    rw [← inputEq, ← refEq]
    exact fun r => growthAt_of_inclusion logIn growPm r
  -- the member of a served trial: from the lead before its start when it leads its start, else at its point
  have choice (i : ι) (served : Y.ServedWith farAll (lead + 1) i) :
      (∃ Mb : FrameMember Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j)
        c.power Wq Y i c.weight (c.constant + 104) (Cg + ((Tq - Wq.taylorOrder : ℕ) : ℝ) * M + M + 1)
        c.polylog error,
        Mb.test.geometry.sideWeight ≤ weight₀ ∧ Mb.test.geometry.bufferPower ≤ 8 ∧
        (∀ u, Mb.test.geometry.commonStart < u →
          0 < (G.firstRayDepth Z).value Mb.test.path.freeLog u (packetRealSourcePath Mb.test u)) ∧
        (∀ sign (j : Fin m), j.val = 0 → ∀ u, Mb.test.geometry.commonStart < u →
          (Mb.test.geometry.room sign j).lower u ≤ -(min (1 / Mb.test.path.rate j u)
            ((G.firstRayDepth Z).value Mb.test.path.freeLog u (packetRealSourcePath Mb.test u)) / Dfin)) ∧
        (∀ step : ℝ, lead + 1 ≤ step → Y.LeadsBy farAll step i → Mb.test.geometry.commonStart = Y.start i) ∧
        Mb.test.path.start ≤ (A.test i).path.start) ∧
      ∀ r : RepresentativeAt (Z.logarithm (Y.sign i) (Y.band i) (Y.band i))
          (pathMark G.old S.context.firstBand (A.test i).path.freeLog (Y.sign i) (Y.band i)) (Y.input i),
        GrowthAt F ((Z.logarithm (Y.sign i) (Y.band i) (Y.band i)).value r.representative) (Y.input i)
          (Y.band i) Kgr ((A.test i).path.referenceLog (Y.band i) (Y.point i).re) := by
    obtain ⟨readyPoint, cases⟩ := served
    obtain ⟨-, -, readyKB, readyRead, -, -⟩ := parts readyPoint
    by_cases hL : ∃ step : ℝ, lead + 1 ≤ step ∧ Y.LeadsBy farAll step i
    · -- the leading trial: its member from the lead before its start, started at its start
      obtain ⟨step, stepLe, leads⟩ := hL
      obtain ⟨cutStep, readyStep, readyStart, slowStep, realStep⟩ := leads
      obtain ⟨rayPStep, rayFStep, -, -, -, -⟩ := parts readyStep
      obtain ⟨-, -, -, -, -, lsStart⟩ := parts readyStart
      have earlyI : early i := ⟨StripTests.SlowAfter.later slowStep fun i' => by linarith,
        by linarith, fun t ht => realStep t (by linarith)⟩
      have hpE : Hp.Ready (A.test i).path (Y.start i - (lead + 1 / 2)) :=
        rayPReady i _ cutStep rayPStep _ (by linarith)
      let e : κe := ⟨i, earlyI, hpE⟩
      have floorE : ∀ u, Ye.start (idx (Sum.inr e)) ≤ u → floorH.Ready (A.test (ix (Sum.inr e))).path u := by
        intro u hu
        change Y.start i - δ i ≤ u at hu
        rw [δe i earlyI] at hu
        exact rayFReady i _ cutStep rayFStep u (by linarith)
      let a' : κB := ⟨Sum.inr e, floorE⟩
      have hBefore : (Pm a'.val).wide.commonStart < Y.start i - (lead + 1 / 2) := (Pm a'.val).before
      have hLower : lower a'.val < Y.start i - (lead + 1 / 2) := (between a'.val).2
      have cutA : ((A.reindex fun a : κB => ix a.val).test a').geometry.commonStart < Y.start i := by
        change (A.test i).geometry.commonStart < Y.start i
        rw [(A.test i).geometry_backstep]
        linarith
      have startB : (B'.test a').geometry.commonStart < Y.start i := by
        rw [testAt']
        change (Pm a'.val).cut.commonStart < Y.start i
        rw [(Pm a'.val).cut_start]
        linarith
      have readyKBstart : KB.Ready (B'.test a').path (Y.start i) := transfer a' (Y.start i) cutA startB lsStart
      obtain ⟨s₀, -, lowerS, sLt, beyond⟩ := slackKB a' (max (lower a'.val) ((Pm a'.val).wide.commonStart + lead))
        (Y.start i) (by rw [cutEq a']; linarith) (max_lt (by linarith) (by linarith)) readyKBstart
      have lowerS₁ : lower a'.val < s₀ := (le_max_left _ _).trans_lt lowerS
      have readsS₀ : (Pm a'.val).wide.commonStart + lead < s₀ := (le_max_right _ _).trans_lt lowerS
      set η : ℝ := (Y.start i - s₀) / 4 with hη
      have η0 : 0 < η := by rw [hη]; linarith
      have sLe : s₀ ≤ Y.start i - 2 * η := by rw [hη]; linarith
      have pointAfter := Y.start_before i
      obtain ⟨⟨Mb, startEq, pathMb, rooms⟩, grows⟩ := memberAt a' (Y.start i - 2 * η) η η0 (by linarith)
        (by linarith) (by change Y.start i ≤ Y.start i - 2 * η + 2 * η; linarith)
        (by change Y.start i - 2 * η + 2 * η < (Y.point i).re; linarith)
        (fun u hu => beyond u (by linarith)) readyRead
      have late : Y.start i ≤ Mb.test.geometry.commonStart := by rw [startEq]; linarith
      refine ⟨⟨(Mb.ofEarlier late).ofReindex, rooms.1, rooms.2.1, rooms.2.2.1, rooms.2.2.2, fun _ _ _ => ?_, pathMb⟩,
        grows⟩
      change Mb.test.geometry.commonStart = Y.start i
      rw [startEq]
      ring
    · -- the trial with room after its start: its member at its point
      obtain ⟨cutI, readyStart, roomI⟩ := cases.resolve_right hL
      obtain ⟨rayPStart, rayFStart, -, -, -, -⟩ := parts readyStart
      have hpF : Hp.Ready (A.test i).path ((Y.point i).re - (lead + 1 / 2)) :=
        rayPReady i _ cutI rayPStart _ (by linarith)
      let f : κf := ⟨i, by linarith, hpF⟩
      have floorF : ∀ u, Ye.start (idx (Sum.inl f)) ≤ u → floorH.Ready (A.test (ix (Sum.inl f))).path u :=
        fun u hu => rayFReady i _ cutI rayFStart u hu
      let a' : κB := ⟨Sum.inl f, floorF⟩
      have hBefore : (Pm a'.val).wide.commonStart < (Y.point i).re - (lead + 1 / 2) := (Pm a'.val).before
      have hLower : lower a'.val < (Y.point i).re - (lead + 1 / 2) := (between a'.val).2
      have hStart : Y.start i < lower a'.val := (between a'.val).1
      have beforeA : lower a'.val < (Y.point i).re := by linarith
      have same := Y.curve_values (by norm_num) i (smooth := smooth a'.val) beforeA (agree a'.val)
      have readyKBcurve : KB.Ready (B'.test a').path (Y.point i).re := by
        rw [testAt']
        exact commonKB.ready_of_same same readyKB
      obtain ⟨s, -, lowerS, sLt, beyond⟩ := slackKB a'
        (max (lower a'.val) ((Pm a'.val).wide.commonStart + lead)) (Y.point i).re
        (by rw [cutEq a']; linarith) (max_lt (by linarith) (by linarith)) readyKBcurve
      have lowerLt : lower a'.val < s := (le_max_left _ _).trans_lt lowerS
      have readsS : (Pm a'.val).wide.commonStart + lead < s := (le_max_right _ _).trans_lt lowerS
      set η : ℝ := ((Y.point i).re - s) / 3 with hη
      have η0 : 0 < η := by rw [hη]; linarith
      have beforePoint : s + 2 * η < (Y.point i).re := by rw [hη]; linarith
      obtain ⟨⟨Mb, startEq, pathMb, rooms⟩, grows⟩ := memberAt a' s η η0 readsS.le lowerLt
        (by change Y.start i ≤ s + 2 * η; linarith) beforePoint beyond readyRead
      have late : Y.start i ≤ Mb.test.geometry.commonStart := by rw [startEq]; linarith
      exact ⟨⟨(Mb.ofEarlier late).ofReindex, rooms.1, rooms.2.1, rooms.2.2.1, rooms.2.2.2,
        fun step le leads => absurd ⟨step, le, leads⟩ hL, pathMb⟩, grows⟩
  refine ⟨farAll, Kgr, Dfin, commonAll, Kgr0, Dfin0, fun κ index ready => ?_, fun i served => (choice i served).2⟩
  have bound0 : 0 < Cg + ((Tq - Wq.taylorOrder : ℕ) : ℝ) * M + M + 1 := by positivity
  rw [← cP]
  obtain ⟨serving, testEq⟩ := FrameServing.exists_ofMembers Y index
    (by rw [cW]; exact (le_max_left _ _).trans wReq) bound0
    (fun a => (choice (index a) (ready a)).1.choose)
    (fun a => (parts (ready a).1).2.2.2.2.1)
    Kgr Kgr0 (fun a => (choice (index a) (ready a)).2)
  refine ⟨serving, ⟨fun a => ?_, fun a => ?_, fun a u hu => ?_, fun a sign j hj u hu => ?_⟩, fun a => ?_, ?_⟩
  · rw [testEq a]
    exact (choice (index a) (ready a)).1.choose_spec.1
  · rw [testEq a]
    exact (choice (index a) (ready a)).1.choose_spec.2.1
  · rw [testEq a] at hu ⊢
    exact (choice (index a) (ready a)).1.choose_spec.2.2.1 u hu
  · rw [testEq a] at hu ⊢
    exact (choice (index a) (ready a)).1.choose_spec.2.2.2.1 sign j hj u hu
  · rw [testEq a]
    exact (choice (index a) (ready a)).1.choose_spec.2.2.2.2.2
  · intro step leadLe a leads
    rw [testEq a]
    exact (choice (index a) (ready a)).1.choose_spec.2.2.2.2.1 step leadLe leads

/-- The path marks of the first band are the real determination of a core of the graph over a sheet room.
Source: `04-calculus.tex:95–109,675–687`. -/
theorem roomSlot_firstMarks (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z) :
    FirstMarks Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) := by
  intro φ sign x hx
  have fb : Z.firstBand = S.context.firstBand := Fin.ext (Z.firstBand_zero.trans S.context.firstBand_zero.symm)
  rw [slot.lift x hx, fb]
  simp [pathMark, G.first_tag (σ.wide (slot.room hx)) φ sign] <;> rfl

/-- A core of the graph over a sheet room serves its frame and grows on it, when the old chart grows on its frame.
Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:91–147`;
`04-calculus.tex:36–127,223–241,663–694,795–855,905–1004`. -/
theorem roomChart_servesFrame_at (anchors : PacketRegimeWitness C₀) (weight0 : 0 ≤ weight)
    (laws : ∀ c, AngularChartLaw (S.tuple.core c) W.chart G.power G.old) (σ : G.SheetRoom)
    {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z) (slowZ : SlowBackgrounds Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    (grow : FrameGrowth W.chart G.old G.order G.power)
    (leads : ∀ t : ℕ, G.RoomSolvedGapsLeads σ (max G.order (max 24 t)) (max 24 t) Finset.univ)
    {power : ℝ} (power2 : 2 < power) (powerLe : power ≤ 2 + (min 4 G.outer - 2) / 3) :
    ServesGrowing Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7 power := by
  classical
  -- for each Taylor order of the served request, the ceiling of the solved gaps and of the old service
  unfold RoomSolvedGapsLeads at leads
  have capsAt (t : ℕ) := leads t
  choose cap cap0 gapsAll using capsAt
  let c (t : ℕ) (j : Fin m) : ℝ := min (cap t j) (G.serve.ceiling (max G.order (max 24 t)) j)
  have c0 (t : ℕ) (j : Fin m) : 0 < c t j := lt_min (cap0 t j) (G.serve.ceiling_positive _ j)
  refine fun T => ⟨fun j => (Finset.range (T + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos T)⟩ (fun t => c t j) / 16,
    fun j => div_pos ((Finset.lt_inf'_iff _).mpr fun t _ => c0 t j) (by norm_num), fun Wq _ taylorW below => ?_⟩
  have small (j : Fin m) : 16 * Wq.maximumJoinEpsilon j ≤ c Wq.taylorOrder j := by
    have h := below j
    have h' := Finset.inf'_le (fun t => c t j) (Finset.mem_range.mpr (Nat.lt_succ_of_le taylorW))
    linarith
  have ceiling0 : ∀ j, 0 < 4 * Wq.maximumJoinEpsilon j := fun j => by
    have := Wq.maximumJoinEpsilon_positive j
    positivity
  obtain ⟨lead, lead0, gapsLed⟩ := gapsAll Wq.taylorOrder (roomOldRequest Wq)
    (ord := max G.order (max 24 Wq.taylorOrder)) (le_max_left _ _) (Nat.zero_le _) (le_max_right _ _) (Nat.le_succ _)
    (fun j => (small j).trans (min_le_right _ _))
  -- the lead of the gaps is fixed with the class of the old request, so the lead of the service is fixed with the class
  -- of the request: each request of the class is read at its old request, at a backstep beyond its own by the lead
  refine ⟨lead + 1, by linarith, fun W' same below' => ?_⟩
  let W'' : PacketRequest m n k b := { W' with jetOrder := Wq.jetOrder, taylorOrder := Wq.taylorOrder }
  rw [← withOrders_eq W' same.jetOrder same.taylorOrder]
  have small' (j : Fin m) : 16 * W'.maximumJoinEpsilon j ≤ c Wq.taylorOrder j := by
    have := below' j
    have := small j
    linarith
  have ceiling0' : ∀ j, 0 < 4 * W'.maximumJoinEpsilon j := fun j => by
    have := W'.maximumJoinEpsilon_positive j
    positivity
  have sameOld : (roomOldRequest (q := q) (u := u) Wq).SameBeforeCeiling
      ((roomOldRequest W'').withBackstep (W''.backstep + lead + 2) (roomOldRequest_backstep_le W'' lead0)) :=
    (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
      (roomOldRequest (q := q) (u := u) Wq).SameBeforeCeiling (roomOldRequest W'')).trans
      (sameBeforeCeiling_withBackstep _ _ _)
  obtain ⟨V, sideG, joinG, jetsG, openV, inV, joinG0, gapsAt⟩ := gapsLed _ sameOld
    (fun j => by
      change 16 * W'.maximumJoinEpsilon j ≤ 16 * Wq.maximumJoinEpsilon j
      linarith [below' j])
    (W'.backstep + lead + 1) ceiling0'
    (fun j => by have := small' j; have := min_le_left (cap Wq.taylorOrder j) (G.serve.ceiling (max G.order (max 24 Wq.taylorOrder)) j); change 4 * (4 * _) ≤ _; linarith)
  obtain ⟨ρ, ρ0, roomInside⟩ := exists_room_inside (b := b) (openV.inter σ.ordinary_open)
    ⟨inV, σ.ordinary_contains⟩
  obtain ⟨nearP, jets₀, realN, bound⟩ := slowZ (max Wq.jetOrder jetsG + max Wq.taylorOrder jetsG + max 24 Wq.taylorOrder + 7 + 1)
  obtain ⟨side, serving⟩ := G.roomChart_servesAt anchors weight0 σ slot bgCover logCover power2 powerLe W''
    lead0 joinG0 gapsAt ρ0 roomInside ⟨jets₀, bound⟩
  refine ⟨nearP ∩ (concentricRoom b ρ0).larger, side, _, realN.opened.inter (concentricRoom b ρ0).larger_open,
    ⟨realN.contains, by
      change complexify b ∈ Metric.ball (complexify b) (2 * ρ)
      exact Metric.mem_ball_self (by linarith)⟩, serving.growingAt⟩

/-- A core of the graph over a sheet room serves its frame and grows on it, when the old chart grows on its frame.
Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:91–147`;
`04-calculus.tex:36–127,223–241,663–694,795–855,905–1004`. -/
theorem roomChart_servesFrame (anchors : PacketRegimeWitness C₀) (weight0 : 0 ≤ weight)
    (laws : ∀ c, AngularChartLaw (S.tuple.core c) W.chart G.power G.old) (σ : G.SheetRoom)
    {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z) (slowZ : SlowBackgrounds Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    (grow : FrameGrowth W.chart G.old G.order G.power)
    (leads : ∀ t : ℕ, G.RoomSolvedGapsLeads σ (max G.order (max 24 t)) (max 24 t) Finset.univ) :
    ∃ upper : ℝ, 2 < upper ∧ ∀ power : ℝ, 2 < power → power ≤ upper →
      ServesGrowing Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7 power := by
  have p₁gt : 2 < min 4 G.outer := lt_min (by norm_num) G.outer_large
  have sidePower : 2 < 2 + (min 4 G.outer - 2) / 3 := by linarith
  exact ⟨_, sidePower, fun _ low high =>
    G.roomChart_servesFrame_at anchors weight0 laws σ slot slowZ bgCover logCover grow leads low high⟩

/-- A core of the graph over a sheet room serves, below one ceiling of the angles fixed before the orders and for each
bound of the orders, every request with orders at most the bound in one neighbourhood and grows on its frame, when the
square is read in one room up to each order, the old service has one ceiling, the solved gaps have their leads below
one ceiling of the joins fixed before the orders, and the core has slow backgrounds up to every bound of the orders in
one neighbourhood for each bound.
Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:91–147,200–202`;
`04-calculus.tex:36–127,223–241,423–427,663–694,795–855,905–1004`. -/
theorem roomChart_servesIn (anchors : PacketRegimeWitness C₀) (weight0 : 0 ≤ weight) (oneRoom : X.square.OneRoomReads)
    {near₀ : Set (ComplexSpace (n + q))} (ceilingOld : Fin m → ℝ) (ceilingOld0 : ∀ j, 0 < ceilingOld j)
    (opened₀ : IsOpen near₀) (inside₀ : complexify (Fin.append b u) ∈ near₀)
    (laws : ∀ c, AngularRoomChartLaw (S.tuple.core c) W.chart G.power G.old)
    (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z) {nearZ : ℕ → Set (ComplexSpace n)}
    (realZ : ∀ top, RealNeighbourhood Z (nearZ top))
    (slowZ : ∀ top, ∀ J ≤ top, JointGrowth.SlowBackgroundsIn Z (nearZ top) J)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    (leads : G.OneRoomGapsLeads σ ceilingOld (concentricRoom (Fin.append b u) one_pos).larger Finset.univ) :
    ∃ near : ℕ → Set (ComplexSpace n), (∀ T, RealNeighbourhood Z (near T)) ∧
      (∀ T, ∀ J ≤ T, JointGrowth.SlowBackgroundsIn Z (near T) J) ∧
      ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∀ T : ℕ, ∃ jets : ℕ,
        ∀ power : ℝ, 2 < power → power ≤ 2 + (min 4 G.outer - 2) / 3 → ∀ Wq : PacketRequest m n k b,
        Wq.jetOrder ≤ T → Wq.taylorOrder ≤ T → (∀ j, Wq.maximumJoinEpsilon j ≤ ceiling j) →
        ServesGrowingRoomsWith Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
          power (near T) (G.firstRayDepth Z) jets Wq := by
  classical
  obtain ⟨cap, cap0, gapsAll⟩ := leads
  choose V openV inV gapsT using fun T : ℕ => gapsAll (max G.order (max 24 T))
  choose ρ ρ0 roomInside using fun T : ℕ =>
    exists_room_inside (b := b) ((openV T).inter σ.ordinary_open) ⟨inV T, σ.ordinary_contains⟩
  -- for each bound and each Taylor order up to it, the jets of the solved gaps
  have jetsAt (T : ℕ) (t : Fin (T + 1)) := gapsT T (max G.order (max 24 (t : ℕ))) (max 24 (t : ℕ)) (by omega)
    (by have := t.isLt; omega) (by have := t.isLt; omega) (ord := max G.order (max 24 (t : ℕ))) (le_max_left _ _)
    (Nat.le_succ _)
  choose jetsG gapsJ using jetsAt
  -- the order of the slow backgrounds read at each bound
  let top (T : ℕ) : ℕ := (Finset.univ : Finset (Fin (T + 1))).sup fun t => 3 * T + 2 * jetsG T t + 32
  have topAt (T : ℕ) (t : Fin (T + 1)) : 3 * T + 2 * jetsG T t + 32 ≤ top T :=
    Finset.le_sup (f := fun t : Fin (T + 1) => 3 * T + 2 * jetsG T t + 32) (Finset.mem_univ t)
  have topT (T : ℕ) : T ≤ top T := le_trans (by omega) (topAt T 0)
  have need (T : ℕ) (a t : Fin (T + 1)) :
      max (a : ℕ) (jetsG T t) + max (t : ℕ) (jetsG T t) + max 24 (t : ℕ) + 7 + 1 ≤ top T := by
    have := topAt T t
    have := a.isLt
    have := t.isLt
    omega
  refine ⟨fun T => nearZ (top T) ∩ (concentricRoom b (ρ0 T)).larger,
    fun T => ⟨(realZ (top T)).opened.inter (concentricRoom b (ρ0 T)).larger_open, ⟨(realZ (top T)).contains, by
      change complexify b ∈ Metric.ball (complexify b) (2 * ρ T)
      exact Metric.mem_ball_self (by linarith [ρ0 T])⟩, fun x hx => (realZ (top T)).real x hx.1⟩,
    fun T J le => (slowZ (top T) J (le.trans (topT T))).mono inter_subset_left,
    fun j => min (cap j) (ceilingOld j) / 16,
    fun j => div_pos (lt_min (cap0 j) (ceilingOld0 j)) (by norm_num), fun T => ?_⟩
  -- the number of jets of the served requests with given orders
  obtain ⟨jetsOf, hjetsOf⟩ : ∃ f : Fin (T + 1) → Fin (T + 1) → ℕ, ∀ a t, f a t =
      max (max (slowZ (top T) _ (need T a t)).jets 2)
        (max 2 (max (a : ℕ) (jetsG T t) + max (t : ℕ) (jetsG T t) + max 24 (t : ℕ) + 7)) := ⟨_, fun _ _ => rfl⟩
  refine ⟨(Finset.univ : Finset (Fin (T + 1) × Fin (T + 1))).sup fun p => jetsOf p.1 p.2,
    fun power power2 powerLe Wq jetW taylorW below => ?_⟩
  let a₀ : Fin (T + 1) := ⟨Wq.jetOrder, Nat.lt_succ_of_le jetW⟩
  let t₀ : Fin (T + 1) := ⟨Wq.taylorOrder, Nat.lt_succ_of_le taylorW⟩
  have small (j : Fin m) : 16 * Wq.maximumJoinEpsilon j ≤ min (cap j) (ceilingOld j) := by
    have h := below j
    linarith
  have ceiling0 : ∀ j, 0 < 4 * Wq.maximumJoinEpsilon j := fun j => by
    have := Wq.maximumJoinEpsilon_positive j
    positivity
  obtain ⟨lead, lead0, gapsLed⟩ := gapsJ T t₀ (roomOldRequest Wq)
    (fun x hx => hx) (Nat.zero_le _)
    (fun j => (small j).trans (min_le_right _ _)) (le_max_right _ _)
  -- the lead of the gaps is fixed with the class of the old request, so the lead of the service is fixed with the class
  -- of the request
  refine ⟨lead + 1, by linarith, fun W' same below' => ?_⟩
  let W'' : PacketRequest m n k b := { W' with jetOrder := Wq.jetOrder, taylorOrder := Wq.taylorOrder }
  rw [← withOrders_eq W' same.jetOrder same.taylorOrder]
  have small' (j : Fin m) : 16 * W'.maximumJoinEpsilon j ≤ min (cap j) (ceilingOld j) := by
    have := below' j
    have := small j
    linarith
  have ceiling0' : ∀ j, 0 < 4 * W'.maximumJoinEpsilon j := fun j => by
    have := W'.maximumJoinEpsilon_positive j
    positivity
  have sameOld : (roomOldRequest (q := q) (u := u) Wq).SameBeforeCeiling
      ((roomOldRequest W'').withBackstep (W''.backstep + lead + 2) (roomOldRequest_backstep_le W'' lead0)) :=
    (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
      (roomOldRequest (q := q) (u := u) Wq).SameBeforeCeiling (roomOldRequest W'')).trans
      (sameBeforeCeiling_withBackstep _ _ _)
  obtain ⟨sideG, joinG, joinG0, gapsAt⟩ := gapsLed _ sameOld
    (fun j => by
      change 16 * W'.maximumJoinEpsilon j ≤ 16 * Wq.maximumJoinEpsilon j
      linarith [below' j])
    (W'.backstep + lead + 1) ceiling0'
    (fun j => by
      have := small' j
      have := min_le_left (cap j) (ceilingOld j)
      change 4 * (4 * _) ≤ _
      linarith)
  have within : jetsOf a₀ t₀ ≤ (Finset.univ : Finset (Fin (T + 1) × Fin (T + 1))).sup fun p => jetsOf p.1 p.2 :=
    Finset.le_sup (f := fun p : Fin (T + 1) × Fin (T + 1) => jetsOf p.1 p.2) (Finset.mem_univ (a₀, t₀))
  rw [hjetsOf] at within
  obtain ⟨side, serving⟩ := G.roomChart_servesAt anchors weight0 σ slot bgCover logCover power2 powerLe W''
    lead0 joinG0 gapsAt (ρ0 T) (roomInside T) (slowZ (top T) _ (need T a₀ t₀))
  exact ⟨side, serving.moreJets within⟩

/-- A core of the graph over a sheet room is a served chart, when the old chart grows on its frame and its free room
contains a far region.
Source: `04-calculus.tex:46–77,95–127,223–241,663–694,905–1004`. -/
theorem roomServedChart (anchors : PacketRegimeWitness C₀) (weight0 : 0 ≤ weight)
    (laws : ∀ c, AngularChartLaw (S.tuple.core c) W.chart G.power G.old) (σ : G.SheetRoom)
    {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z) (slowZ : SlowBackgrounds Z)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l))
    (grow : FrameGrowth W.chart G.old G.order G.power)
    (leads : ∀ t : ℕ, G.RoomSolvedGapsLeads σ (max G.order (max 24 t)) (max 24 t) Finset.univ) {level : ℝ}
    (level0 : 0 ≤ level) (region : farFree F level ⊆ Z.freeDomain) : Nonempty (ServedChart Z) := by
  obtain ⟨power, gt, serves⟩ := G.roomChart_servesFrame anchors weight0 laws σ slot slowZ bgCover logCover grow leads
  exact ⟨{
    chart := Z
    background := rfl
    logarithm := rfl
    lift := fun _ _ => rfl
    level := level
    level_nonneg := level0
    region := region
    slow := slowZ
    served := ⟨_, _, _, gt, (fun p low high => (serves p low high).serves), G.roomSlot_firstMarks σ slot⟩
    mark := fun φ sign j => pathMark G.old S.context.firstBand φ sign j
    order := 7
    power := power
    room := gt
    serves_at_power p low high := (serves p low high).serves
    first_mark := G.roomSlot_firstMarks σ slot }⟩

/-- A service with growth of one request serves it. -/
theorem _root_.Hilbert16.CleanRoom.ServesGrowingIn.serves {C : PacketCore Tag F n b}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)}
    {Wq : PacketRequest m n k b} (h : ServesGrowingIn C mark order power near Wq) :
    JointGrowth.ServesRequestIn C mark order power near Wq := by
  obtain ⟨side, lead, jets, lead0, families⟩ := h
  refine ⟨side, lead, jets, lead0, fun A weight joins jet taylor back angular tuned inner less powers near' X held fit => ?_⟩
  obtain ⟨far, -, common, -, serving, -⟩ :=
    families A weight joins jet taylor back angular tuned inner less powers X held fit
  exact ⟨far, common, fun κ index ready => (serving κ index ready).elim fun S _ => ⟨S⟩⟩

/-- The wide chart of the solved slots serves its frame. Source: `04-calculus.tex:46–77,663–694,905–1004`. -/
theorem wideChartCore_served (anchors : PacketRegimeWitness C₀) (weight0 : 0 ≤ weight)
    (laws : ∀ c, AngularChartLaw (S.tuple.core c) W.chart G.power G.old)
    (leads : ∀ t : ℕ, G.RoomSolvedGapsLeads G.wideSheetRoom (max G.order (max 24 t)) (max 24 t) Finset.univ) : ChartFrameServed G.wideChartCore := by
  have bgCover (sign : Bool) (j l : Fin m) :
      LocalLiftedInclusion (solvedBackgrounds G sign j l) (G.wideChartCore.background sign j l) := by
    unfold solvedBackgrounds
    exact Stage.LocalLiftedInclusion.self _
  have logCover (sign : Bool) (j l : Fin m) :
      LocalLiftedInclusion (solvedLogarithms G sign j l) (G.wideChartCore.logarithm sign j l) := by
    unfold solvedLogarithms
    exact Stage.LocalLiftedInclusion.self _
  obtain ⟨power, gt, serves⟩ := G.roomChart_servesFrame anchors weight0 laws G.wideSheetRoom G.wideChartCore_roomSlot
    (G.wideChartCore_slow anchors) bgCover logCover G.serve.frameGrowth leads
  exact ⟨_, _, _, gt, (fun p low high => (serves p low high).serves), G.roomSlot_firstMarks G.wideSheetRoom G.wideChartCore_roomSlot⟩

/-- Every solved slot of an old scalar which restricts the context, whose room holds the real graph inputs, has a wide
frame. Source: `04-calculus.tex:46–77,210–241,663–694,905–1004`. -/
theorem slotCore_wideFrame_of_laws (anchors : PacketRegimeWitness C₀) (weight0 : 0 ≤ weight)
    (laws : ∀ c, AngularChartLaw (S.tuple.core c) W.chart G.power G.old) (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain)
    (leads : ∀ t : ℕ, G.RoomSolvedGapsLeads G.wideSheetRoom (max G.order (max 24 t)) (max 24 t) Finset.univ) :
    WideFrame (G.slotCore Q restrict inside) :=
  G.slotCore_wideFrame Q restrict inside (G.wideChartCore_slow anchors)
    (G.wideChartCore_served anchors weight0 laws leads)

/-- Every solved slot pulled by label has a wide frame. Source: `04-calculus.tex:46–77,210–241,663–694,905–1105`. -/
theorem labelSlot_wideFrame_of_laws (anchors : PacketRegimeWitness C₀) (weight0 : 0 ≤ weight)
    (laws : ∀ c, AngularChartLaw (S.tuple.core c) W.chart G.power G.old) (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core) (Φ : Stage.LabelFunctions G.graph Q.core.toPacketAtlas)
    (Ψ : ∀ l, Stage.LabelFunctions G.graph (Q.core.backgroundAtlas l))
    (zero : ∀ sign (j l : Fin m), (Ψ l).raw sign ⟨j.castSucc, 0⟩ = (Q.core.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩)
    (positive : ∀ l, (Ψ l).tree.array.IsPositive)
    (nonnegative : ∀ l sign (j : Fin m) a, a ∈ (Ψ l).tree.children sign j 0 → 0 ≤ a)
    (inside : ∀ y ∈ G.graph.realDomain, realOrdinaryGraphInput y (G.branch.value y) ∈ Q.core.realDomain)
    (leads : ∀ t : ℕ, G.RoomSolvedGapsLeads G.wideSheetRoom (max G.order (max 24 t)) (max 24 t) Finset.univ) :
    WideFrame (G.labelSlot Q restrict Φ Ψ zero positive nonnegative inside) :=
  G.labelSlot_wideFrame Q restrict Φ Ψ zero positive nonnegative inside (G.wideChartCore_slow anchors)
    (G.wideChartCore_served anchors weight0 laws leads)

/-- A core of the graph over a sheet room has a served chart with the room services: one ceiling of the angles fixed
before the orders, and for each bound of the orders one neighbourhood for every request with orders at most the bound
and its slow backgrounds up to the bound, when the square is read in one room up to each order, the old service has one
ceiling, the solved gaps have their leads, below one ceiling of the joins for the rooms, and the core has slow
backgrounds up to every bound of the orders in one neighbourhood for each bound.
Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:91–147,200–202`;
`04-calculus.tex:34–127,223–241,423–427,663–694,795–855,905–1004`. -/
theorem roomServedChart_service (anchors : PacketRegimeWitness C₀) (weight0 : 0 ≤ weight)
    (oneRoom : X.square.OneRoomReads) {near₀ : Set (ComplexSpace (n + q))} (ceilingOld : Fin m → ℝ)
    (ceilingOld0 : ∀ j, 0 < ceilingOld j) (opened₀ : IsOpen near₀) (inside₀ : complexify (Fin.append b u) ∈ near₀)
    (laws : ∀ c, AngularRoomChartLaw (S.tuple.core c) W.chart G.power G.old)
    (σ : G.SheetRoom) {Z : PacketCore G.graph.Lift F n b} (slot : G.RoomSlot σ Z) {nearZ : ℕ → Set (ComplexSpace n)}
    (realZ : ∀ top, RealNeighbourhood Z (nearZ top))
    (slowZ : ∀ top, ∀ J ≤ top, JointGrowth.SlowBackgroundsIn Z (nearZ top) J)
    (bgCover : ∀ sign j l, LocalLiftedInclusion (solvedBackgrounds G sign j l) (Z.background sign j l))
    (logCover : ∀ sign j l, LocalLiftedInclusion (solvedLogarithms G sign j l) (Z.logarithm sign j l)) {level : ℝ}
    (level0 : 0 ≤ level) (region : farFree F level ⊆ Z.freeDomain)
    (leadsFrame : ∀ t : ℕ, G.RoomSolvedGapsLeads σ (max G.order (max 24 t)) (max 24 t) Finset.univ)
    (leads : G.OneRoomGapsLeads σ ceilingOld (concentricRoom (Fin.append b u) one_pos).larger Finset.univ) :
    ∃ (V : ServedChart Z) (near : ℕ → Set (ComplexSpace n)), JointGrowth.RoomServices V near ∧
      V.mark = (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) ∧ V.order = 7 ∧ V.toWideChart.chart = Z := by
  obtain ⟨near, realN, slowN, ceiling, ceiling0, served⟩ := G.roomChart_servesIn anchors weight0 oneRoom ceilingOld
    ceilingOld0 opened₀ inside₀ laws σ slot realZ slowZ bgCover logCover leads
  have slowAll : SlowBackgrounds Z := fun J => by
    obtain ⟨jets, bound⟩ := slowZ J J le_rfl
    exact ⟨nearZ J, jets, realZ J, bound⟩
  have p₁gt : 2 < min 4 G.outer := lt_min (by norm_num) G.outer_large
  have gt : 2 < 2 + (min 4 G.outer - 2) / 3 := by linarith
  have frame : ServesFramePowers Z (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) 7
      (2 + (min 4 G.outer - 2) / 3) := fun _ low high =>
    (G.roomChart_servesFrame_at anchors weight0 (fun c => (laws c).chartLaw) σ slot slowAll bgCover logCover
      G.serve.frameGrowth leadsFrame low high).serves
  let V : ServedChart Z := {
    chart := Z
    background := rfl
    logarithm := rfl
    lift := fun _ _ => rfl
    level := level
    level_nonneg := level0
    region := region
    slow := slowAll
    served := ⟨_, _, _, gt, frame, G.roomSlot_firstMarks σ slot⟩
    mark := fun φ sign j => pathMark G.old S.context.firstBand φ sign j
    order := 7
    power := 2 + (min 4 G.outer - 2) / 3
    room := gt
    serves_at_power := frame
    first_mark := G.roomSlot_firstMarks σ slot }
  exact ⟨V, near, ⟨realN, slowN, ⟨G.firstRayDepth Z, ceiling, ceiling0, fun T =>
    (served T).imp fun _ serving p low high Wq jet taylor below => (serving p low high Wq jet taylor below).rooms⟩⟩, rfl, rfl, rfl⟩

/-- The wide chart of the solved slots has a served chart with the room services, one ceiling of the angles fixed
before the orders and one neighbourhood for each bound of the orders, when the square is read in one room up to each
order, the old service has one ceiling, the solved gaps have their leads, below one ceiling of the joins for the rooms,
and the wide chart has slow backgrounds up to every bound of the orders in one neighbourhood for each bound.
Source: `03-separation.tex:200–202`; `04-calculus.tex:34–77,423–427,663–694,905–1004`. -/
theorem wideChartCore_roomService (anchors : PacketRegimeWitness C₀) (weight0 : 0 ≤ weight)
    (oneRoom : X.square.OneRoomReads) {near₀ : Set (ComplexSpace (n + q))} (ceilingOld : Fin m → ℝ)
    (ceilingOld0 : ∀ j, 0 < ceilingOld j) (opened₀ : IsOpen near₀) (inside₀ : complexify (Fin.append b u) ∈ near₀)
    (laws : ∀ c, AngularRoomChartLaw (S.tuple.core c) W.chart G.power G.old)
    {nearZ : ℕ → Set (ComplexSpace n)} (realZ : ∀ top, RealNeighbourhood G.wideChartCore (nearZ top))
    (slowZ : ∀ top, ∀ J ≤ top, JointGrowth.SlowBackgroundsIn G.wideChartCore (nearZ top) J)
    (leadsFrame : ∀ t : ℕ, G.RoomSolvedGapsLeads G.wideSheetRoom (max G.order (max 24 t)) (max 24 t) Finset.univ)
    (leads : G.OneRoomGapsLeads G.wideSheetRoom ceilingOld (concentricRoom (Fin.append b u) one_pos).larger
      Finset.univ) :
    ∃ (V : ServedChart G.wideChartCore) (near : ℕ → Set (ComplexSpace n)), JointGrowth.RoomServices V near ∧
      V.mark = (fun φ sign j => pathMark G.old S.context.firstBand φ sign j) ∧ V.order = 7 ∧
      V.toWideChart.chart = G.wideChartCore := by
  have bgCover (sign : Bool) (j l : Fin m) :
      LocalLiftedInclusion (solvedBackgrounds G sign j l) (G.wideChartCore.background sign j l) := by
    unfold solvedBackgrounds
    exact Stage.LocalLiftedInclusion.self _
  have logCover (sign : Bool) (j l : Fin m) :
      LocalLiftedInclusion (solvedLogarithms G sign j l) (G.wideChartCore.logarithm sign j l) := by
    unfold solvedLogarithms
    exact Stage.LocalLiftedInclusion.self _
  exact G.roomServedChart_service anchors weight0 oneRoom ceilingOld ceilingOld0 opened₀ inside₀ laws G.wideSheetRoom
    G.wideChartCore_roomSlot realZ slowZ bgCover logCover G.level_nonneg (fun p hp => hp) leadsFrame leads

end SheetGraph

#print axioms JointGrowth.RoomService.toServes
#print axioms JointGrowth.RoomServes.withRooms
#print axioms SheetGraph.labelSlot_wideFrame_of_laws
#print axioms SheetGraph.roomChart_servesAt
#print axioms SheetGraph.roomSlot_firstMarks
#print axioms SheetGraph.roomChart_servesFrame_at
#print axioms SheetGraph.roomChart_servesFrame
#print axioms SheetGraph.roomChart_servesIn
#print axioms SheetGraph.roomServedChart_service
#print axioms SheetGraph.wideChartCore_roomService
#print axioms ServesGrowingIn.serves
#print axioms SheetGraph.wideChartCore_served
#print axioms SheetGraph.slotCore_wideFrame_of_laws

end Hilbert16.CleanRoom

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.RequestRooms.AngularRooms
/-! # Room service for anchor-window trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The bounds of the rooms of served tests which do not depend on the reference family: the side weight and the buffer
power. The depth is positive at the real inputs of the served tests, and the first rooms reach below the real ray to
it, up to one constant of the serving.
Source: `02-flags.tex:581–634`; `03-separation.tex:36–54,114–147,276–277`; `04-calculus.tex:46–52`. -/
structure WindowRoomBounds {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    {near : Set (ComplexSpace n)} {order : ℕ} {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {X : WindowFrameTrials K near order A}
    (S : WindowFrameServing K mark power W X) (side : ℝ) (depth : RayDepth K) (D : ℝ) : Prop where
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
def WindowServesRoomsAt (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (depth : RayDepth K) (jets : ℕ) (W : PacketRequest m n k b) (side lead : ℝ) :
    Prop :=
  ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι),
    side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
    jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → A.InAngularRooms →
    (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
    ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
    ∀ {near' : Set (ComplexSpace n)} (X : WindowFrameTrials K near' order A), X.box ⊆ near →
      X.box ⊆ W.ordinary.larger → (∀ i, (A.test i).path.anchor - W.backstep ≤ X.start i) →
      ∃ far : RateThreshold m, CommonFar A far ∧ ∃ D : ℝ, 0 < D ∧
        ∀ (κ : Type) (index : κ → ι),
          (∀ a, X.ServedWith far lead (index a)) →
          ∃ S : WindowFrameServing K mark power W (X.reindex index), WindowRoomBounds S side depth D ∧
            (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
            ∀ step : ℝ, lead ≤ step → ∀ a, X.LeadsBy far step (index a) →
              (S.actual.test a).geometry.commonStart = X.start (index a)

/-- The service of one finite request with the bounds of the rooms, at a number of jets fixed before the request. The
lead is fixed with the class of the request: the same lead serves every request which agrees with it before the ceiling
of its angles and has its angles at most those of the request, at every backstep and side weight, with a side weight
fixed with that request.
Source: `02-flags.tex:305–336,581–634,659–697`; `03-separation.tex:91–147,191–204`;
`04-calculus.tex:36–77,199–202,223–241,795–855`. -/
def WindowServesRoomsWith (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (depth : RayDepth K) (jets : ℕ) (W : PacketRequest m n k b) : Prop :=
  ∃ lead : ℝ, 0 ≤ lead ∧ ∀ W' : PacketRequest m n k b, W.SameBeforeCeiling W' →
    (∀ j, W'.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) → ∃ side : ℝ,
    WindowServesRoomsAt K mark order power near depth jets W' side lead

end Hilbert16.CleanRoom.JointGrowth

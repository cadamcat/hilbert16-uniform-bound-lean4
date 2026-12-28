import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.RequestRooms.AngularRooms
/-! The side bound of a served request, fixed before the family.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}


/-- A served request retains its side weight bound. -/
def ServesStartsAtWithWeight (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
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
            (∀ a, (S.actual.test a).geometry.sideWeight ≤ side) ∧
            (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
            ∀ step : ℝ, lead ≤ step → ∀ a, X.LeadsBy far step (index a) →
              (S.actual.test a).geometry.commonStart = X.start (index a)

/-- Use the side bound of the supplied rooms at their original starts. -/
theorem ServesRoomsAt.startsAtWithWeight {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order : ℕ} {power : ℝ} {near : Set (ComplexSpace n)} {depth : RayDepth K} {jets : ℕ} {W : PacketRequest m n k b}
    {side lead : ℝ} (serve : ServesRoomsAt K mark order power near depth jets W side lead) :
    ServesStartsAtWithWeight K mark order power near jets W side lead := by
  intro n₁ b₁ R₁ ι A weight joins jet taylor back angular tuned inner less powers near' X held fit
  have starts (i : _) : (A.test i).path.anchor - W.backstep ≤ X.start i := by
    have := (A.test i).working_anchor_after_tuning
    have := X.start_after i
    linarith
  obtain ⟨far, common, _, _, served⟩ := serve A weight joins jet taylor angular tuned inner less powers X held fit starts
  refine ⟨far, common, fun κ index ready => ?_⟩
  obtain ⟨S, bounds, path, start⟩ := served κ index ready
  exact ⟨S, bounds.weight, path, start⟩

end Hilbert16.CleanRoom.JointGrowth

#print axioms Hilbert16.CleanRoom.JointGrowth.ServesRoomsAt.startsAtWithWeight

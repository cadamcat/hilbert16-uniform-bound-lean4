import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.RequestRooms.AngularRooms
/-! # Serving anchor-window trials from their starts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

namespace JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A start service can carry information about the actual served
tests through the real-ray construction. -/
def WindowServesStartsAtWith (K : PacketCore Tag F n b) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ)
    (near : Set (ComplexSpace n)) (jets : ℕ) (W : PacketRequest m n k b) (side lead : ℝ)
    (receipt : ∀ {κ : Type}, ControlledPacketTests F b W κ → Prop) : Prop :=
  ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
    (A : ControlledPacketTests F b₁ R₁ ι),
    side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
    jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < W.backstep → A.InAngularRooms →
    (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
    ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
    ∀ {near' : Set (ComplexSpace n)} (X : WindowFrameTrials K near' order A), X.box ⊆ near →
      X.box ⊆ W.ordinary.larger → ∃ far : RateThreshold m, CommonFar A far ∧
        ∀ (κ : Type) (index : κ → ι),
          (∀ a, X.ServedWith far lead (index a)) →
          ∃ S : WindowFrameServing K mark power W (X.reindex index), receipt S.actual ∧
            (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
            ∀ step : ℝ, lead ≤ step → ∀ a, X.LeadsBy far step (index a) →
              (S.actual.test a).geometry.commonStart = X.start (index a)

/-- Without an extra conclusion, the service is the original start service. -/
theorem WindowServesStartsAt.with_trivial
    {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near : Set (ComplexSpace n)} {jets : ℕ} {W : PacketRequest m n k b} {side lead : ℝ}
    (h : WindowServesStartsAt K mark order power near jets W side lead) :
    WindowServesStartsAtWith K mark order power near jets W side lead (fun {_} _ => True) := by
  intro n₁ b₁ R₁ ι A sides joins jet taylor short angular explicit inner less powers near' X held fit
  obtain ⟨far, common, admit⟩ := h A sides joins jet taylor short angular explicit inner less powers X held fit
  refine ⟨far, common, fun κ index ready => ?_⟩
  obtain ⟨S, starts, pays⟩ := admit κ index ready
  exact ⟨S, trivial, starts, pays⟩

/-- The selected room service also supplies a bound for the actual side
weights when its start receipt is used. -/
theorem WindowServesRoomsAt.startsAt_withSide
    {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near : Set (ComplexSpace n)} {depth : RayDepth K} {jets : ℕ} {W : PacketRequest m n k b} {side lead : ℝ}
    (h : WindowServesRoomsAt K mark order power near depth jets W side lead) :
    WindowServesStartsAtWith K mark order power near jets W side lead
      (fun {_} B => ∀ i, (B.test i).geometry.sideWeight ≤ side) := by
  intro n₁ b₁ R₁ ι A sides joins jet taylor short angular explicit inner less powers near' X held fit
  have starts (i : ι) : (A.test i).path.anchor - W.backstep ≤ X.start i := by
    linarith [(A.test i).working_anchor_after_tuning, X.start_after i]
  obtain ⟨far, common, D, D0, admit⟩ := h A sides joins jet taylor angular explicit inner less powers X held fit starts
  refine ⟨far, common, fun κ index ready => ?_⟩
  obtain ⟨S, bounds, late, exactStart⟩ := admit κ index ready
  exact ⟨S, bounds.weight, late, exactStart⟩

#print axioms WindowServesRoomsAt.startsAt_withSide

end Hilbert16.CleanRoom.JointGrowth

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredStartService
import Hilbert16.CleanRoom.Calculus.AngularRayReceipt
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The prescribed side bound on the served real rays

The numerical reply fixes the bound on the side weight before the actual
family is selected. The two real-ray preparations preserve that bound.
Source: 02-flags.tex:581–634; 03-separation.tex:91–112,132–147;
04-calculus.tex:46–77,223–241,663–694,795–855. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination JointGrowth
open scoped Topology

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {K : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}

/-- The selected side bound belongs to all the actual served real rays. -/
theorem windowRoomRays_of_explicitAtWithSide {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    {near : Set (ComplexSpace n)} (N : RealNeighbourhood K near) {W : PacketRequest m n k b}
    {jets₀ : ℕ} {depth : RayDepth K} {side lead : ℝ} (lead0 : 0 ≤ lead) (serves : WindowServesRoomsAt K mark order power near depth jets₀ W side lead)
    (slow : WindowBackgroundsIn K near order) (large : 2 < power) (anchors : PacketRegimeWitness C₀) :
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι), R₁.backstep < W.backstep →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ (O : StripTests n b ι) (box : Set (ComplexSpace n)), IsCompact box → box ⊆ near → box ⊆ W.ordinary.larger →
        (∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) →
        O.SlowAbout (fun i => (A.test i).path.anchor) (fun i => (A.test i).workingAnchor - R₁.backstep) →
        ∃ far : RateThreshold m, CommonFar A far ∧
          ∃ S : RoomRays K mark power W A O far (lead + 1 + 1),
            ∀ a, (S.actual.test a).geometry.sideWeight ≤ side := by
  intro n₁ b₁ R₁ ι A shorter explicit O box compact fit within range flat
  exact windowRoomRays_of_explicitAt_withReceipt
    (receipt := fun {_} B => ∀ i, (B.test i).geometry.sideWeight ≤ side)
    N lead0 serves.startsAt_withSide (fun paid index i => paid (index i))
    slow large anchors A shorter explicit O box compact fit within range flat

#print axioms windowRoomRays_of_explicitAtWithSide

end Hilbert16.CleanRoom

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.CleanRoom.RootBasis
/-! # Background identity transitions of a retested chart

At an admitted unused transition, the background representatives
of the parent and its zero child evaluate the same holomorphic
chart background. The scalar uses its own raw comparison.
Source: `04-calculus.tex:141–158,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m M N L : ℕ} {F : FlagSignature M L} {b : Space N}
  {C : RealFlagCoordinates F N b} {K : PacketCore (FlagLift F) F N b}
  {R : PacketRequest M N L b} {t : PacketTest F N b R}

/-- The chart's background atlases supply the background part of every
unused seam for the actual representatives at the admitted point. -/
theorem Unused.of_frame_and_raw (node : Fin m ↪o Fin M)
    (frame : RootFrame C K) (Ev : PacketEvaluation K t)
    (raw : ∀ a ∈ R.transitions, a.band ∉ range node →
      ∀ z ∈ t.admittedRegion Ev.coverageThreshold a.sign a.band .fringe,
        z ∈ Ev.domain a.sign ⟨a.band.castSucc, a.prefixValues⟩ →
        z ∈ Ev.domain a.sign (PacketLabel.child a.band a.prefixValues 0) →
        UnusedSeam K.toPacketAtlas a.band a.prefixValues a.sign (t.input z) (Ev.lift a.sign a.band)
          (Ev.raw a.sign (PacketLabel.child a.band a.prefixValues 0)).lift) :
    Unused node Ev := by
  obtain ⟨_,E,regular,_,atlases,_⟩ := frame
  have atlas := eq_of_heq atlases
  intro a ha inserted z hz
  dsimp only
  refine ⟨raw a ha inserted z hz,?_⟩
  intro i parent child
  let childLabel := PacketLabel.child a.band 0 0
  let childMark := (Ev.backgroundRaw (node i) a.sign childLabel).lift
  have parentRep : Nonempty (RepresentativeAt ((K.backgroundAtlas (node i)).raw a.sign
      ⟨a.band.castSucc, 0⟩) (Ev.lift a.sign a.band) (t.input z)) := by
    have readParent := (Ev.backgroundRaw (node i) a.sign ⟨a.band.castSucc, 0⟩).sample_representative parent
    rw [Ev.backgroundRaw_lift] at readParent
    obtain ⟨representative,_⟩ := readParent
    exact ⟨representative⟩
  have childRep : Nonempty (RepresentativeAt ((K.backgroundAtlas (node i)).raw a.sign childLabel)
      childMark (t.input z)) := by
    obtain ⟨representative,_⟩ := (Ev.backgroundRaw (node i) a.sign childLabel).sample_representative child
    exact ⟨representative⟩
  change Present id ((K.backgroundAtlas (node i)).raw a.sign ⟨a.band.castSucc, 0⟩)
    ((K.backgroundAtlas (node i)).raw a.sign childLabel) (Ev.lift a.sign a.band) childMark (t.input z)
  rw [atlas] at parentRep childRep ⊢
  obtain ⟨r⟩ := parentRep
  obtain ⟨s⟩ := childRep
  refine ⟨r,s,Eventually.of_forall fun x => ?_⟩
  have zeroChild : (PacketLabel.child a.band 0 0).2 = 0 := by
    change (Fin.snoc (α := fun _ => ℝ) 0 0 : Space (a.band.val + 1)) = 0
    ext j
    refine Fin.lastCases ?_ (fun _ => ?_) j
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]
  change (if (PacketLabel.child a.band 0 0).2 = 0 then
      E.background (complexOrdinaryPart x) (node i) else 0) =
    (if (0 : Space a.band.val) = 0 then E.background (complexOrdinaryPart x) (node i) else 0)
  simp only [zeroChild, if_pos rfl]

#print axioms Unused.of_frame_and_raw

end Hilbert16.CleanRoom.Refinement

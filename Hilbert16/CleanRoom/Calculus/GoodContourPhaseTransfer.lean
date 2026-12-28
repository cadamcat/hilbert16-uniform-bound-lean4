import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Tools.JointLawReplyHorizontalPhase
import Hilbert16.Separation.GoodPhase
/-! # Phase bounds on retained good contours -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R W : PacketRequest m n k b}
  {A : ControlledPacketTests F b R ℕ} {B : ControlledPacketTests F b W ℕ}

/-- The good contour of a band lies below its side. -/
theorem good_height_mem_belowSide {sign : Bool} (room : BandRoom sign) {u : ℝ} (past : room.start < u) :
    atHeight sign u (room.good u) ∈ room.belowSide := by
  refine ⟨good_height_mem_band room past, ?_⟩
  rw [atHeight_re, signedHeight_atHeight]
  linarith [(room.ordered u past).2.1, room.collar_positive u past, room.side_positive u past]

/-- Retaining the good contours and logarithms preserves the phase bound there.
Source: 02-flags.tex:581–597; 03-separation.tex:278–290. -/
theorem uniformGoodContourPhase_of_restriction (phase : UniformGoodContourPhase A)
    (domains : ∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain)
    (good : ∀ i sign j u, ((B.test i).geometry.room sign j).start < u →
      ((B.test i).geometry.room sign j).good u = ((A.test i).geometry.room sign j).good u)
    (reference : ∀ i, (B.test i).path.referenceLog = (A.test i).path.referenceLog)
    (log : ∀ i sign j z, z ∈ ((B.test i).geometry.room sign j).domain →
      ((B.test i).geometry.determination sign j).logarithm j z =
        ((A.test i).geometry.determination sign j).logarithm j z) : UniformGoodContourPhase B := by
  obtain ⟨c, U, bound⟩ := phase
  refine ⟨c, U, fun i sign j u past late => ?_⟩
  let room := (B.test i).geometry.room sign j
  let z := atHeight sign u (room.good u)
  have here : z ∈ room.domain := good_height_mem_band room past
  have there := domains i sign j here
  have oldStart : ((A.test i).geometry.room sign j).start < u := by
    simpa only [z, atHeight_re] using there.1
  have localLog : (fun w => (((B.test i).geometry.determination sign j).logarithm j w).im)
      =ᶠ[𝓝 z] (fun w => (((A.test i).geometry.determination sign j).logarithm j w).im) := by
    filter_upwards [room.isOpen_domain.mem_nhds here] with w hw
    exact congrArg Complex.im (log i sign j w hw)
  change |fderiv ℝ _ z 1| ≤ _
  rw [localLog.fderiv_eq (𝕜 := ℝ), reference i]
  simpa only [z, room, good i sign j u past] using bound i sign j u oldStart late

#print axioms good_height_mem_belowSide
#print axioms uniformGoodContourPhase_of_restriction

end Hilbert16.CleanRoom

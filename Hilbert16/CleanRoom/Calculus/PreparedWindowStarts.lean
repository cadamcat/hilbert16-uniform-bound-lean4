import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedWindowHistories
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRecut
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Prescribed later starts of the bounded histories

A later cut keeps the actual numerical flag calibration, the common
bounded strip and the selected scalar answer.
Source: `03-separation.tex:91–112,1211–1287,1335–1392`;
`04-calculus.tex:46–77,93–158`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

/-- The selected bounded strip can be cut at later prescribed anchors
on its same paths and with its original finite comparisons. -/
theorem windowHistories_starts (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) : CertifiedFamilyStartRestrictions ((H).production regime later targets probes) := by
  rintro _ old s anchor ⟨a, rfl, held⟩ _ moved starts
  obtain ⟨B, seed, Y, family, tracked, lifts⟩ := held.exists_recutReply P.answers a anchor moved
  have cuts (i : ℕ) : PacketTestStartRestriction (old.family.test i) (Y.family.test i)
      (anchor i - (P.answers.working a).backstep) (anchor i) := family.symm ▸ B.tests i
  have names : Y.family.threshold = old.family.threshold := by rw [family, B.threshold]
  have after (i : ℕ) : (old.family.test i).geometry.commonStart ≤ (Y.family.test i).geometry.commonStart := by
    rw [(cuts i).start, (old.family.test i).geometry_backstep]
    exact sub_le_sub_right (moved i) _
  have forward : Y.family.UniformClockFreeThresholds := by
    intro G clock listed width paid
    obtain ⟨N, ready⟩ := old.forward G clock (names ▸ listed) width paid
    refine ⟨N, fun i late u past => ?_⟩
    rw [(cuts i).path]
    refine ready i late u ?_
    rw [(cuts i).anchor] at past
    linarith [moved i]
  obtain ⟨controls⟩ := familyControls_of_angular tracked.angular
  let next := selectWindowTracked service regime within a Y.bounds tracked forward
    (fun e h => old.clock_split e (names ▸ h)) controls
    (tendsto_atTop_mono (fun i => (moved i).trans (cuts i).anchor.ge) old.anchors_far) (fun i j u past => by
      rw [(cuts i).path]
      exact old.rate i j u ((after i).trans_lt past))
  refine ⟨next, ⟨a, rfl, tracked⟩, fun i => ?_, fun i => ?_, names⟩
  · rw [starts i]
    exact cuts i
  · exact (funext fun sign => funext fun j => Y.lifts i sign j).trans (lifts i)

#print axioms windowHistories_starts

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers

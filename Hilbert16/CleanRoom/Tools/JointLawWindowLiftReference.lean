import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.EarlierFamilyTests
import Hilbert16.CleanRoom.Tools.JointLawDepthPositive
import Hilbert16.CleanRoom.Tools.JointLawTrackedLift
/-! # The prepared comparison family for a bounded tracked lift -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C}
  {near : Set (ComplexSpace n)} {R W : PacketRequest m n k b} {ι : Type}

/-- The selected comparison family keeps the free and ordinary functions,
physical cuts and usable points of the original tests. Its first edges can
be compared with the wider bounded trials.
Source: `02-flags.tex:305–336,581–634`; `04-calculus.tex:46–77,795–817`. -/
structure WindowLiftReference (depth : RayDepth V.chart) (A : ControlledPacketTests F b W ι)
    (carried : V.Carries A) {s : ℝ} (s0 : 0 < s) where
  family : ControlledPacketTests F b (JointGrowth.withBackstep W s s0) ι
  path : ∀ i, (family.test i).path = ((testsAtEarlier A carried.tunedRules s0).test i).path
  ordinary : ∀ i, (family.test i).ordinary = (A.test i).ordinary
  anchor : ∀ i, (family.test i).workingAnchor = (A.test i).workingAnchor - W.backstep + s
  cut : ∀ i, (family.test i).workingAnchor - s = (A.test i).workingAnchor - W.backstep
  usable : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 ≤ signedHeight sign z →
    z ∈ usablePacketBand (family.test i) sign j
  carried : V.Carries family
  angular : family.InAngularRooms
  explicit : ∀ i, ExplicitPath (family.test i).path ((family.test i).workingAnchor - s)
  thin : SlackThinRooms depth family
  floor : FloorAfterStarts family

end Hilbert16.CleanRoom.JointGrowth

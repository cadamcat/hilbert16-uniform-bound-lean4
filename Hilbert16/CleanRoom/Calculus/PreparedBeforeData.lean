import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.RequestRooms.AngularRooms
/-! # Prepared families before a working cut
Source: `02-flags.tex:288–322,502–508`; `04-calculus.tex:34–77,795–812`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- A family has the consecutive floor ready after its common starts: on each member's path every gap of two
consecutive logarithms is at least one after the member's common start. It reads the gaps a fixed number of steps
before a column (`LeftSlack`). Source: `02-flags.tex:288–336,389–404`. -/
def FloorAfterStarts {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι) : Prop :=
  ∀ i v, (A.test i).geometry.commonStart < v → (LeftSlack.consecutiveFloor m).Ready (A.test i).path v

/-- Two tests have the same angle and owning collar of a join on the
given forward ray. The side and the rest of the rooms may differ. -/
def _root_.Hilbert16.Blueprint.PacketTest.SameJoinFrom
    {Q : PacketRequest m n k b} (T : PacketTest F n b R) (U : PacketTest F n b Q)
    (j : Fin m) (cut : ℝ) : Prop :=
  T.geometry.epsilon j = U.geometry.epsilon j ∧
    ∀ sign t, cut ≤ t →
      (T.geometry.room sign j).good t = (U.geometry.room sign j).good t ∧
      (T.geometry.room sign j).collarWidth t = (U.geometry.room sign j).collarWidth t

/-- The selected reference family for the longer interval required by a
finite request. The earlier preparation keeps the free functions and the
backgrounds on the reading ray and retains its usable band points. -/
structure PreparedBeforeData (A : ControlledPacketTests F b R ι) (reserve : ℝ) (nonnegative : 0 ≤ reserve) where
  reference : ControlledPacketTests F b (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)) ι
  angular : reference.InAngularRooms
  sidePower : ∀ i, (reference.test i).geometry.sidePower = (A.test i).geometry.sidePower
  workingAnchor : ∀ i, (reference.test i).workingAnchor = (A.test i).workingAnchor
  freeLog : ∀ i, (reference.test i).path.freeLog = (A.test i).path.freeLog
  anchor : ∀ i, (reference.test i).path.anchor = (A.test i).path.anchor
  marks : ∀ i, (reference.test i).path.uncappedAnchor = (A.test i).path.uncappedAnchor
  backgrounds : ∀ i, EqOn (reference.test i).path.referenceBackground (A.test i).path.referenceBackground
    (Ioi ((A.test i).workingAnchor - R.backstep))
  usable : ∀ i sign j, usablePacketBand (A.test i) sign j ⊆ usablePacketBand (reference.test i) sign j
  retainedJoin : ∀ i j, j ∈ R.retainedJoins →
    (reference.test i).SameJoinFrom (A.test i) j ((A.test i).workingAnchor - R.backstep)
  explicit : ∀ i, ExplicitRulesTo (reference.test i).path ((A.test i).workingAnchor - R.backstep - reserve)
  floor : FloorAfterStarts reference

/-- A carried family is prepared on the specified interval before its cut.
The reserve can be fixed with the request before choosing the family. -/
def PreparedBefore (A : ControlledPacketTests F b R ι) (reserve : ℝ) : Prop :=
  ∃ nonnegative : 0 ≤ reserve, Nonempty (PreparedBeforeData A reserve nonnegative)

end Hilbert16.CleanRoom

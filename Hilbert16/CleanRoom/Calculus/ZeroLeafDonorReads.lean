import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.InnerSidePlacement
import Hilbert16.CleanRoom.Calculus.KeptChildUpgrade
import Hilbert16.CleanRoom.Calculus.PositiveCappedTerminalFamily
import Hilbert16.CleanRoom.Calculus.PositiveCertifiedReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafPointValue
import Hilbert16.Separation.Pending.UniformTerminalSource
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The room reads of a selected child upgrade

A child upgrade uses the contour of its actual later family. If that family is
reached by nested certified steps, the upgrade's selected room lies in the
initial certified room, with the same logarithms. A strictly later contour
level keeps the angle of the band read by the upgrade.
Source: `03-separation.tex:91–112,1065–1116,1211–1256,1336–1354`; `04-calculus.tex:505–511`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}
  {P : UniformPrefixFamily D p ell} {c : ℝ} {R₀ R₁ : PacketRequest m n k b}
  {S : ControlledHistoryFamily D R₀} {S' : ControlledHistoryFamily D R₁}

open private packetTest_geometry_epsilon_eq_of_heq from Hilbert16.Separation.Pending.UniformTerminalSource

/-- The selected room of the actual donor has the initial family's logarithms. Its
angle in the read band is bounded by the donor request's ceiling. -/
theorem UniformChildUpgrade.reads_of_certified_donor (U : UniformChildUpgrade P c)
    (reach : CertifiedReach D S S') (sign : Bool)
    (donor : ∀ q, (U.upgrade q).contourHistory = S'.history q)
    (level : ∀ q, p < (U.upgrade q).contourLevel) :
    (∀ q, ((U.upgrade q).selected.geometry.room sign p).domain ⊆
        ((S.family.test q).geometry.room sign p).domain ∧
      ∀ l, ∀ w ∈ ((U.upgrade q).selected.geometry.room sign p).domain,
        ((U.upgrade q).selected.geometry.determination sign p).logarithm l w =
          ((S.family.test q).geometry.determination sign p).logarithm l w) ∧
    ∀ q, (U.upgrade q).selected.geometry.epsilon p ≤ R₁.maximumJoinEpsilon p := by
  constructor
  · intro q
    let T := D.pathSupply.state (U.upgrade q).contourHistory
    have room_eq : ((T.family.test ()).geometry.room sign p).domain =
        ((S'.family.test q).geometry.room sign p).domain := by
      dsimp [T]
      rw [donor q, room_eq_of_heq (S'.request q) (S'.tests q) sign p]
    have subset : ((U.upgrade q).selected.geometry.room sign p).domain ⊆
        ((S.family.test q).geometry.room sign p).domain := by
      intro w hw
      apply reach.rooms q sign p
      rw [← room_eq]
      exact (U.upgrade q).selected.domains sign p hw
    refine ⟨subset, fun l w hw => ?_⟩
    rw [(U.upgrade q).selected.logarithms sign p]
    obtain ⟨path, lift⟩ := reach.path q
    have input_eq : (T.family.test ()).input = (S.family.test q).input := by
      have actual : (T.family.test ()).input = (S'.family.test q).input := by
        dsimp [T]
        rw [donor q]
        exact input_eq_of_heq (S'.request q) (S'.tests q)
      rw [actual]
      funext w
      simp only [PacketTest.input, path.1, path.2.2.2.2.2]
    have lift_eq : (T.evaluation ()).lift = (S.evaluation q).lift := by
      dsimp [T]
      rw [donor q, S'.lifts q, lift]
    exact logarithm_eq_of_same_input_lift (S.evaluation q) (T.evaluation ())
      (subset hw) ((U.upgrade q).selected.domains sign p hw)
      (congrFun input_eq w) lift_eq l
  · intro q
    rw [(U.upgrade q).selected.inner_epsilon p (level q), donor q,
      packetTest_geometry_epsilon_eq_of_heq (S'.request q) (S'.tests q) p]
    exact (S'.family.test q).join_epsilon_guard p

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.UniformChildUpgrade.reads_of_certified_donor

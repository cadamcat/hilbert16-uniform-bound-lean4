import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.InnerSidePlacement
import Hilbert16.CleanRoom.Calculus.SelectedPlacementAlong
import Hilbert16.CleanRoom.Calculus.ZeroLeafPointValue
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The selected geometry of an upgrade has the logarithms of the certified test on its room

Along the zero-leaf chain on a certified family, the contour state of an upgrade has the input of the certified test
(the same packet path through the member), and the selected geometry has the band logarithms of the contour state (an
angular narrowing). So once the selected room of a band lies in the certified test's room and the contour state has the
lift of the member, the selected geometry has the band logarithms of the certified test on its room: the nesting read of
the leaf reduces to the nesting of the rooms and the lift of the contour state.
Source: `03-separation.tex:91–112,1065–1116`; `04-calculus.tex:90–100`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The contour state of an upgrade along the zero-leaf chain has the input of the certified test. -/
theorem UniformChildUpgrade.contour_input {D : PacketData C} {R₀ : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R₀} (chain : UniformFirstLeafChain D 0 S) (p : Fin m) {c : ℝ}
    (U : UniformChildUpgrade (chain.node p) c) (q : ℕ) :
    ((D.pathSupply.state (U.upgrade q).contourHistory).family.test ()).input = (S.family.test q).input := by
  have h1 : ((chain.node p).member q).test.input =
      ((D.pathSupply.state (U.upgrade q).contourHistory).family.test ()).input := by
    obtain ⟨hfree, -, -, -, -, hord⟩ := (U.upgrade q).contour_path
    funext w
    simp only [PacketTest.input, hfree, hord]
  rw [← h1, UniformPrefixFamily.member_input]
  obtain ⟨hfree, -, -, -, -, hord⟩ := chain.same_path p q
  funext w
  simp only [PacketTest.input, hfree, hord]

/-- **The selected geometry keeps the logarithms of the certified test** on its room of a band, once that room lies in
the certified test's room of the band and the contour state has the lift of the member. -/
theorem UniformChildUpgrade.keeps_logs {D : PacketData C} {R₀ : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R₀} (chain : UniformFirstLeafChain D 0 S) (p : Fin m) {c : ℝ}
    (U : UniformChildUpgrade (chain.node p) c) (q : ℕ) (sign : Bool)
    (rooms : ((U.upgrade q).selected.geometry.room sign p).domain ⊆
      ((S.family.test q).geometry.room sign p).domain)
    (lift : ((D.pathSupply.state (U.upgrade q).contourHistory).evaluation ()).lift =
      (((chain.node p).member q).evaluation ()).lift) :
    ∀ l, ∀ w ∈ ((U.upgrade q).selected.geometry.room sign p).domain,
      ((U.upgrade q).selected.geometry.determination sign p).logarithm l w =
        ((S.family.test q).geometry.determination sign p).logarithm l w := by
  intro l w hw
  rw [(U.upgrade q).selected.logarithms sign p]
  have hwC : w ∈ (((D.pathSupply.state (U.upgrade q).contourHistory).family.test ()).geometry.room sign p).domain :=
    (U.upgrade q).selected.domains sign p hw
  have hwS := rooms hw
  have hin : ((D.pathSupply.state (U.upgrade q).contourHistory).family.test ()).input w =
      (S.family.test q).input w := by
    rw [UniformChildUpgrade.contour_input chain p U q]
  have hl : ((D.pathSupply.state (U.upgrade q).contourHistory).evaluation ()).lift = (S.evaluation q).lift := by
    rw [lift, UniformPrefixFamily.member_lift, chain.lifts p q]
  exact logarithm_eq_of_same_input_lift (S.evaluation q)
    ((D.pathSupply.state (U.upgrade q).contourHistory).evaluation ()) hwS hwC hin hl l

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.UniformChildUpgrade.contour_input
#print axioms Hilbert16.CleanRoom.Cleanup.UniformChildUpgrade.keeps_logs

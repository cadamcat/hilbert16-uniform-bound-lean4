import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedValueAt
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingDonorValues
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
/-! # The value on points receding from the starting family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {p : Fin m} {ell : Space m} {R₀ W : PacketRequest m n k b} {ι : Type}

/-- Points receding from the working anchors eventually pay the lead
of the selected earlier child. Its value estimate applies once the
points enter the measured inner part.
Source: `03-separation.tex:91–112,1236–1287,1335–1427`; `04-calculus.tex:504–532`. -/
theorem WorkingLabelRead.value_decay_along
    {S : ControlledHistoryFamily D R₀} {c : ℝ} {hp : p.val + 1 < m}
    {lead θ weight power decay : ℝ} (U : WorkingLabelRead S p ell c hp lead θ weight power decay)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (i : ℕ → ι) (z : ℕ → ℂ) (sign : Bool)
    (room : ∀ q, z q ∈ ((A.test (i q)).geometry.room sign p).domain)
    (height : ∀ q, 0 ≤ signedHeight sign (z q))
    (inner : ∀ᶠ q in atTop, InnerVerticalAt (A.test (i q)) θ weight power sign p (z q))
    (levels : ∀ L : ℝ, ∀ᶠ q in atTop,
      (∀ l, L ≤ (A.test (i q)).path.rate l (z q).re) ∧
      (∀ l, L ≤ (A.test (i q)).path.referenceLog l (z q).re) ∧
      ∀ l l' : Fin m, l < l' → L ≤ (A.test (i q)).path.referenceLog l (z q).re -
        (A.test (i q)).path.referenceLog l' (z q).re)
    (cert : ∀ q, CertifiedValuePointClauses (A.test (i q)) (E (i q)).lift (S.family.test q) (S.evaluation q)
      sign p (z q))
    (bufferUpper : ∃ B : ℕ, ∀ q, (S.family.test q).geometry.bufferPower ≤ B)
    (behind : Tendsto (fun q => (z q).re - (S.family.test q).workingAnchor) atTop atTop)
    (powerLower : 2 ≤ power)
    (covers : ∀ q, z q ∈ (E (i q)).domain sign (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∀ᶠ q in atTop, ‖((E (i q)).raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] (z q)‖ ≤
      U.upgrade.constant * Real.exp (-decay * (A.test (i q)).path.joinCost p (z q).re) := by
  let tail (q : ℕ) := q + U.head
  have cofinal : Tendsto tail atTop atTop := tendsto_add_atTop_nat U.head
  let T := S.reindexCofinal tail cofinal
  have late : ∀ᶠ q : ℕ in atTop, (S.family.test q).workingAnchor + lead ≤ (z q).re := by
    filter_upwards [behind.eventually_ge_atTop lead] with q enough
    linarith
  have far : Tendsto (fun q => (z q).re) atTop atTop :=
    tendsto_atTop_mono' atTop late (tendsto_atTop_add_const_right _ lead S.anchors_far)
  have past : ∀ᶠ q : ℕ in atTop, (U.parent.source.family.test q).workingAnchor +
      max U.upgrade.lead (clockValue U.upgrade.far) ≤ (z (tail q)).re := by
    filter_upwards [cofinal.eventually late] with q enough
    rw [U.parentPath.anchor q]
    change (S.family.test (tail q)).workingAnchor + _ + _ ≤ (z (tail q)).re
    linarith [U.past]
  obtain ⟨buffer, bound⟩ := bufferUpper
  have values := WorkingChildUpgrade.value_decay_at_certified_points_of_eventually_inner (S := T)
    U.parent U.upgrade hp U.parentPath.path U.parentPath.lift
    (fun q => ⟨U.donorPath.path q, U.donorPath.lift q⟩) U.donorPath.room U.contour U.band A E
    (i ∘ tail) (z ∘ tail) sign (fun q => room (tail q)) (fun q => height (tail q))
    (cofinal.eventually inner) (fun L => cofinal.eventually (levels L)) (far.comp cofinal)
    (fun q => cert (tail q)) ⟨buffer, fun q => bound (tail q)⟩ past U.angle U.side powerLower
    U.sidePower U.precision (fun q => covers (tail q))
  obtain ⟨N, all⟩ := eventually_atTop.mp values
  refine eventually_atTop.mpr ⟨N + U.head, fun q hq => ?_⟩
  have h := all (q - U.head) (by omega)
  have index : tail (q - U.head) = q := Nat.sub_add_cancel (by omega)
  exact index ▸ h

#print axioms WorkingLabelRead.value_decay_along

end Hilbert16.CleanRoom.Cleanup

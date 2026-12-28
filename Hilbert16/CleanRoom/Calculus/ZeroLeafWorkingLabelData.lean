import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
/-! # A selected earlier label past the certified working cut

At cofinal certified points, the bounded initial sample and the selected
child use the same physical column, path and marked input. Once the
finite sequence of advances is past its working leads, one comparison
threshold serves all members of the original family.
Source: `03-separation.tex:91–112,1065–1116,1211–1287,1336–1427`;
`04-calculus.tex:46–77,494–532`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {p : Fin m} {ell : Space m} {R₀ W : PacketRequest m n k b}
  {ι : Type}

/-- The chosen earlier child and its paired histories, with the numerical
bounds paid by that choice. The lead includes the advance from the foot
of the certified window to the parent of the child. -/
structure WorkingLabelRead (S : ControlledHistoryFamily D R₀)
    (p : Fin m) (ell : Space m) (c : ℝ) (hp : p.val + 1 < m)
    (lead θ weight power decay : ℝ) where
  head : ℕ
  parent : TerminalWorkingPrefix D p ell
  donor : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c)
  upgrade : WorkingChildUpgrade parent c
  advance : ℝ
  donorAdvance : ℝ
  parentPath : CofinalRoomAdvance S parent.source head advance
  donorPath : CofinalRoomAdvance S donor.source head donorAdvance
  contour : ∀ q, (upgrade.upgrade q).contourHistory = donor.source.history q
  band : ∀ q, p < (upgrade.upgrade q).contourLevel
  past : advance + max upgrade.lead (clockValue upgrade.far) ≤ lead
  angle : θ ≤ upgrade.epsilon / 2
  side : ∀ q, (upgrade.upgrade q).selected.geometry.sideWeight + 3 ≤ weight
  sidePower : ∀ q, power ≤ (upgrade.upgrade q).selected.geometry.sidePower
  precision : decay ≤ upgrade.precision

/-- The selected parent and donor tails retain their original
calibration, the donor side bounds and the numerical lead. -/
theorem WorkingLabelRead.of_selected_tails
    {S : ControlledHistoryFamily D R₀} {c : ℝ} {hp : p.val + 1 < m} {lead θ weight power decay : ℝ}
    {P Q : TerminalWorkingPrefix D p ell} (U : WorkingChildUpgrade Q c)
    {P' T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c)}
    {head N M : ℕ} {advance delay : ℝ}
    (started : CofinalRoomAdvance S P.source head advance)
    (continued : CofinalRoomAdvance P.source P'.source N delay)
    (parentTail : WorkingPrefixTail P Q (M + N)) (donorTail : WorkingPrefixTail P' T M)
    (donor : ∀ q, (U.upgrade q).contourHistory = T.source.history q ∧
      (U.upgrade q).contourLevel = ⟨p.val + 1, hp⟩ ∧
      (U.upgrade q).selected.geometry.sideWeight = (P'.source.family.test (q + M)).geometry.sideWeight ∧
      (U.upgrade q).selected.geometry.sidePower = (P'.source.family.test (q + M)).geometry.sidePower)
    (past : advance + max U.lead (clockValue U.far) ≤ lead)
    (angle : θ ≤ U.epsilon / 2)
    (side : ∀ q, (P'.source.family.test q).geometry.sideWeight + 3 ≤ weight)
    (sidePower : ∀ q, power ≤ (P'.source.family.test q).geometry.sidePower)
    (precision : decay ≤ U.precision) :
    Nonempty (WorkingLabelRead S p ell c hp lead θ weight power decay) := by
  obtain ⟨parent, child⟩ := started.working_parent_and_child continued parentTail donorTail
  refine ⟨⟨M + N + head, Q, T, U, advance, advance + delay, parent, child, fun q => (donor q).1,
    fun q => ?_, past, angle, fun q => ?_, fun q => ?_, precision⟩⟩
  · rw [(donor q).2.1]
    exact Fin.lt_def.mpr (Nat.lt_succ_self _)
  · rw [(donor q).2.2.1]
    exact side (q + M)
  · rw [(donor q).2.2.2]
    exact sidePower (q + M)

#print axioms WorkingLabelRead.of_selected_tails

end Hilbert16.CleanRoom.Cleanup

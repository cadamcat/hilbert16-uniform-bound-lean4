import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
/-! # Reading the negative coefficient of a selected donor

The seed, parent and donor have the same path and marks on a cofinal
tail. The two advances add to the numerical lead of the read.
Source: 03-separation.tex:1053–1115,1211–1287,1335–1427.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Hilbert16.Blueprint Hilbert16.Separation JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {ell : Space m}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

/-- A donor at prescribed numbers gives the marked label read after the
original advance to its parent. The seed can come from any fitted family. -/
theorem selectedWorkingLabelRead_of_donor_onSeed
    (c : ℝ) (hp : p.val + 1 < m) (R₀ R : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (clock side power parentJoin : ℝ) (eps : Fin m → ℝ)
    (advance shift cut weight precision angle : ℝ)
    (step : ∀ P₀ : TerminalWorkingPrefix D p ell,
      WindowWorkingPrefixWithCharges V near growth O R clock side power parentJoin eps P₀ →
        ∃ (N M : ℕ) (Q : TerminalWorkingPrefix D p ell)
          (donor T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
          (U : WorkingChildUpgrade Q c),
          WorkingPrefixTail P₀ Q (M + N) ∧ WorkingPrefixTail donor T M ∧
          precision ≤ U.precision ∧ angle ≤ U.epsilon ∧ max (clockValue U.far) U.lead ≤ cut ∧
          CofinalRoomAdvance P₀.source donor.source N shift ∧
          ∀ i, (U.upgrade i).contourHistory = T.source.history i ∧ p < (U.upgrade i).contourLevel ∧
            (U.upgrade i).selected.geometry.sideWeight = weight ∧ power ≤ (U.upgrade i).selected.geometry.sidePower) :
    {S : ControlledHistoryFamily D R₀} →
    (∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell),
      WindowWorkingPrefixWithCharges V near growth O R clock side power parentJoin eps Q ∧
        CofinalRoomAdvance S Q.source N advance) →
    Nonempty (WorkingLabelRead S p ell c hp (advance + cut) (angle / 2) (weight + 3) power precision) := by
  intro S enter
  obtain ⟨head, P₀, hP₀, reached⟩ := enter
  obtain ⟨N, M, Q, donor, T, U, parentTail, donorTail, rate, contourAngle, lead, moved, geometry⟩ := step P₀ hP₀
  obtain ⟨parent, child⟩ := reached.working_parent_and_child moved parentTail donorTail
  refine ⟨⟨M + N + head, Q, T, U, advance, advance + shift, parent, child,
    fun i => (geometry i).1, fun i => (geometry i).2.1, ?_, ?_, ?_, fun i => (geometry i).2.2.2, rate⟩⟩
  · simpa only [max_comm] using add_le_add le_rfl lead
  · exact div_le_div_of_nonneg_right contourAngle (by norm_num)
  · intro i
    rw [(geometry i).2.2.1]

/-- A donor at prescribed numbers gives the marked label read after the
original advance to its parent. The seed can come from any fitted family. -/
theorem selectedWorkingLabelRead_of_donor
    (c : ℝ) (hp : p.val + 1 < m) (R₀ R : PacketRequest m n k b) (O : OrdinaryRoom n b)
    (clock side power parentJoin : ℝ) (eps : Fin m → ℝ)
    (advance shift cut weight precision angle : ℝ)
    (step : ∀ P₀ : TerminalWorkingPrefix D p ell,
      WindowWorkingPrefixWithCharges V near growth O R clock side power parentJoin eps P₀ →
        ∃ (N M : ℕ) (Q : TerminalWorkingPrefix D p ell)
          (donor T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p c))
          (U : WorkingChildUpgrade Q c),
          WorkingPrefixTail P₀ Q (M + N) ∧ WorkingPrefixTail donor T M ∧
          precision ≤ U.precision ∧ angle ≤ U.epsilon ∧ max (clockValue U.far) U.lead ≤ cut ∧
          CofinalRoomAdvance P₀.source donor.source N shift ∧
          ∀ i, (U.upgrade i).contourHistory = T.source.history i ∧ p < (U.upgrade i).contourLevel ∧
            (U.upgrade i).selected.geometry.sideWeight = weight ∧ power ≤ (U.upgrade i).selected.geometry.sidePower) :
    ∀ Seed : ControlledHistoryFamily D R₀ → Prop,
      (∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell),
          WindowWorkingPrefixWithCharges V near growth O R clock side power parentJoin eps Q ∧
          CofinalRoomAdvance S Q.source N advance) →
      ∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
        Nonempty (WorkingLabelRead S p ell c hp (advance + cut) (angle / 2) (weight + 3) power precision) := by
  intro Seed enter S cert hSeed
  exact selectedWorkingLabelRead_of_donor_onSeed c hp R₀ R O clock side power parentJoin eps
    advance shift cut weight precision angle step (enter S cert hSeed)

#print axioms selectedWorkingLabelRead_of_donor_onSeed
#print axioms selectedWorkingLabelRead_of_donor

end Hilbert16.CleanRoom.Cleanup

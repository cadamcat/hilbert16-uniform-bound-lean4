import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.FinitePreparedLeavesCut
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PreparedLeafCut
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.Separation.SuccessorFamilies
/-! # Finite terminal placement after selecting the common radius -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {hm : 0 < m}

private abbrev Word (d : ℕ) := List (ComplexDerivativeSlot d)
private abbrev Leaf (d m : ℕ) := Word d × Space m × ℝ

/-- At the selected companion answers the finite terminal leaves all
start below one lead. The same companion histories follow the
sampled root and carry the placements. -/
abbrev ChosenCompanionLeavesAtWorkingCut (Dc : DerivativeChain C hm)
    {R : PacketRequest m n k b} (admits : ControlledHistoryFamily D R → Prop) {L : ℕ}
    (leaves : Set (Leaf (n + k) m)) (length : ∀ x ∈ leaves, x.1.length ≤ L) (radius : ℝ) : Prop :=
  ∀ (P : ∀ w : Word (n + k), w.length ≤ L → PreparedTerminalSuccessors (Dc.data w))
    (a : ∀ w hw, (P w hw).Answer),
    (∀ x (hx : x ∈ leaves), ((P x.1 (length x hx)).request (a x.1 (length x hx))).retainedJoins = ∅) →
    (∀ x (hx : x ∈ leaves), ((P x.1 (length x hx)).request (a x.1 (length x hx))).ordinary.larger ⊆
      Metric.closedBall (complexify b) radius) →
    (∀ (T : ControlledHistoryFamily D R), admits T → ClockValuesAtMost T.family.threshold 0 →
      ∀ w hw, ∃ U : ControlledHistoryFamily (Dc.data w) ((P w hw).request (a w hw)),
        (P w hw).admits (a w hw) U ∧ FamilyFollows U T ∧ ClockValuesAtMost U.family.threshold 0) →
    ∃ lag : ℝ, 0 ≤ lag ∧
      ∀ (T : ControlledHistoryFamily D R), admits T → ClockValuesAtMost T.family.threshold 0 →
        ∃ U : ∀ w hw, ControlledHistoryFamily (Dc.data w) ((P w hw).request (a w hw)),
          (∀ w hw, FamilyFollows (U w hw) T) ∧
          ∀ x (hx : x ∈ leaves), TerminalLeafPlacementAtWorkingCut (U x.1 (length x hx)) x.2.1 lag

/-- The terminal domain radius is chosen before the word answers. The
lead can then depend on the selected answers, but precedes the sampled
family. Source: `03-separation.tex:91–112,142–147,1211–1299,1335–1392`;
`04-calculus.tex:42–77,494–605,695–817`. -/
private theorem finiteChosenCompanionLeaves_of_placement (Dc : DerivativeChain C hm) {L : ℕ}
    (leaves : Set (Leaf (n + k) m)) (finite : leaves.Finite) (length : ∀ x ∈ leaves, x.1.length ≤ L)
    (placed : ∀ x ∈ leaves, ∃ radius : ℝ, 0 < radius ∧
      ∀ (P : PreparedTerminalSuccessors (Dc.data x.1)) (a : P.Answer), (P.request a).retainedJoins = ∅ →
        (P.request a).ordinary.larger ⊆ Metric.closedBall (complexify b) radius →
        ∃ lead : ℝ, 0 ≤ lead ∧ ∀ (U : ControlledHistoryFamily (Dc.data x.1) (P.request a)),
          P.admits a U → ClockValuesAtMost U.family.threshold 0 →
          TerminalLeafPlacementAtWorkingCut U x.2.1 lead) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ {R : PacketRequest m n k b} (admits : ControlledHistoryFamily D R → Prop),
      ChosenCompanionLeavesAtWorkingCut Dc admits leaves length radius := by
  classical
  choose radius positive read using placed
  obtain ⟨r, hr, lower⟩ := exists_pos_le_on finite (fun x => if hx : x ∈ leaves then radius x hx else 1)
    (fun x hx => by rw [dif_pos hx]; exact positive x hx)
  refine ⟨r, hr, fun {_R} admits P a joins fits companions => ?_⟩
  have radius_le (x : Leaf (n + k) m) (hx : x ∈ leaves) : r ≤ radius x hx := by
    have le := lower x hx
    rwa [dif_pos hx] at le
  have placement (x : Leaf (n + k) m) (hx : x ∈ leaves) :=
    read x hx (P x.1 (length x hx)) (a x.1 (length x hx)) (joins x hx)
      ((fits x hx).trans (Metric.closedBall_subset_closedBall (radius_le x hx)))
  choose lead lead_nonneg atLeaf using placement
  obtain ⟨upper, bounds⟩ := (finite.image (fun x => if hx : x ∈ leaves then lead x hx else 0)).bddAbove
  refine ⟨max 0 upper, le_max_left _ _, fun T held clock => ?_⟩
  choose U admitted follows wordClock using companions T held clock
  refine ⟨U, follows, fun x hx => ?_⟩
  have le : lead x hx ≤ upper := by
    have h := bounds (Set.mem_image_of_mem (fun x => if hx : x ∈ leaves then lead x hx else 0) hx)
    rwa [dif_pos hx] at h
  exact (atLeaf x hx (U x.1 (length x hx)) (admitted x.1 (length x hx))
    (wordClock x.1 (length x hx))).mono (le.trans (le_max_right _ _))

#print axioms finiteChosenCompanionLeaves_of_placement

/-- Apply finite placement to the actual derivative packets and their
selected terminal services. -/
theorem PreparedTerminalSuccessors.finiteLeavesOnChosenCompanions (Dc : DerivativeChain C hm) {L : ℕ}
    (leaves : Set (Leaf (n + k) m)) (finite : leaves.Finite) (length : ∀ x ∈ leaves, x.1.length ≤ L)
    (zero : ∀ x ∈ leaves, ∀ (p : Fin m) (s : ℝ), s < x.2.1 p →
      ZeroSubtree (Dc.packet x.1).tree (PacketLabel.child p (prefixCoefficients x.2.1 p) s)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ {R : PacketRequest m n k b} (admits : ControlledHistoryFamily D R → Prop),
      ChosenCompanionLeavesAtWorkingCut Dc admits leaves length radius :=
  finiteChosenCompanionLeaves_of_placement Dc leaves finite length fun x hx =>
    PreparedTerminalSuccessors.placedLeafAtWorkingCut (D := Dc.data x.1) x.2.1 (zero x hx)

#print axioms PreparedTerminalSuccessors.finiteLeavesOnChosenCompanions

end Hilbert16.CleanRoom.JointGrowth

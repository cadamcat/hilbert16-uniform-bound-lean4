import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChildDemandAtContours
import Hilbert16.CleanRoom.Calculus.AngularIsolationWithRemainder
import Hilbert16.CleanRoom.Calculus.AngularPreparedSplitChild
import Hilbert16.CleanRoom.Calculus.AngularSelectedCollarRemainder
import Hilbert16.CleanRoom.Calculus.AngularSelectedEarlierFold
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixRate
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The selected schedule at a prepared successor seam

Reindex the earlier upgrades along the actual successor. Their prescribed
angles and rates continue to control the earlier terms there.
Source: 03-separation.tex:1053–1115,1335–1427; 04-calculus.tex:504–534.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}
  {p : Fin m} {ell : Space m}

/-- The selected earlier donors on the current family pay their
entries in the prescribed numerical schedule. -/
def SelectedEarlierReady (keys : Finset ℝ) (numbers : ℝ → EarlierUpgradeNumbers)
    (P : TerminalWorkingPrefix D p ell) : Prop :=
  ∃ U : ∀ c ∈ keys, WorkingChildUpgrade P c,
    ∀ c (hc : c ∈ keys), (numbers c).PaysWorking (U c hc)

/-- The actual successor reads the selected earlier donors on its cofinal
parent. All other small-gap terms are paid at their earlier band. -/
def PreparedSuccessorCollarControlAtContours (R Q : PacketRequest m n k b) (p : Fin m)
    (ell : Space m) (a : ℝ) (hp : p.val + 1 < m) (ε δ κ earlier lead : ℝ)
    (parentReady : TerminalWorkingPrefix D p ell → Prop) : Prop :=
  ∀ (P₀ : TerminalWorkingPrefix D p ell), P₀.request = R → parentReady P₀ → P₀.source.Exact →
    ∀ (N : ℕ) {W : PacketRequest m n k b} (S : ControlledHistoryFamily D W) {shift : ℝ},
      W.backstep + lead ≤ shift →
      (P₀.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)).Successor shift S →
      D.uniform_forward_anchors.certified P₀.request
        (P₀.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)) →
      ExpressionsKept P₀.source.family S.family →
      ClockValuesAtMost S.bounds.threshold 0 → ClockValuesAtMost S.family.threshold 0 →
      S.Exact → D.uniform_forward_anchors.certified W S → Q.RefinesExceptAngles W →
      (∀ i, (S.family.test i).geometry.epsilon p ≤ ε) →
      WindowTrackedFamily V near growth S.family S.evaluation →
      WorkingCutNewJoinError S p ell a hp δ κ (max (max 0 0) earlier)

/-- The measured remainder at the selected later contour. The paid
request supplies its labels, terms and orders. -/
private theorem selectedEarlierRemainder_atNamedContours
    (R : PacketRequest m n k b) (a : ℝ) (hp : p.val + 1 < m) (keys : Finset ℝ)
    (earlier : ∀ c ∈ keys, c < a) (numbers : ℝ → EarlierUpgradeNumbers)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (ε δ κ bound lead : ℝ) (δ0 : 0 < δ) (κ0 : 0 < κ)
    (schedule : ∀ c ∈ keys, 2 * ε ≤ (numbers c).angle ∧ 4 * (a - c) * ε ≤ (numbers c).precision ∧
      κ ≤ (5 / 8) * (numbers c).precision ∧ (numbers c).clock ≤ bound ∧ (numbers c).clock ≤ lead)
    (P₀ : TerminalWorkingPrefix D p ell) (req : P₀.request = R)
    (ready : SelectedEarlierReady keys numbers P₀) (exact₀ : P₀.source.Exact)
    (N : ℕ) {W : PacketRequest m n k b} (S : ControlledHistoryFamily D W) {shift : ℝ}
    (past : W.backstep + lead ≤ shift)
    (successor : (P₀.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)).Successor shift S)
    (certifiedTail : D.uniform_forward_anchors.certified P₀.request
      (P₀.source.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)))
    (expressions : ExpressionsKept P₀.source.family S.family)
    (boundsClock : ClockValuesAtMost S.bounds.threshold 0) (ownClock : ClockValuesAtMost S.family.threshold 0)
    (refines : (childRequestAtNamed C R p ell a requestAngle requestAnglePos).RefinesExceptAngles W)
    (small : ∀ i, (S.family.test i).geometry.epsilon p ≤ ε)
    (unnamed : UnnamedLaterTermsVanish S p ell a δ)
    (other : OtherCollarTerms S p ell a δ κ keys) :
    WorkingCutNewJoinError S p ell a hp δ κ (max (max 0 0) bound) := by
  obtain ⟨parent, reqEq, reindexed, control, bounds, _, _⟩ :=
    P₀.exists_on_cofinal_withJoinRate exact₀ (fun i => i + N) (tendsto_add_atTop_nat N) certifiedTail
  have tail : WorkingPrefixTail P₀ parent N := ⟨reqEq, reindexed, control, bounds⟩
  obtain ⟨U, hU⟩ := ready
  choose lower precision angle far lag using fun c hc => tail.upgrade (U c hc)
  have paid (c : ℝ) (hc : c ∈ keys) : (numbers c).PaysWorking (lower c hc) := by
    simpa only [EarlierUpgradeNumbers.PaysWorking, precision c hc, angle c hc, far c hc, lag c hc]
      using hU c hc
  have parentReq : parent.request = R := reqEq.trans req
  have forward : parent.source.Successor shift S := by
    rcases parent with ⟨J, T, coupling, window, cert⟩
    dsimp only at reqEq reindexed ⊢
    subst J
    rw [eq_of_heq reindexed]
    exact successor
  have retained : ExpressionsKept parent.source.family S.family := by
    rcases parent with ⟨J, T, coupling, window, cert⟩
    dsimp only at reqEq reindexed ⊢
    subst J
    rw [eq_of_heq reindexed]
    exact expressions
  have child : (childRequestAtNamed C parent.request p ell a requestAngle requestAnglePos).RefinesExceptAngles W := parentReq ▸ refines
  have fits (c : ℝ) (hc : c ∈ keys) : 2 * ε ≤ (lower c hc).epsilon ∧
      4 * (a - c) * ε ≤ (lower c hc).precision :=
    ⟨(schedule c hc).1.trans (paid c hc).2.1, (schedule c hc).2.1.trans (paid c hc).1⟩
  have advance (c : ℝ) (hc : c ∈ keys) : W.backstep + (lower c hc).lead ≤ shift :=
    (add_le_add le_rfl ((le_max_right _ _).trans ((paid c hc).2.2.trans (schedule c hc).2.2.2.2))).trans past
  have kappa (c : ℝ) (hc : c ∈ keys) : κ ≤ (5 / 8) * (lower c hc).precision :=
    (schedule c hc).2.2.1.trans (mul_le_mul_of_nonneg_left (paid c hc).1 (by norm_num))
  have clocks (c : ℝ) (hc : c ∈ keys) : ClockValuesAtMost (lower c hc).far bound :=
    fun d hd expr => (le_clockValue hd expr).trans
      ((le_max_left _ _).trans ((paid c hc).2.2.trans (schedule c hc).2.2.2.1))
  exact new_join_error_atNamedContours_of_selectedAndOther parent a hp keys earlier lower S requestAnglePos child
    forward retained ε δ κ bound δ0 κ0 ((S.geometry.epsilon_fixed 0 p).symm.le.trans (small 0))
    fits advance kappa clocks boundsClock ownClock unnamed other

/-- Read the measured seam with the earlier donors at the prescribed angles. -/
theorem preparedSuccessorCollarControl_atDemand
    (R : PacketRequest m n k b) (a : ℝ) (hp : p.val + 1 < m) (keys : Finset ℝ)
    (earlier : ∀ c ∈ keys, c < a) (numbers : ℝ → EarlierUpgradeNumbers)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (ε δ κ bound lead : ℝ) (δ0 : 0 < δ) (κ0 : 0 < κ)
    (schedule : ∀ c ∈ keys, 2 * ε ≤ (numbers c).angle ∧ 4 * (a - c) * ε ≤ (numbers c).precision ∧
      κ ≤ (5 / 8) * (numbers c).precision ∧ (numbers c).clock ≤ bound ∧ (numbers c).clock ≤ lead)
    (demand : PacketRequest m n k b)
    (named : ∀ {W}, demand.RefinesExceptAngles W →
      (childRequestAtNamed C R p ell a requestAngle requestAnglePos).RefinesExceptAngles W)
    (other : ∀ {W : PacketRequest m n k b}, demand.RefinesExceptAngles W →
      ∀ (S : ControlledHistoryFamily D W), S.Exact → D.uniform_forward_anchors.certified W S →
      (∀ i, (S.family.test i).geometry.epsilon p ≤ ε) →
      WindowTrackedFamily V near growth S.family S.evaluation →
        UnnamedLaterTermsVanish S p ell a δ ∧ OtherCollarTerms S p ell a δ κ keys) :
    PreparedSuccessorCollarControlAtContours (V := V) (near := near) (growth := growth)
      R demand p ell a hp ε δ κ bound lead
      (SelectedEarlierReady keys numbers : TerminalWorkingPrefix D p ell → Prop) := by
  intro P₀ req ready exact₀ N W S shift past successor certifiedTail expressions boundsClock ownClock exact' certified
    refines small tracked
  obtain ⟨unnamed, remainder⟩ := other refines S exact' certified small tracked
  exact selectedEarlierRemainder_atNamedContours R a hp keys earlier numbers requestAnglePos ε δ κ bound lead δ0 κ0 schedule
    P₀ req ready exact₀ N S past successor certifiedTail expressions boundsClock ownClock (named refines) small
    unnamed remainder

/-- Read the measured seam when only the named child request is needed. -/
theorem preparedSuccessorCollarControl_atNamedContours
    (R : PacketRequest m n k b) (a : ℝ) (hp : p.val + 1 < m) (keys : Finset ℝ)
    (earlier : ∀ c ∈ keys, c < a) (numbers : ℝ → EarlierUpgradeNumbers)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (ε δ κ bound lead : ℝ) (δ0 : 0 < δ) (κ0 : 0 < κ)
    (schedule : ∀ c ∈ keys, 2 * ε ≤ (numbers c).angle ∧ 4 * (a - c) * ε ≤ (numbers c).precision ∧
      κ ≤ (5 / 8) * (numbers c).precision ∧ (numbers c).clock ≤ bound ∧ (numbers c).clock ≤ lead)
    (other : ∀ {W : PacketRequest m n k b}, (childRequestAtNamed C R p ell a requestAngle requestAnglePos).RefinesExceptAngles W →
      ∀ (S : ControlledHistoryFamily D W), S.Exact → D.uniform_forward_anchors.certified W S →
      (∀ i, (S.family.test i).geometry.epsilon p ≤ ε) →
      WindowTrackedFamily V near growth S.family S.evaluation →
        UnnamedLaterTermsVanish S p ell a δ ∧ OtherCollarTerms S p ell a δ κ keys) :
    PreparedSuccessorCollarControlAtContours (V := V) (near := near) (growth := growth)
      R (childRequestAtNamed C R p ell a requestAngle requestAnglePos) p ell a hp ε δ κ bound lead
      (SelectedEarlierReady keys numbers : TerminalWorkingPrefix D p ell → Prop) :=
  preparedSuccessorCollarControl_atDemand R a hp keys earlier numbers requestAnglePos ε δ κ bound lead
    δ0 κ0 schedule _ id other

/-- Read the measured seam with the earlier donors at the prescribed angles. -/
theorem preparedSuccessorCollarControl_atContours
    (R : PacketRequest m n k b) (a : ℝ) (hp : p.val + 1 < m) (keys : Finset ℝ)
    (earlier : ∀ c ∈ keys, c < a) (numbers : ℝ → EarlierUpgradeNumbers)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (ε δ κ bound lead : ℝ) (δ0 : 0 < δ) (κ0 : 0 < κ)
    (schedule : ∀ c ∈ keys, 2 * ε ≤ (numbers c).angle ∧ 4 * (a - c) * ε ≤ (numbers c).precision ∧
      κ ≤ (5 / 8) * (numbers c).precision ∧ (numbers c).clock ≤ bound ∧ (numbers c).clock ≤ lead)
    (other : ∀ {W : PacketRequest m n k b}, (childRequestAt C R p ell a requestAngle requestAnglePos).RefinesExceptAngles W →
      ∀ (S : ControlledHistoryFamily D W), S.Exact → D.uniform_forward_anchors.certified W S →
      (∀ i, (S.family.test i).geometry.epsilon p ≤ ε) →
      WindowTrackedFamily V near growth S.family S.evaluation → OtherCollarTerms S p ell a δ κ keys) :
    PreparedSuccessorCollarControlAtContours (V := V) (near := near) (growth := growth)
      R (childRequestAt C R p ell a requestAngle requestAnglePos) p ell a hp ε δ κ bound lead
      (SelectedEarlierReady keys numbers : TerminalWorkingPrefix D p ell → Prop) := by
  intro P₀ req ready exact₀ N W S shift past successor certifiedTail expressions boundsClock ownClock exact' certified
    refines small tracked
  exact selectedEarlierRemainder_atNamedContours R a hp keys earlier numbers requestAnglePos ε δ κ bound lead δ0 κ0 schedule
    P₀ req ready exact₀ N S past successor certifiedTail expressions boundsClock ownClock
    (childRequestAtNamed_refinesExceptAngles refines) small
    (unnamedLaterTermsVanish_of_fullChild S p ell a δ δ0 refines)
    (other refines S exact' certified small tracked)

/-- The selected earlier donors and the remaining collar terms pay the fresh seam. -/
theorem preparedSuccessorCollarControl_of_selectedAndOther
    (R : PacketRequest m n k b) (a : ℝ) (hp : p.val + 1 < m) (keys : Finset ℝ)
    (earlier : ∀ c ∈ keys, c < a) (numbers : ℝ → EarlierUpgradeNumbers)
    {requestAngle : ℝ} (requestAnglePos : 0 < requestAngle)
    (ε δ κ bound lead : ℝ) (δ0 : 0 < δ) (κ0 : 0 < κ)
    (schedule : ∀ c ∈ keys, 2 * ε ≤ (numbers c).angle ∧ 4 * (a - c) * ε ≤ (numbers c).precision ∧
      κ ≤ (5 / 8) * (numbers c).precision ∧ (numbers c).clock ≤ bound ∧ (numbers c).clock ≤ lead)
    (other : ∀ {W : PacketRequest m n k b} (S : ControlledHistoryFamily D W),
      S.Exact → D.uniform_forward_anchors.certified W S → (childRequestAt C R p ell a requestAngle requestAnglePos).Refines W →
      (∀ i, (S.family.test i).geometry.epsilon p ≤ ε) →
      WindowTrackedFamily V near growth S.family S.evaluation → OtherCollarTerms S p ell a δ κ keys) :
    PreparedSuccessorCollarControl (V := V) (near := near) (growth := growth)
      R (childRequestAt C R p ell a requestAngle requestAnglePos) p ell a hp ε δ κ bound lead
      (SelectedEarlierReady keys numbers : TerminalWorkingPrefix D p ell → Prop) := by
  intro P₀ req ready exact₀ N W S shift past successor certifiedTail expressions boundsClock ownClock exact' certified
    refines small tracked
  exact selectedEarlierRemainder_atNamedContours R a hp keys earlier numbers requestAnglePos ε δ κ bound lead δ0 κ0 schedule
    P₀ req ready exact₀ N S past successor certifiedTail expressions boundsClock ownClock
    (childRequestAtNamed_refinesExceptAngles refines.exceptAngles) small
    (unnamedLaterTermsVanish_of_fullChild S p ell a δ δ0 refines.exceptAngles)
    (other S exact' certified refines small tracked)

#print axioms preparedSuccessorCollarControl_atDemand
#print axioms preparedSuccessorCollarControl_atNamedContours
#print axioms preparedSuccessorCollarControl_atContours
#print axioms preparedSuccessorCollarControl_of_selectedAndOther

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

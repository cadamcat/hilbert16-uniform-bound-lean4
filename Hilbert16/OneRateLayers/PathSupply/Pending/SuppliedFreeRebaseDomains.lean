import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.OneRateLayers.PathSupply.FreeRuleStateData
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeExactGrowth
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeGrowthAt
/-! # Rebase with retained angular domains on the selected chart availability -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.ChartDispersal

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

open private exactMember_chartRooms from
  Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeGrowthAt

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/-- Continue on the exact planned request and retain coverage, chart rooms,
domain inclusion and angular margins on the same family.
Source: 03-separation.tex:91–112,413–433; 04-calculus.tex:46–77. -/
theorem suppliedFreeState_rebaseAtPlanWithMargins (X : ChartDispersal A word array E)
    (V : PacketAvailability X.core X.plan)
    (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    (hall : ∀ s, PlannedFreeStateWithRooms X s → ∃ h, V.state h = s)
    (R : PacketRequest m n k b) (S : SelectedHistoryFamily V 2 R)
    (hS : SuppliedFreeCertified X R S)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ i sign (j : Fin m) z, z ∈ ((S.family.test i).geometry.room sign j).domain →
      (S.family.test i).ordinary.value z ∈ R'.ordinary.larger)
    (hfit : OrdinaryRoomFits X.core (R.withRoom R'.ordinary) R') :
    let W := (X.plan R').working
    LaterRequestExtension R W ∧ OrdinaryRoomFits X.core (R.withRoom R'.ordinary) W ∧
      W.retainedJoins = R'.retainedJoins ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ W.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V 2 W,
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ SuppliedFreeCertified X W S' ∧
        S'.GrowthAt R' X.growthBound ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain) ∧
        (∀ i, (S'.family.test i).geometry.sidePower = (S.family.test i).geometry.sidePower) ∧
        S'.family.Covers (X.plan R').comparisons ∧
        (∀ i, ChartTestRooms E (S'.family.test i)) ∧ FamilyRebaseMargins S S' := by
  obtain ⟨⟨_, R₀, hR₀⟩, _⟩ := hV (S.history 0)
  have hR : R = (X.plan R₀).working := (S.request 0).symm.trans hR₀
  subst R
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsub, -⟩ := hext.1
  obtain ⟨σ, hσ0, hσb, hfam⟩ :=
    suppliedFree_continueFamily_with_margins X V hV hall S R' hext hval
      (X.plan_keeps R₀ R' hext hsub hfit) hS.2
  refine ⟨X.plan_later _ R' hext, X.plan_fits R₀ R' hext hsub hfit, X.plan_joins R',
    σ, hσ0, hσb, fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hstarts, hdomains, hpowers, margins⟩ := hfam shift hs
  refine ⟨S', hex, hfl, hsucc, hkept, hclock, hphase,
    ⟨suppliedFreeState_exactGrowth X V hV S' hex, hstarts⟩,
    suppliedFreeState_exactGrowthAt X V hV S' hex R' (X.plan R').refines, hdomains, hpowers,
    ?_, exactMember_chartRooms X V hV S' hex, margins⟩
  intro e he
  rw [X.plan_comparisons R'] at he
  cases he

/-- Continue on the exact planned request and retain coverage, chart rooms,
domain inclusion and side power on the same family.
Source: 03-separation.tex:91–112,413–433; 04-calculus.tex:46–77. -/
theorem suppliedFreeState_rebaseAtPlan (X : ChartDispersal A word array E)
    (V : PacketAvailability X.core X.plan)
    (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    (hall : ∀ s, PlannedFreeStateWithRooms X s → ∃ h, V.state h = s)
    (R : PacketRequest m n k b) (S : SelectedHistoryFamily V 2 R)
    (hS : SuppliedFreeCertified X R S)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ i sign (j : Fin m) z, z ∈ ((S.family.test i).geometry.room sign j).domain →
      (S.family.test i).ordinary.value z ∈ R'.ordinary.larger)
    (hfit : OrdinaryRoomFits X.core (R.withRoom R'.ordinary) R') :
    let W := (X.plan R').working
    LaterRequestExtension R W ∧ OrdinaryRoomFits X.core (R.withRoom R'.ordinary) W ∧
      W.retainedJoins = R'.retainedJoins ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ W.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V 2 W,
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ SuppliedFreeCertified X W S' ∧
        S'.GrowthAt R' X.growthBound ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain) ∧
        (∀ i, (S'.family.test i).geometry.sidePower = (S.family.test i).geometry.sidePower) ∧
        S'.family.Covers (X.plan R').comparisons ∧
        (∀ i, ChartTestRooms E (S'.family.test i)) := by
  obtain ⟨later, fit, joins, minShift, nonneg, backstep, families⟩ :=
    suppliedFreeState_rebaseAtPlanWithMargins X V hV hall R S hS R' hext hval hfit
  refine ⟨later, fit, joins, minShift, nonneg, backstep, fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hcert, hgrowth, hdomains, hpowers,
    covers, rooms, _⟩ := families shift hs
  exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hcert, hgrowth, hdomains, hpowers,
    covers, rooms⟩

/-- The certified rebase retains domain inclusion and side power on the
same continued family.
Source: 03-separation.tex:91–112,413–433; 04-calculus.tex:46–77. -/
theorem suppliedFreeState_rebaseWithSidePower (X : ChartDispersal A word array E)
    (V : PacketAvailability X.core X.plan)
    (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    (hall : ∀ s, PlannedFreeStateWithRooms X s → ∃ h, V.state h = s)
    (R : PacketRequest m n k b) (S : SelectedHistoryFamily V 2 R)
    (hS : SuppliedFreeCertified X R S)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ i sign (j : Fin m) z, z ∈ ((S.family.test i).geometry.room sign j).domain →
      (S.family.test i).ordinary.value z ∈ R'.ordinary.larger)
    (hfit : OrdinaryRoomFits X.core (R.withRoom R'.ordinary) R') :
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧
      OrdinaryRoomFits X.core (R.withRoom R'.ordinary) R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V 2 R'',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ SuppliedFreeCertified X R'' S' ∧
        S'.GrowthAt R' X.growthBound ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain) ∧
        (∀ i, (S'.family.test i).geometry.sidePower = (S.family.test i).geometry.sidePower) := by
  obtain ⟨later', fit', joins, minShift, nonneg, backstep, families⟩ :=
    suppliedFreeState_rebaseAtPlan X V hV hall R S hS R' hext hval hfit
  refine ⟨(X.plan R').working, (X.plan R').refines, later', fit', joins, (X.plan R').collar_window,
    minShift, nonneg, backstep, fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hcert, hgrowth, hdomains, hpowers, _, _⟩ :=
    families shift hs
  exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hcert, hgrowth, hdomains, hpowers⟩

/-- The continued family's same-band angular domains lie inside the
original domains. Source: 03-separation.tex:91–112,413–433; 04-calculus.tex:46–77. -/
theorem suppliedFreeState_rebaseWithDomains (X : ChartDispersal A word array E)
    (V : PacketAvailability X.core X.plan)
    (hV : ∀ h, PlannedFreeStateWithRooms X (V.state h))
    (hall : ∀ s, PlannedFreeStateWithRooms X s → ∃ h, V.state h = s)
    (R : PacketRequest m n k b) (S : SelectedHistoryFamily V 2 R)
    (hS : SuppliedFreeCertified X R S)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ i sign (j : Fin m) z, z ∈ ((S.family.test i).geometry.room sign j).domain →
      (S.family.test i).ordinary.value z ∈ R'.ordinary.larger)
    (hfit : OrdinaryRoomFits X.core (R.withRoom R'.ordinary) R') :
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧
      OrdinaryRoomFits X.core (R.withRoom R'.ordinary) R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V 2 R'',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ SuppliedFreeCertified X R'' S' ∧
        S'.GrowthAt R' X.growthBound ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain) := by
  obtain ⟨R'', href, hext', hfit', hjoins, hwindow, σ, hσ, hback, families⟩ :=
    suppliedFreeState_rebaseWithSidePower X V hV hall R S hS R' hext hval hfit
  refine ⟨R'', href, hext', hfit', hjoins, hwindow, σ, hσ, hback, fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hcert, hgrowth, hdomains, _⟩ :=
    families shift hs
  exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hcert, hgrowth, hdomains⟩

end Hilbert16.OneRateLayers.ChartDispersal

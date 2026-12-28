import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InterpolantRates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.EntireFreePath
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.FreeReferencePath
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputRooms
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
/-! # The initial chart path at a selected interpolation column -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.LocalElimination
  Hilbert16.TerminalAtlas Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- An interpolant in the fitted ordinary room gives a chart path on the
entire free domain. Matching its real value and first derivative at the
interpolation column keeps the logarithms and rates there.
Source: `02-flags.tex:288–364,735–773` and `04-calculus.tex:695–712,795–812`. -/
theorem initialSelectedChartPath_at_column
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (R : PacketRequest (m + 1) n k b) {R₀ : PacketRequest (m + 1) n k b}
    {ι : Type} (A : ControlledPacketTests F b R₀ ι) (i : ι) (rooms : ChartTestRooms E (A.test i))
    {Q : OrdinaryInterpolationRequest n b}
    (room : Q.room = ((initialChartRetainedData C (Nat.succ_pos m) E).plan R).working.ordinary)
    {D : OrdinaryInterpolationDatum Q} {c c₀ M : ℝ} (I : LowerJetInterpolant Q D c c₀ M)
    (order : 1 ≤ Q.lowerOrder) (past : (A.test i).workingAnchor - R₀.backstep < D.anchor)
    (datum : ∀ a, a ≤ 1 → D.jet a = (A.test i).ordinary.sourceJet a D.anchor) :
    ∃ P : FreePath F, P.domain = Set.univ ∧ P.start = (A.test i).path.start ∧
      P.anchor = (A.test i).path.anchor ∧ P.freeLog = (A.test i).path.freeLog ∧
      P.uncappedAnchor = (A.test i).path.uncappedAnchor ∧ FollowsFreeRules P ∧
      (∀ l v, P.referenceLog (F.freeNode l) v = (A.test i).path.referenceLog (F.freeNode l) v) ∧
      (∀ u l, (P.referenceBackground u l : ℂ) = E.background (I.test.value u) l) ∧
      ∀ j, (A.test i).path.referenceLog j D.anchor = P.referenceLog j D.anchor ∧
        (A.test i).path.rate j D.anchor = P.rate j D.anchor := by
  let T := A.test i
  have realStrip (u : ℝ) : (u : ℂ) ∈ interpolationStrip Q.width := by
    simpa [interpolationStrip] using Q.width_positive
  have inDomain (u : ℝ) : (u : ℂ) ∈ I.test.domain := I.domain.symm ▸ realStrip u
  have fitted (u : ℝ) : I.test.value (u : ℂ) ∈
      (initialChartFittedPlan C E (Nat.succ_pos m) C.free_open Set.Subset.rfl R).working.ordinary.larger := by
    have inside := I.ordinary_range u (realStrip u)
    rwa [room] at inside
  have inChart (u : ℝ) : I.test.value (u : ℂ) ∈ E.domain :=
    initialChartFittedPlan_chart C E (Nat.succ_pos m) C.free_open Set.Subset.rfl R (fitted u)
  have real (u : ℝ) (j : Fin (m + 1)) : (E.background (I.test.value u) j).im = 0 := by
    have value : I.test.value (u : ℂ) = complexify (I.test.real_reference u) :=
      I.test.real_agreement u (inDomain u)
    have inside : complexify (I.test.real_reference u) ∈
        (initialChartFittedPlan C E (Nat.succ_pos m) C.free_open Set.Subset.rfl R).working.ordinary.larger :=
      value ▸ fitted u
    have ball := initialChartFittedPlan_ordinary C E (Nat.succ_pos m) C.free_open Set.Subset.rfl R
      (I.test.real_reference u) inside
    rw [value, E.real_agreement _ ball, Complex.ofReal_im]
  let entire := entireFreePath T.path (A.free_rules i)
  obtain ⟨P, domain, start, anchor, free, uncapped, _, refs, background⟩ :=
    exists_chartPath_with_global_background E entire I.test.value le_rfl T.path.anchor_after_start
      (fun u => ⟨inChart u, I.test.holomorphic u (inDomain u)⟩) real
  have freeRules := followsFreeRules_of_retained_free_data T.path P free anchor uncapped refs (A.free_rules i)
  refine ⟨P, domain, start, anchor, free, uncapped, freeRules, refs, background, ?_⟩
  have jets (a : ℕ) (ha : a ≤ 1) (j : Fin n) :
      realJet a (fun v => (T.ordinary.real_reference v j : ℂ)) D.anchor =
        realJet a (fun v => (I.test.real_reference v j : ℂ)) D.anchor := by
    rw [I.lower_jets a (ha.trans order) j, datum a ha]
    exact (T.ordinary.sourceJet_complex a D.anchor j).symm
  have oldReal := T.root_ray_of_cut_lt (0 : Fin (m + 1)) rfl true past
  have oldDomain := (T.room_ordinary_range oldReal).1
  have value : T.ordinary.value (D.anchor : ℂ) = I.test.value (D.anchor : ℂ) := by
    rw [T.ordinary.real_agreement D.anchor oldDomain, I.test.real_agreement D.anchor (inDomain _)]
    exact funext fun j => jets 0 (by decide) j
  have oldInChart : T.ordinary.value (D.anchor : ℂ) ∈ E.domain := value.symm ▸ inChart D.anchor
  have reference : (fun v => P.referenceBackground v) =ᶠ[𝓝 D.anchor]
      (fun v j => (E.background (I.test.value (v : ℂ)) j).re) :=
    Filter.Eventually.of_forall fun v => funext fun j => congrArg Complex.re (background v j)
  exact chartInterpolant_referenceLogs_rates_eq_at_sample E A i rooms 0 rfl past I.test
    (inDomain _) oldInChart value (jets 1 le_rfl) P (start.trans_lt (T.path_backstep.trans_lt past))
    free.symm reference

#print axioms initialSelectedChartPath_at_column

/-- The exceptional gap is carried by a free node. The same logarithms,
backgrounds, and real references give a path without such entries at dependent
nodes. Source: `02-flags.tex:288–336,793–805`. -/
def pathWithFreeExceptionalData {m k : ℕ} {F : FlagSignature m k} (P : FreePath F) : FreePath F := by
  classical
  exact { P with
    uncappedAnchor := fun j => if j ∈ Set.range F.freeNode then P.uncappedAnchor j else none
    uncapped_positive := fun j x hx => by
      by_cases free : j ∈ Set.range F.freeNode
      · exact P.uncapped_positive j x (by simpa only [ite_eq_left free] using hx)
      · simp only [ite_eq_right free, reduceCtorEq] at hx }

theorem pathWithFreeExceptionalData_uncapped_free {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (l : Fin k) :
    (pathWithFreeExceptionalData P).uncappedAnchor (F.freeNode l) = P.uncappedAnchor (F.freeNode l) :=
  ite_eq_left ⟨l, rfl⟩

theorem pathWithFreeExceptionalData_uncapped_dependent {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) (hj : j ∉ Set.range F.freeNode) :
    (pathWithFreeExceptionalData P).uncappedAnchor j = none :=
  ite_eq_right hj

/-- The global free formulas read uncapped gaps only at free nodes.
Source: `02-flags.tex:288–336,429–487`. -/
theorem pathWithFreeExceptionalData_follows {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (rules : FollowsFreeRules P) :
    FollowsFreeRules (pathWithFreeExceptionalData P) := by
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  refine ⟨A, q, B, tuning, fun l => ?_⟩
  have freeLog : (pathWithFreeExceptionalData P).freeLog = P.freeLog := rfl
  have anchor : (pathWithFreeExceptionalData P).anchor = P.anchor := rfl
  have scale : (pathWithFreeExceptionalData P).scale = P.scale := rfl
  simpa only [GlobalFreeNodeRule, pathWithFreeExceptionalData_uncapped_free, freeLog, anchor, scale] using rule l

/-- The path of a selected interpolant has the matched real logarithms and
rates, with exceptional data inherited from the original free gaps.
Source: `02-flags.tex:288–364,735–805` and `04-calculus.tex:695–712,795–812`. -/
theorem initialSelectedChartPath_with_free_exceptional_data
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (R : PacketRequest (m + 1) n k b) {R₀ : PacketRequest (m + 1) n k b}
    {ι : Type} (A : ControlledPacketTests F b R₀ ι) (i : ι) (rooms : ChartTestRooms E (A.test i))
    {Q : OrdinaryInterpolationRequest n b}
    (room : Q.room = ((initialChartRetainedData C (Nat.succ_pos m) E).plan R).working.ordinary)
    {D : OrdinaryInterpolationDatum Q} {c c₀ M : ℝ} (I : LowerJetInterpolant Q D c c₀ M)
    (order : 1 ≤ Q.lowerOrder) (past : (A.test i).workingAnchor - R₀.backstep < D.anchor)
    (datum : ∀ a, a ≤ 1 → D.jet a = (A.test i).ordinary.sourceJet a D.anchor) :
    ∃ P : FreePath F, P.domain = Set.univ ∧ P.start = (A.test i).path.start ∧
      P.anchor = (A.test i).path.anchor ∧ P.freeLog = (A.test i).path.freeLog ∧
      (∀ l, P.uncappedAnchor (F.freeNode l) = (A.test i).path.uncappedAnchor (F.freeNode l)) ∧
      (∀ j, j ∉ Set.range F.freeNode → P.uncappedAnchor j = none) ∧ FollowsFreeRules P ∧
      (∀ l, P.referenceLog (F.freeNode l) = (A.test i).path.referenceLog (F.freeNode l)) ∧
      (∀ u l, (P.referenceBackground u l : ℂ) = E.background (I.test.value u) l) ∧
      ∀ j, (A.test i).path.referenceLog j D.anchor = P.referenceLog j D.anchor ∧
        (A.test i).path.rate j D.anchor = P.rate j D.anchor := by
  obtain ⟨P, domain, start, anchor, free, uncapped, rules, refs, background, agreement⟩ :=
    initialSelectedChartPath_at_column E R A i rooms room I order past datum
  exact ⟨pathWithFreeExceptionalData P, domain, start, anchor, free,
    fun l => (pathWithFreeExceptionalData_uncapped_free P l).trans (congrFun uncapped (F.freeNode l)),
    pathWithFreeExceptionalData_uncapped_dependent P, pathWithFreeExceptionalData_follows P rules,
    fun l => funext (refs l), background, agreement⟩

#print axioms initialSelectedChartPath_with_free_exceptional_data

end Hilbert16.FramePolynomial.ChartRoomAssembly

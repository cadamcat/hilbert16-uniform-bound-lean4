import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialSelectedChartPathMatched
import Hilbert16.ChartRoomContinuation.InterpolantRates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.EntireFreePath
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.FreeReferencePath
/-! # The initial chart path at a selected interpolation column -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.LocalElimination
  Hilbert16.TerminalAtlas Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- An interpolant whose ordinary room has its real slice in the chart gives a path on the
entire free domain. Matching its real value and first derivative at the
interpolation column keeps the logarithms and rates there.
Source: `02-flags.tex:288–364,735–773` and `04-calculus.tex:695–712,795–812`. -/
theorem selectedChartPath_at_column
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R₀ : PacketRequest (m + 1) n k b}
    {ι : Type} (A : ControlledPacketTests F b R₀ ι) (i : ι) (rooms : ChartTestRooms E (A.test i))
    {Q : OrdinaryInterpolationRequest n b}
    (realInside : ∀ t : Space n, complexify t ∈ Q.room.larger → t ∈ Metric.ball b E.radius)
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
  have valueReal (u : ℝ) : I.test.value (u : ℂ) = complexify (I.test.real_reference u) :=
    I.test.real_agreement u (inDomain u)
  have realBall (u : ℝ) : I.test.real_reference u ∈ Metric.ball b E.radius :=
    realInside _ (valueReal u ▸ I.ordinary_range u (realStrip u))
  have inChart (u : ℝ) : I.test.value (u : ℂ) ∈ E.domain :=
    (valueReal u).symm ▸ E.ball_domain _ (realBall u)
  have real (u : ℝ) (j : Fin (m + 1)) : (E.background (I.test.value u) j).im = 0 := by
    rw [valueReal u, E.real_agreement _ (realBall u), Complex.ofReal_im]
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

/-- The path of a selected interpolant has the matched real logarithms and
rates, with exceptional data inherited from the original free gaps.
Source: `02-flags.tex:288–364,735–805` and `04-calculus.tex:695–712,795–812`. -/
theorem selectedChartPath_with_free_exceptional_data
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R₀ : PacketRequest (m + 1) n k b}
    {ι : Type} (A : ControlledPacketTests F b R₀ ι) (i : ι) (rooms : ChartTestRooms E (A.test i))
    {Q : OrdinaryInterpolationRequest n b}
    (realInside : ∀ t : Space n, complexify t ∈ Q.room.larger → t ∈ Metric.ball b E.radius)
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
    selectedChartPath_at_column E A i rooms realInside I order past datum
  exact ⟨pathWithFreeExceptionalData P, domain, start, anchor, free,
    fun l => (pathWithFreeExceptionalData_uncapped_free P l).trans (congrFun uncapped (F.freeNode l)),
    pathWithFreeExceptionalData_uncapped_dependent P, pathWithFreeExceptionalData_follows P rules,
    fun l => funext (refs l), background, agreement⟩

#print axioms selectedChartPath_at_column

#print axioms selectedChartPath_with_free_exceptional_data

end Hilbert16.FramePolynomial.ChartRoomAssembly

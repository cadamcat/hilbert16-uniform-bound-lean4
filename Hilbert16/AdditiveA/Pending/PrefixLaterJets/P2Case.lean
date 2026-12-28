import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RetainedLogMotion
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.DoubleBinFamilyCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P2Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P2KernelBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.SideWeightLater
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # The later transition jets with double bins for a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The outer inverse slot `h_Q` has the first index `σ(i)` of the outer leading row. -/
theorem flagFirstIndex_slotHQ (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) :
    flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHQ m)) =
      flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
  have hexp : (additiveGeomPresentation hmodel X G).exponent (slotHQ m) =
      (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
    show additiveGeomExponent hmodel X G (slotHQ m) = _
    unfold additiveGeomExponent
    rw [dif_pos (show (slotHQ m).val < 5 by simp [slotHQ])]
    simp only [slotHQ, additiveGeomScalarExp]
  rw [hexp]
  have hd : 0 < (1 / (X.denominator : ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  exact (smul_pos_of_pos_local hd (dependent_coeff_pos_local
    (primaryLead_not_free_local (G.primary (additiveOuterPrimaryIndex hmodel G)))).1).2

/-- The doubly binned formal kernels are holomorphic where their small arguments lie in the wide room
(as `hkernel_an` in `additivePrefix_doubleFormalExtract_bound`, `PrefixWeightedScale.lean`). -/
theorem analyticOnNhd_additivePrefix_doubleFormalKernel_wideRoom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp : ℕ) (p p' : ℤ) :
    AnalyticOnNhd ℂ (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p')
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} := by
  intro y hy
  unfold additivePrefix_doubleFormalKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy).mul
    (Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_)
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy).mul
    ((analyticAt_invClockQ hmodel X G hy).pow r)).mul
    ((analyticAt_invClockInner hmodel X G hy).pow q))

/-- Later transition jets with double bins (after `l`, before `σ(i)`) for a primary inner clock.
Source: `06-additive.tex:1366–1434`; `07-regular.tex:478–509,535–557`. -/
theorem later_jets_P2P2_proof (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (seed E' : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (hT : T.Covers (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (hE : ∀ i, ChartReevaluation
      (additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word))
      (additiveMap_nodes_pos hmodel G) (T.test i) (seed i) (E' i))
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hlast : t.band.val + 1 < m) (hl : (primaryLead (G.primary r0)).val < t.band.val) (hj : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set n' := additiveCharge hmodel G t.prefixValues with hn'
  set tr := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht
    with htr
  have hssl := (inner_retirement_order_local hmodel G hc).2.2.1
  obtain ⟨LQ, hLQ0, hLQ⟩ := nodeScaleLog_lipschitz_retained X G t.band.val (additiveOuterLeadNode hmodel G)
    (by omega)
  obtain ⟨Lq, hLq0, hLq⟩ := nodeScaleLog_lipschitz_retained X G t.band.val (primaryLead (G.primary r0))
    (by omega)
  refine later_jets_of_doubly_binned_family hmodel X G word R' T hrooms t ht hlast (largeTermIndex X word t.sign n')
    (fun e => largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun e => largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun p q e => additivePrefix_doubleFormalKernel hmodel X G word t.sign n' e.1 r0
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q)
    (outerLeadLog hmodel G) (innerLeadLog G r0) ?_ ?_ ⟨LQ + Lq, by positivity, fun x₀ x h₀ h₁ => ?_⟩
    (fun e he => Set.mem_union_right _
      ⟨r0, t.sign, n', e.1, e.2.1, e.2.2, hc, (Finset.mem_sigma.mp he).1, rfl⟩)
    (fun e => analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun p q e => analyticOnNhd_additivePrefix_doubleFormalKernel_wideRoom hmodel X G word t.sign n' e.1 r0
      _ _ p q)
    ?_
    (fun e he => laterTermLoss_le_sideWeight hmodel X G word R' t ht _
      (largeTerm_count_le hmodel X G word hc t e he))
    (fun x _ h0 h1 => additiveTransitionFun_P2_family hmodel X G word hc t hband hpres hl hj hlast
      tr.terms (fun c hc' => ((tr.exact_terms c).mp hc').1) x h0 h1)
  · intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  · intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  · have h1 := hLQ x₀ x h₀ h₁
    have h2 := hLq x₀ x h₀ h₁
    have heQ : outerLeadLog hmodel G x - outerLeadLog hmodel G x₀ =
        nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x -
          nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x₀ := by
      simp only [outerLeadLog]; ring
    have heq : innerLeadLog G r0 x - innerLeadLog G r0 x₀ =
        nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x -
          nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x₀ := by
      simp only [innerLeadLog]; ring
    rw [heQ, heq, add_mul]
    exact add_le_add h1 h2
  · intro Y e he
    obtain ⟨Mk, hMk0, hMk⟩ := additivePrefix_doubleFormalKernel_late_bound hmodel X G hc word t.sign n' e.1
      (Finset.mem_sigma.mp he).1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
    refine ⟨Mk, hMk0, fun y p q y' _ hp hq hmid _ _ hlate => hMk y p q y' hp hq hmid ?_ ?_⟩
    · have hnot : ¬ (additiveGeomPresentation hmodel X G).Early (t.band.val + 1) (slotHQ m) := by
        show ¬ flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHQ m)) < t.band.val + 1
        rw [flagFirstIndex_slotHQ hmodel X G]; omega
      rw [hlate _ hnot]
      simp only [FlagPresentation.pointAt, if_neg hnot]
    · have hnot : ¬ (additiveGeomPresentation hmodel X G).Early (t.band.val + 1) (slotHq m) := by
        show ¬ flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHq m)) < t.band.val + 1
        rw [flagFirstIndex_slotHq hmodel X G hc]; omega
      rw [hlate _ hnot]
      simp only [FlagPresentation.pointAt, if_neg hnot]

end Hilbert16.AdditiveA

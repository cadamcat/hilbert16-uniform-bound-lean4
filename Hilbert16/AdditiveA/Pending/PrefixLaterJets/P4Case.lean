import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RetainedLogMotion
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BinFamilyCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4KernelBound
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
/-! # The later transition jets before the inner first index for a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The inner inverse slot `h_q` has the first index `σ(l)` of the inner leading row. -/
theorem flagFirstIndex_slotHq (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) :
    flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHq m)) =
      flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := by
  have hexp : (additiveGeomPresentation hmodel X G).exponent (slotHq m) =
      (1 / (X.denominator : ℝ)) • F.coefficient (primaryLead (G.primary r0)) := by
    show additiveGeomExponent hmodel X G (slotHq m) = _
    unfold additiveGeomExponent
    rw [dif_pos (show (slotHq m).val < 5 by simp [slotHq])]
    simp only [slotHq, additiveGeomScalarExp, hc]
  rw [hexp]
  have hd : 0 < (1 / (X.denominator : ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  exact (smul_pos_of_pos_local hd
    (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))).1).2

/-- Later transition jets before `σ(l)` (and after `σ(i)` and `l`) for a primary inner clock.
Source: `06-additive.tex:1400–1434`; `07-regular.tex:478–509,535–557`. -/
theorem later_jets_P4P4_proof (hmodel : IsAdditiveModel model)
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
    (hlast : t.band.val + 1 < m) (hl : (primaryLead (G.primary r0)).val < t.band.val) (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val) (hj : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0)))) :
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
  have hsl1 : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := hj
  obtain ⟨Ll, hLl0, hLl⟩ := nodeScaleLog_lipschitz_retained X G t.band.val (primaryLead (G.primary r0))
    (by omega)
  refine later_jets_of_binned_family hmodel X G word R' T hrooms t ht hlast (largeTermIndex X word t.sign n')
    (fun e => largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun e => largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun p e => additivePrefix_innerFormalKernel hmodel X G word t.sign n' e.1 r0
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
      (matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
          (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2)) t.band.val + 1) p)
    (innerLeadLog G r0) ?_ ⟨Ll, hLl0, fun x₀ x h₀ h₁ => ?_⟩
    (fun e he => Set.mem_union_right _
      ⟨r0, t.sign, n', e.1, e.2.1, e.2.2, hc, (Finset.mem_sigma.mp he).1, rfl⟩)
    (fun e => analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun p e => analyticOnNhd_additivePrefix_innerFormalKernel_wideRoom hmodel X G word t.sign n' e.1 r0 _ _ _ p)
    ?_
    (fun e he => laterTermLoss_le_sideWeight hmodel X G word R' t ht _
      (largeTerm_count_le hmodel X G word hc t e he))
    (fun x _ h0 h1 => additiveTransitionFun_P4_family hmodel X G word hc t hband hpres hl hs hsl1 hlast
      tr.terms (fun c hc' => ((tr.exact_terms c).mp hc').1) x h0 h1)
  · intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  · have h := hLl x₀ x h₀ h₁
    have heq : innerLeadLog G r0 x - innerLeadLog G r0 x₀ =
        nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x -
          nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x₀ := by
      simp only [innerLeadLog]; ring
    rw [heq]; exact h
  · intro Y e he
    obtain ⟨Mk, hMk0, hMk⟩ := additivePrefix_innerFormalKernel_late_bound hmodel X G hc word t.sign n' e.1
      (Finset.mem_sigma.mp he).1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
      (matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
          (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2)) t.band.val + 1) Y
    refine ⟨Mk, hMk0, fun y p y' _ hp hmid _ hY hlate => hMk y p y' hp hmid hY ?_⟩
    have hnot : ¬ (additiveGeomPresentation hmodel X G).Early (t.band.val + 1) (slotHq m) := by
      show ¬ flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHq m)) < t.band.val + 1
      rw [flagFirstIndex_slotHq hmodel X G hc]; omega
    rw [hlate _ hnot]
    simp only [FlagPresentation.pointAt, if_neg hnot]

end Hilbert16.AdditiveA

import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBallFormalInner
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FamilyCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.SideWeightLater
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
/-! # The later transition jets after both first indices for a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The large prefactor terms of a transition are among the terms of its Cauchy count.
Source: `06-additive.tex:1400–1434`. -/
theorem largeTerm_count_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0) (t : TransitionRequest m)
    (e : Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m)))
    (he : e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues)) :
    additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) ≤ additiveTransitionCount hmodel X G word t := by
  classical
  set n' := additiveCharge hmodel G t.prefixValues with hn'
  have hnn := additiveTermCount_nonneg hmodel X G t
  have hA : 0 ≤ additiveTermCount hmodel X G t 0 := hnn 0
  have hB : 0 ≤ ∑ π ∈ X.prefactors word t.sign n', ∑ δ : Fin π.2.2.2 → Option (Fin m),
      additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.2.1 δ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _
  have hC : 0 ≤ ∑ π ∈ X.boundedPrefactors word t.sign n', ∑ δ : Fin π.2 → Option (Fin m),
      additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.1 δ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _
  have hmem := Finset.mem_sigma.mp he
  have hD : additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2) ≤
      ∑ π ∈ X.prefactors word t.sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
        ∑ δ : Fin π.2.2.2 → Option (Fin m),
          additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 n' π γ δ) := by
    have h1 : additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2) ≤
        ∑ δ : Fin e.1.2.2.2 → Option (Fin m),
          additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 δ) :=
      Finset.single_le_sum (f := fun δ => additiveTermCount hmodel X G t
        (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 δ)) (fun _ _ => hnn _) (Finset.mem_univ e.2.2)
    have h2 : (∑ δ : Fin e.1.2.2.2 → Option (Fin m),
          additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 δ)) ≤
        ∑ γ : Fin e.1.2.2.1 → Option (Fin m), ∑ δ : Fin e.1.2.2.2 → Option (Fin m),
          additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 n' e.1 γ δ) :=
      Finset.single_le_sum (f := fun γ => ∑ δ : Fin e.1.2.2.2 → Option (Fin m),
        additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 n' e.1 γ δ))
        (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _) (Finset.mem_univ e.2.1)
    exact (h1.trans h2).trans (Finset.single_le_sum (f := fun π => ∑ γ : Fin π.2.2.1 → Option (Fin m),
      ∑ δ : Fin π.2.2.2 → Option (Fin m),
        additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 n' π γ δ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _) hmem.1)
  have hdef : additiveTransitionCount hmodel X G word t =
      additiveTermCount hmodel X G t 0 +
        (∑ π ∈ X.prefactors word t.sign n', ∑ δ : Fin π.2.2.2 → Option (Fin m),
          additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.2.1 δ)) +
        (∑ π ∈ X.boundedPrefactors word t.sign n', ∑ δ : Fin π.2 → Option (Fin m),
          additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.1 δ)) +
        (∑ π ∈ X.prefactors word t.sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
          ∑ δ : Fin π.2.2.2 → Option (Fin m),
            additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 n' π γ δ)) := by
    unfold additiveTransitionCount
    simp only [hc]
    rfl
  rw [hdef]
  linarith

/-- Later transition jets after `σ(i)`, `σ(l)` and `l` for a primary inner clock.
Source: `06-additive.tex:1400–1434`; `07-regular.tex:478–509,535–557`. -/
theorem later_jets_P5P5_proof (hmodel : IsAdditiveModel model)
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
    (hlast : t.band.val + 1 < m) (hl : (primaryLead (G.primary r0)).val < t.band.val) (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val) (hj : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < t.band.val) :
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
  refine later_jets_of_family hmodel X G word R' T hrooms t ht hlast (largeTermIndex X word t.sign n')
    (fun e => largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun e => largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun e => additiveFormalInner hmodel X G r0 word t.sign n' e.1
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
      (matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
          (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2)) t.band.val + 1))
    (fun e he => Set.mem_union_right _
      ⟨r0, t.sign, n', e.1, e.2.1, e.2.2, hc, (Finset.mem_sigma.mp he).1, rfl⟩)
    (fun e => analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun e => analyticOnNhd_additiveFormalInner_wideRoom hmodel X G r0 word t.sign n' e.1 _ _ _)
    (fun e => exists_additiveFormalInner_bound hmodel X G r0 word t.sign n' e.1 _ _ _)
    (fun e he => laterTermLoss_le_sideWeight hmodel X G word R' t ht _
      (largeTerm_count_le hmodel X G word hc t e he))
    (fun x _ h0 h1 => additiveTransitionFun_P5_family hmodel X G word hc t hband hpres hl hs hj hlast
      tr.terms (fun c hc' => ((tr.exact_terms c).mp hc').1) x h0 h1)

end Hilbert16.AdditiveA

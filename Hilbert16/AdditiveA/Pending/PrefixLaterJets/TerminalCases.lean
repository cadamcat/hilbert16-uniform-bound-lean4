import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBallBoundedInner
import Hilbert16.AdditiveA.Pending.PrefixBallFormalInner
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BoundedPrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FamilyCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.JetCongr
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LastValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1O2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Last
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P2P5Last
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P2rCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P45Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P45Last
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Last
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
/-! # The later transition jets at the band before the last -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Later transition jets at the band before the last for an ordinary inner clock after `σ(i)`: near the test inputs
the children are band-`m` prefix values (`additiveTransitionFun_eventuallyEq_last`), and the family case applies to
that transition function. Source: `06-additive.tex:1385–1434,1713–1748`; `07-regular.tex:478–509`. -/
theorem later_jets_terminal_O2 (hmodel : IsAdditiveModel model)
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
    (hlast : t.band.val + 1 = m)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (hj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val) :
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
  refine fringeJets_of_eventuallyEq T t.sign t.band t.budget _
    (additivePrefixTransitionFun hmodel X G word t (le_of_eq hlast) tr.terms)
    (additiveTransitionFun_eventuallyEq_last hmodel X G word R' T t ht hband hpres hlast) ?_
  exact later_jets_of_family_fun hmodel X G word R' T hrooms t ht (le_of_eq hlast)
    (additivePrefixTransitionFun hmodel X G word t (le_of_eq hlast) tr.terms)
    (boundedTermIndex X word t.sign n')
    (fun e => boundedPrefactorShift hmodel X G n' e.1.1 e.2)
    (fun e => boundedPrefactorOrd hmodel X G n' e.1.1 e.2)
    (fun e => additiveBoundedInner hmodel X G word t.sign n' e.1 (logChoiceUnitCount e.2)
      (matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
          (boundedPrefactorShift hmodel X G n' e.1.1 e.2)) t.band.val + 1))
    (fun e he => Set.mem_union_left _ (Set.mem_union_right _
      ⟨t.sign, n', e.1, e.2, (Finset.mem_sigma.mp he).1, rfl⟩))
    (fun e => analyticOnNhd_boundedPrefactorOrd hmodel X G n' e.1.1 e.2)
    (fun e => analyticOnNhd_additiveBoundedInner_wideRoom hmodel X G hc word t.sign n' e.1 _ _)
    (fun e => exists_additiveBoundedInner_bound hmodel X G hc word t.sign n' e.1 _ _)
    (fun e he => laterTermLoss_le_sideWeight hmodel X G word R' t ht _
      (boundedTerm_count_le hmodel X G word t e he))
    (fun x _ h0 h1 => additivePrefixTransitionFun_O2_family hmodel X G word hc t hband hpres hj
      (le_of_eq hlast) tr.terms (fun c hc' => ((tr.exact_terms c).mp hc').1) x h0 h1)

/-- Later transition jets at the band before the last for a primary inner clock after `σ(i)`, `l` and `σ(l)`.
Source: `06-additive.tex:1385–1434,1713–1748`; `07-regular.tex:478–509`. -/
theorem later_jets_terminal_P5 (hmodel : IsAdditiveModel model)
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
    (hlast : t.band.val + 1 = m)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hl : (primaryLead (G.primary r0)).val < t.band.val)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val)
    (hj : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < t.band.val) :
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
  refine fringeJets_of_eventuallyEq T t.sign t.band t.budget _
    (additivePrefixTransitionFun hmodel X G word t (le_of_eq hlast) tr.terms)
    (additiveTransitionFun_eventuallyEq_last hmodel X G word R' T t ht hband hpres hlast) ?_
  exact later_jets_of_family_fun hmodel X G word R' T hrooms t ht (le_of_eq hlast)
    (additivePrefixTransitionFun hmodel X G word t (le_of_eq hlast) tr.terms)
    (largeTermIndex X word t.sign n')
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
    (fun x _ h0 h1 => additivePrefixTransitionFun_P5_family hmodel X G word hc t hband hpres hl hs hj
      (le_of_eq hlast) tr.terms (fun c hc' => ((tr.exact_terms c).mp hc').1) x h0 h1)

/-- Later transition jets at the band before the last for a primary inner clock at `σ(l)` (after `σ(i)` and `l`).
Source: `06-additive.tex:1389–1434,1713–1748`; `07-regular.tex:478–509`. -/
theorem later_jets_terminal_P4 (hmodel : IsAdditiveModel model)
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
    (hlast : t.band.val + 1 = m)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hl : (primaryLead (G.primary r0)).val < t.band.val)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val)
    (hj : t.band.val = flagFirstIndex (F.coefficient (primaryLead (G.primary r0)))) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  refine fringeJets_of_eventuallyEq T t.sign t.band t.budget _
    (additivePrefixTransitionFun hmodel X G word t (le_of_eq hlast) ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
    (additiveTransitionFun_eventuallyEq_last hmodel X G word R' T t ht hband hpres hlast) ?_
  exact later_jets_P4P5_gen hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc (le_of_eq hlast)
    hl hs hj _
    (fun Nn hNpar hNch x h0 h1 => additivePrefixTransitionFun_P4P5_family hmodel X G word hc t hband hpres hl hs hj
      (le_of_eq hlast) _ (fun c hc' => ((((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).exact_terms c).mp hc').1) Nn hNpar hNch x h0 h1)

/-- Later transition jets at the band before the last for a primary inner clock at `s = σ(i)` after `l` (then
`σ(l) = s`: both optimal orders retire). Source: `06-additive.tex:1400–1434,1713–1748`; `07-regular.tex:478–509`. -/
theorem later_jets_terminal_P2 (hmodel : IsAdditiveModel model)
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
    (hlast : t.band.val + 1 = m)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hl : (primaryLead (G.primary r0)).val < t.band.val)
    (hj : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  have hssl := (inner_retirement_order_local hmodel G hc).2.2.1
  have hslm : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < m :=
    flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))).1
  have hsl0 : t.band.val = flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := by omega
  refine fringeJets_of_eventuallyEq T t.sign t.band t.budget _
    (additivePrefixTransitionFun hmodel X G word t (le_of_eq hlast) ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
    (additiveTransitionFun_eventuallyEq_last hmodel X G word R' T t ht hband hpres hlast) ?_
  exact later_jets_P2P5_gen hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc (le_of_eq hlast)
    hl hj hsl0 _
    (fun Nn hNch x h0 h1 => additivePrefixTransitionFun_P2P5_family hmodel X G word hc t hband hpres hl hj hsl0
      (le_of_eq hlast) _ (fun c hc' => ((((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).exact_terms c).mp hc').1) Nn hNch x h0 h1)

/-- Later transition jets at the band before the last, ordinary inner clock at `s = σ(i)` (outer retirement with
terminal children). Source: `06-additive.tex:1366–1434,1713–1748`. -/
theorem later_jets_terminal_O1 (hmodel : IsAdditiveModel model)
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
    (hlast : t.band.val + 1 = m)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (hj : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  refine fringeJets_of_eventuallyEq T t.sign t.band t.budget _
    (additivePrefixTransitionFun hmodel X G word t (le_of_eq hlast)
      ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
    (additiveTransitionFun_eventuallyEq_last hmodel X G word R' T t ht hband hpres hlast) ?_
  exact later_jets_O1O2_gen hmodel X G word R' T hrooms t ht hband hc (le_of_eq hlast) hj

/-- Later transition jets at the band before the last, primary inner clock on the finite-anchor branch
(`j ≤ min l r`): this case does not occur, since then `j = l` and the first index of the leading row lies after
the lead. Source: `06-additive.tex:1366–1434,1713–1748`. -/
theorem later_jets_terminal_P1 (hmodel : IsAdditiveModel model)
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
    (hlast : t.band.val + 1 = m)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (h1 : t.band.val ≤ min (primaryLead (G.primary r0)).val (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))))) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  -- the case is empty: the band would be the lead, whose leading row has its first index after it
  exfalso
  have hdep := dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))
  have hlt := flagFirstIndex_lt_of_pos_local hdep.1
  have h2 := hdep.2
  have h3 := (min_le_left _ _).trans' h1
  have h4 := (primaryLead (G.primary r0)).isLt
  omega

/-- Later transition jets at the band before the last, primary inner clock at `l` on the infinite-anchor branch:
this case does not occur, since the first index of the leading row lies after the lead.
Source: `06-additive.tex:1385–1400,1713–1748`. -/
theorem later_jets_terminal_P3 (hmodel : IsAdditiveModel model)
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
    (hlast : t.band.val + 1 = m)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hr : min (primaryLead (G.primary r0)).val (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0)))) < t.band.val)
    (hj : t.band.val = (primaryLead (G.primary r0)).val) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  -- the case is empty: the first index of the leading row lies strictly after the lead, so the
  -- lead is not the last band
  exfalso
  have hdep := dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))
  have hlt := flagFirstIndex_lt_of_pos_local hdep.1
  have h2 := hdep.2
  omega

/-- Later transition jets at the band before the last: the case split of the parent's branch at band `m − 1`.
Source: `06-additive.tex:1366–1434,1713–1748`; `07-regular.tex:478–509`. -/
theorem later_jets_terminal_proof (hmodel : IsAdditiveModel model)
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
    (hlast : t.band.val + 1 = m) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  have hm := t.band.isLt
  cases hc : G.clockExpression 0 with
  | ordinary v =>
      have hsm : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < m :=
        flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local
          (primaryLead_not_free_local (G.primary (additiveOuterPrimaryIndex hmodel G)))).1
      by_cases hjs : t.band.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))
      · exact later_jets_terminal_O1 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hlast hc
          (by omega)
      · exact later_jets_terminal_O2 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hlast hc
          (by omega)
  | primary r0 =>
      have hsm : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < m :=
        flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local
          (primaryLead_not_free_local (G.primary (additiveOuterPrimaryIndex hmodel G)))).1
      have hslm : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < m :=
        flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))).1
      have hlm := (primaryLead (G.primary r0)).isLt
      by_cases h1 : t.band.val ≤ min (primaryLead (G.primary r0)).val
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))))
      · exact later_jets_terminal_P1 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hlast hc h1
      have h1' := lt_of_not_ge h1
      by_cases h2 : t.band.val ≤ (primaryLead (G.primary r0)).val
      · exact later_jets_terminal_P3 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hlast hc h1'
          (by omega)
      have h2' : (primaryLead (G.primary r0)).val < t.band.val := by omega
      by_cases h3 : t.band.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))
      · exact later_jets_terminal_P2 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hlast hc h2'
          (by omega)
      have h3' : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val := by omega
      by_cases h4 : t.band.val ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0)))
      · exact later_jets_terminal_P4 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hlast hc h2' h3'
          (by omega)
      · exact later_jets_terminal_P5 hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hlast hc h2' h3'
          (by omega)

end Hilbert16.AdditiveA

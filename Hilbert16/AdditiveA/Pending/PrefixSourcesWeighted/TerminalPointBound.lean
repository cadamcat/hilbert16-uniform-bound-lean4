import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.CoefficientIdentity
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.CoefficientSubring
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.GermSumSubring
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OrdinaryLiftJetBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OrdinaryRepresentatives
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.TerminalBoundedRepresentative
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.TerminalLargeRepresentative
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.TerminalSubring
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # Bounded jets of the requested terminal raws of the additive prefix data -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Every coefficient of the terminal array has a representative holomorphic on the common
ordinary geometric ball. The primary clock formulas use only exponentials of the analytic
backgrounds, ordinary clock remainders, ring operations and coefficientwise constant series.
Source: `06-additive.tex:1185–1252,1385–1402,1713–1748`. -/
private theorem additivePrefix_terminalCoefficients_represented (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    ∀ sign ν, OrdinaryRepresentedOn (additiveGeomOrdDomain X G)
      ((additiveATerminalArray X.terminal G word sign).coeff ν) := by
  classical
  let U := additiveGeomOrdDomain X G
  let E := additiveChartExtension G
  obtain ⟨S, hS⟩ := ordinaryRepresentedOn_subring (b := b) U
  obtain ⟨A, hA⟩ := coefficientArray_subring (m := m) S
  have hrepresented {g : Space n → ℂ} {f : ComplexSpace n → ℂ}
      (hf : AnalyticOnNhd ℂ f U)
      (hreal : ∀ᶠ t in nhds b, f (complexify t) = g t) : ordinaryGermAt b g ∈ S := by
    by_cases hg : AnalyticAt ℝ g b
    · apply (hS _).2
      refine ⟨f, hf, ?_⟩
      simp only [ordinaryGermAt, dif_pos hg]
      exact Germ.coe_eq.mpr hreal
    · simp only [ordinaryGermAt, dif_neg hg]
      exact S.zero_mem
  have hflag (g : Space n → ℂ) (hg : ordinaryGermAt b g ∈ S) : flagConstant m g ∈ A := by
    apply (hA _).2
    intro ν
    simp only [flagConstant, Hilbert16.Retest.CoefficientArray.coeff_constantHom]
    split_ifs
    · exact hg
    · exact S.zero_mem
  have hscalar (c : ℂ) : ordinaryGermAt b (fun _ => c) ∈ S :=
    hrepresented analyticOnNhd_const (Filter.Eventually.of_forall fun _ => rfl)
  have hconst (c : ℂ) : flagConstant m (fun _ => c) ∈ A := hflag _ (hscalar c)
  have hmon (ν : Space m) : flagMonomial m ν ∈ A := by
    apply (hA _).2
    intro μ
    simp only [flagMonomial, Hilbert16.Retest.CoefficientArray.monomial,
      Hilbert16.Retest.CoefficientArray.coeff_single]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  have hseries (c : ℕ → ℂ) (x : FlagArray m n b) (hx : x ∈ A) : constantSeries c x ∈ A := by
    apply (hA _).2
    exact germSum_coeff_mem_subring S _ _ (fun i => hscalar (c i))
      (fun i => (hA _).1 (A.pow_mem hx i))
  have hrealBall : ∀ᶠ t in nhds b, t ∈ Metric.ball b E.radius :=
    Metric.ball_mem_nhds b E.radius_positive
  have hbg (i : Fin m) : AnalyticOnNhd ℂ (fun w => E.background w i) U := by
    intro w hw
    exact E.background_analytic i w
      (additiveGeomOrdDomain_subset_target X G hw).1.1.1.1.1
  have hbgPlain (i : Fin m) (c : ℝ) :
      flagConstant m (fun t => ((c + D.background t i : ℝ) : ℂ)) ∈ A := by
    apply hflag
    apply hrepresented (f := fun w => (c : ℂ) + E.background w i)
    · exact analyticOnNhd_const.add (hbg i)
    · filter_upwards [hrealBall] with t ht
      rw [E.real_agreement t ht i]
      simp only [Complex.ofReal_add]
  have hbgExp (i : Fin m) (α c : ℝ) :
      flagConstant m (fun t => (Real.exp (α * (c + D.background t i)) : ℂ)) ∈ A := by
    apply hflag
    apply hrepresented (f := fun w => Complex.exp ((α : ℂ) * ((c : ℂ) + E.background w i)))
    · exact (analyticOnNhd_const.mul (analyticOnNhd_const.add (hbg i))).cexp
    · filter_upwards [hrealBall] with t ht
      rw [E.real_agreement t ht i]
      simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_add]
  have hscale (i : Fin m) : formalScale D i ∈ A := by
    apply A.mul_mem (hmon (-(F.coefficient i)))
    simpa only [zero_add, one_mul] using hbgExp i 1 0
  have hclockOrd (j : Fin 2) : ∃ f : ComplexSpace n → ℂ,
      AnalyticOnNhd ℂ f U ∧
      ∀ᶠ t in nhds b, f (complexify t) = (clockOrdinaryPart_local (G.clockExpression j) t : ℂ) := by
    fin_cases j
    · refine ⟨chartClock0Ord G, ?_, ?_⟩
      · intro w hw
        exact analyticAt_chartClock0Ord G
          (additiveGeomOrdDomain_subset_target X G hw).1.1.1.1.2
      · filter_upwards [hrealBall] with t ht
        exact chartClock0Ord_real_agreement G t ht
    · refine ⟨chartClock1Ord G, ?_, ?_⟩
      · intro w hw
        exact analyticAt_chartClock1Ord G
          (additiveGeomOrdDomain_subset_target X G hw).1.1.1.2
      · filter_upwards [hrealBall] with t ht
        exact chartClock1Ord_real_agreement G t ht
  have hprimary (j : Fin 2) (r : Fin G.primaryCount) (hr : G.clockExpression j = .primary r) :
      (∀ α : ℝ, formalClockPower D α (.primary r : ClockExpression D G.primaryCount G.primary) ∈ A) ∧
      formalClockLog D (.primary r : ClockExpression D G.primaryCount G.primary) ∈ A := by
    let P := G.primary r
    obtain ⟨f, hf, hfreal⟩ := hclockOrd j
    have hord : flagConstant m (fun t => (P.ordinary.value t : ℂ)) ∈ A := by
      apply hflag
      apply hrepresented hf
      simpa only [hr, clockOrdinaryPart_local] using hfreal
    have hformal : primaryFormal D P ∈ A := by
      apply A.add_mem
      · apply A.sum_mem
        intro i _
        exact A.mul_mem (hconst (P.coefficient i : ℂ)) (hscale i)
      · exact hord
    have hleadInv : primaryLeadInverse D P ∈ A := by
      apply A.mul_mem
        (A.mul_mem (hconst ((P.coefficient (primaryLead P))⁻¹ : ℂ))
          (hmon (F.coefficient (primaryLead P))))
      simpa only [zero_add, neg_one_mul] using hbgExp (primaryLead P) (-1) 0
    have hunit : primaryUnitPart D P ∈ A := A.sub_mem (A.mul_mem hformal hleadInv) A.one_mem
    constructor
    · intro α
      exact A.mul_mem
        (A.mul_mem (hmon (-(α • F.coefficient (primaryLead P))))
          (hbgExp (primaryLead P) α (Real.log (P.coefficient (primaryLead P)))))
        (hseries (binomialCoefficient α) _ hunit)
    · apply A.add_mem
        (A.add_mem (hbgPlain (primaryLead P) (Real.log (P.coefficient (primaryLead P)))) ?_)
        (hseries logCoefficient _ hunit)
      apply A.sum_mem
      intro i _
      exact A.mul_mem (hconst (F.coefficient (primaryLead P) i : ℂ)) (hscale i)
  have hgrowthDecay (j : Fin 2) : formalGrowth D (G.clockExpression j) ∈ A ∧
      formalDecay D (G.clockExpression j) ∈ A := by
    obtain ⟨f, hf, hfreal⟩ := hclockOrd j
    have hexp (α : ℝ) : flagConstant m
        (fun t => (Real.exp (α * clockOrdinaryPart_local (G.clockExpression j) t) : ℂ)) ∈ A := by
      apply hflag
      apply hrepresented (f := fun w => Complex.exp ((α : ℂ) * f w))
      · exact (analyticOnNhd_const.mul hf).cexp
      · filter_upwards [hfreal] with t ht
        rw [ht]
        simp only [Complex.ofReal_exp, Complex.ofReal_mul]
    cases hc : G.clockExpression j with
    | primary r =>
        constructor
        · apply A.mul_mem (hmon (-(G.primary r).coefficient))
          simpa only [hc, clockOrdinaryPart_local, one_mul] using hexp 1
        · apply A.mul_mem (hmon (G.primary r).coefficient)
          simpa only [hc, clockOrdinaryPart_local, neg_one_mul] using hexp (-1)
    | ordinary v =>
        constructor
        · simpa only [formalGrowth, hc, clockOrdinaryPart_local, one_mul] using hexp 1
        · simpa only [formalDecay, hc, clockOrdinaryPart_local, neg_one_mul] using hexp (-1)
  have hcharge : formalCharge G ∈ A :=
    A.mul_mem (hgrowthDecay 1).2 (hgrowthDecay 0).1
  have houterPower (q : ℤ) : X.terminal.outerPower G q ∈ A := by
    dsimp only [AdditiveATerminalData.outerPower]
    rw [additiveMap_clockExpression_one hmodel G]
    exact (hprimary 1 _ (additiveMap_clockExpression_one hmodel G)).1 _
  have houterLog : formalClockLog D (G.clockExpression 1) ∈ A := by
    rw [additiveMap_clockExpression_one hmodel G]
    exact (hprimary 1 _ (additiveMap_clockExpression_one hmodel G)).2
  have hinnerPower (r : Fin G.primaryCount) (hr : G.clockExpression 0 = .primary r) (q : ℤ) :
      X.terminal.innerPower G q ∈ A := by
    dsimp only [AdditiveATerminalData.innerPower]
    rw [hr]
    exact (hprimary 0 r hr).1 _
  have hinnerLog (r : Fin G.primaryCount) (hr : G.clockExpression 0 = .primary r) :
      formalClockLog D (G.clockExpression 0) ∈ A := by
    rw [hr]
    exact (hprimary 0 r hr).2
  intro sign ν
  apply (hS _).1
  exact terminalArray_coeff_mem_subring X.terminal G word S
    ((hA _).1 hcharge) (fun q => (hA _).1 (houterPower q)) ((hA _).1 houterLog)
    (fun r hr q => (hA _).1 (hinnerPower r hr q))
    (fun r hr => (hA _).1 (hinnerLog r hr))
    (fun sign p => (hS _).2 (terminalLargeGerm_representedOn X G word sign p))
    (fun v hv sign p => (hS _).2 (terminalBoundedGerm_representedOn X G hv word sign p)) sign ν

/-- A requested terminal coefficient and all its independent jets are uniformly bounded on
an ordinary room refined by the additive plan. Identity of representatives is applied on that
convex ordinary room, and the common geometric ball supplies the uniform Cauchy bound.
Source: `06-additive.tex:1713–1748`; `04-calculus.tex:90–109,245–313`. -/
private theorem additivePrefix_terminalScaleBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O)
    (sign : Bool) (ν : Space m)
    (hlabel : (additivePrefixPlan hmodel X G word
      (additivePrefixData_mk hmodel X G word) R).working.RequestedMainLabel sign (PacketLabel.leaf m ν))
    (N : ℕ) :
    let J := additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)
    O.ordinary.larger ⊆ (J.coefficient sign ν).domain ∧
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ O.ordinary.larger →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        ‖complexIndependentJet w (fun y =>
          (J.coefficient sign ν).value (complexOrdinaryPart y)) x‖ ≤ M := by
  classical
  let pd := additivePrefixData_mk hmodel X G word
  let J := additivePrefixJet hmodel X G word pd
  let Pinit := buildInitialPlan_local (J.toCore (additiveMap_nodes_pos hmodel G)) R
  have hinside {w : ComplexSpace n} (hw : w ∈ O.ordinary.larger) :
      w ∈ additivePlanRoom hmodel X G word (additiveChartData G) pd Pinit.working := by
    exact fitPlanRoom_inside Pinit
      (additivePlanRoom hmodel X G word (additiveChartData G) pd Pinit.working)
      (isOpen_additivePlanRoom hmodel X G word (additiveChartData G) pd Pinit.working)
      (germ_mem_additivePlanRoom hmodel X G word (additiveChartData G) pd Pinit.working)
      (hO.2.2.2.2.2.2.2.2.2.2.2.2.1 hw)
  have hball {w : ComplexSpace n} (hw : w ∈ O.ordinary.larger) :
      w ∈ Metric.ball (complexify b) (additiveOrdRadius X G) := (hinside hw).2.2
  have hdom : O.ordinary.larger ⊆ (J.coefficient sign ν).domain := by
    intro w hw
    have hleaf := (hinside hw).2.1
    have requested : Pinit.working.RequestedMainLabel sign (PacketLabel.leaf m ν) := hlabel
    have hlast : (PacketLabel.leaf m ν).1 = Fin.last m := rfl
    rcases requested with listed | ⟨use, used, _, sameSign, sameLabel, _⟩
    · have hcomp := Set.mem_iInter₂.mp hleaf.2 (sign, PacketLabel.leaf m ν) listed
      rw [dite_eq_left hlast] at hcomp
      exact Set.inter_subset_left (connectedComponentIn_subset _ _ hcomp)
    · have hcomp := Set.mem_iInter₂.mp hleaf.1 use used
      rw [sameSign, sameLabel, dite_eq_left hlast] at hcomp
      exact Set.inter_subset_left (connectedComponentIn_subset _ _ hcomp)
  have hrep : OrdinaryRepresentedOn (additiveGeomOrdDomain X G)
      ((J.tree.array sign).coeff (exponentOfCoordinates m ν)) := by
    rw [J.tree_array]
    exact additivePrefix_terminalCoefficients_represented hmodel X G word sign _
  obtain ⟨f, hf, hfgerm⟩ := hrep
  have hVU : O.ordinary.larger ⊆ additiveGeomOrdDomain X G := by
    intro w hw
    exact Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) (hball hw)
  have hbV : complexify b ∈ O.ordinary.larger :=
    O.ordinary.closure_inside (subset_closure O.ordinary.contains_germ)
  have heq : EqOn (J.coefficient sign ν).value f O.ordinary.larger :=
    ordinaryCoefficient_eqOn_of_realGerm (J.coefficient sign ν)
      O.ordinary.larger_open O.ordinary.larger_convex.isPreconnected hbV hVU hdom hf hfgerm
  obtain ⟨M, hM, hbound⟩ := analyticOrdinaryLift_exists_jet_bound (k := k)
    (additiveOrdRadius_pos X G) hf N
  refine ⟨hdom, M, hM, ?_⟩
  intro x hx w hw
  have hnear : (fun y => (J.coefficient sign ν).value (complexOrdinaryPart y)) =ᶠ[nhds x]
      (fun y => f (complexOrdinaryPart y)) := by
    filter_upwards [continuous_complexOrdinaryPart_local.continuousAt.eventually
      (O.ordinary.larger_open.mem_nhds hx)] with y hy
    exact heq hy
  rw [(complexIndependentJet_eventuallyEq hnear w).self_of_nhds]
  exact hbound x (hball hx) w hw

/-- Requested terminal raws inherit the uniform ordinary coefficient jet bound on every
point lying in any room of the refined family.
Source: `06-additive.tex:1713–1748`; `04-calculus.tex:90–109,245–313`. -/
private theorem additivePrefix_terminalRawScaleBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (Ev : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (sign : Bool) (ν : Space m)
    (hlabel : (additivePrefixPlan hmodel X G word
      (additivePrefixData_mk hmodel X G word) R).working.RequestedMainLabel sign (PacketLabel.leaf m ν))
    (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i sign₀ (j₀ : Fin m) (z : ℂ),
      z ∈ ((T.test i).geometry.room sign₀ j₀).domain →
      z ∈ (Ev i).domain sign (PacketLabel.leaf m ν) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        logPlusNorm (((Ev i).raw sign (PacketLabel.leaf m ν)).jet w z) ≤ A := by
  classical
  let J := additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)
  obtain ⟨hdom, M, hM, hbound⟩ :=
    additivePrefix_terminalScaleBound hmodel X G word R O hO sign ν hlabel N
  refine ⟨Real.log M, Real.log_nonneg hM, ?_⟩
  intro i sign₀ j₀ z hz hzraw w hw
  have hord : complexOrdinaryPart ((T.test i).input z) ∈ O.ordinary.larger := by
    rw [complexOrdinaryPart_test_input_local]
    exact ((T.test i).room_ordinary_range hz).2
  obtain ⟨W, r, hW, hzW, _, hloc⟩ :=
    ((Ev i).raw sign (PacketLabel.leaf m ν)).locally_represented z hzraw
  have hxraw := (hloc z ⟨hzW, hzraw⟩).1
  have hjet := (hloc z ⟨hzW, hzraw⟩).2
  have hxC := hdom hord
  have hnear : ((J.raw sign (PacketLabel.leaf m ν)).value r) =ᶠ[nhds ((T.test i).input z)]
      (fun y => (J.coefficient sign ν).value (complexOrdinaryPart y)) := by
    filter_upwards [((J.raw sign (PacketLabel.leaf m ν)).domain_open r).mem_nhds hxraw,
      continuous_complexOrdinaryPart_local.continuousAt.eventually
        ((J.coefficient sign ν).domain_open.mem_nhds hxC)] with y hyraw hyC
    exact J.terminal_identity sign ν r y hyraw hyC
  have hjet' : ((Ev i).raw sign (PacketLabel.leaf m ν)).jet w z =
      complexIndependentJet w ((J.raw sign (PacketLabel.leaf m ν)).value r)
        ((T.test i).input z) := hjet w
  rw [hjet', (complexIndependentJet_eventuallyEq hnear w).self_of_nhds]
  apply Real.log_le_log (by positivity : (0 : ℝ) < max 1
    ‖complexIndependentJet w (fun y => (J.coefficient sign ν).value (complexOrdinaryPart y))
      ((T.test i).input z)‖)
  exact max_le hM (hbound ((T.test i).input z) hord w hw)

/-- Requested terminal raws have uniformly bounded jets at every point of their evaluation domain
that lies in some room of the planned family: the terminal coefficients have holomorphic
representatives on the common ordinary geometric ball, the identity theorem on the convex working
ordinary room identifies them with the plan's coefficients, and the ball gives uniform Cauchy bounds.

Proof sketch: as in `additivePrefix_terminalCoefficients_represented`,
`additivePrefix_terminalScaleBound` and `additivePrefix_terminalRawScaleBound`
(`Pending/PrefixColumnStructure.lean:265–545`, whose module cannot be imported here), with
`O := (additivePrefixPlan …).working`, `hO := PacketRequest.refines_refl _`, and the tests `T.test i`
in place of `(T.weaken …).test i` (the weakening only changed the request; inputs, rooms and
`full_ordinary_range` are the ones used). Take `A := Real.log M`.
Source: `06-additive.tex:1185–1252,1713–1748`; `04-calculus.tex:90–109,245–313`. -/
theorem additivePrefix_terminalPointBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (Ev : ∀ i, PacketEvaluation
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (T.test i))
    (sign : Bool) (ν : Space m)
    (hlabel : (additivePrefixPlan hmodel X G word
      (additivePrefixData_mk hmodel X G word) R').working.RequestedMainLabel sign (PacketLabel.leaf m ν))
    (N : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i sign₀ (j₀ : Fin m) (z : ℂ),
      z ∈ ((T.test i).geometry.room sign₀ j₀).domain →
      z ∈ (Ev i).domain sign (PacketLabel.leaf m ν) →
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        logPlusNorm (((Ev i).raw sign (PacketLabel.leaf m ν)).jet w z) ≤ A := by
  exact additivePrefix_terminalRawScaleBound hmodel X G word R' _ (PacketRequest.refines_refl _) T Ev sign ν hlabel N

end Hilbert16.AdditiveA

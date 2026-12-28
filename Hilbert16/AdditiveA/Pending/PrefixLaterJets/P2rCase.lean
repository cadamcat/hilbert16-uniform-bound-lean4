import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBallFormalInner
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RetainedLogMotion
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.DoubleBinFamilyRemCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.ExtractPolydisc
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.InnerLeadLower
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.OuterLeadLower
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P2P4
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P2P5
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P2rDoubleTail
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P2rOuterTail
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P45Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4KernelBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Kernel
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
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.Retest.PrefixSupport
/-! # The later transition jets at the outer first index for a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

set_option maxHeartbeats 16000000 in
/-- Later transition jets at `s = σ(i)` (after `l`, before `σ(l)`) for a primary inner clock: the outer optimal
order retires (Gevrey tail), the inner bins stay. Source: `06-additive.tex:1400–1420`. -/
theorem later_jets_P2P4_proof (hmodel : IsAdditiveModel model)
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
    (hlast : t.band.val + 1 < m) (hl : (primaryLead (G.primary r0)).val < t.band.val) (hj : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hsl1 : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0)))) :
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
  set P := additiveGeomPresentation hmodel X G with hPdef
  have hP0 : 0 < P.count := by show 0 < 5 + 6 * m; omega
  set S := largeTermIndex X word t.sign n' with hSdef
  set s := flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) with hsdef
  set sl := flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) with hsldef
  set em := additivePrefixExponentMass hmodel X G with hemdef
  have hem0 : 0 ≤ em := additivePrefixExponentMass_nonneg hmodel X G
  obtain ⟨hcl, C₀, hlow⟩ := outerLeadLog_re_lower hmodel X G word R' t.band hj
  set cl := F.coefficient (additiveOuterLeadNode hmodel G) t.band with hcldef
  -- the orders
  let νf : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) →
      Space m := fun e => largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2
  let Qd : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => P.matchDegree t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))
  let N₀ : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => ⌈4 / 3 * (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / cl⌉₊
  let Nb : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => tr.terms.sup fun c =>
      matchesBoundAux P (t.band.val + 1) t.band.isLt
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (s + 1)
  let Nn : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => max (N₀ e) (Nb e)
  have hNch : ∀ e ∈ S, ∀ c ∈ tr.terms,
      matchesBoundAux P (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (s + 1) ≤ Nn e := by
    intro e _ c hc'
    have h := Finset.le_sup (f := fun c =>
      matchesBoundAux P (t.band.val + 1) t.band.isLt
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (s + 1)) hc'
    exact h.trans (le_max_right _ _)
  -- the tail kernels
  let tailK : ℤ → ℤ → (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) →
      (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ := fun p q e y =>
    additivePrefix_doubleFormalKernel hmodel X G word t.sign n' e.1 r0 (logChoiceUnitCount e.2.1)
        (logChoiceUnitCount e.2.2) p q y -
      additivePrefix_innerFormalKernel hmodel X G word t.sign n' e.1 r0 (logChoiceUnitCount e.2.1)
        (logChoiceUnitCount e.2.2) (Nn e) q y
  have htailan : ∀ p q e, AnalyticOnNhd ℂ (tailK p q e)
      {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} :=
    fun p q e y hy =>
      (analyticOnNhd_additivePrefix_doubleFormalKernel_wideRoom hmodel X G word t.sign n' e.1 r0 _ _ p q y hy).sub
        (analyticOnNhd_additivePrefix_innerFormalKernel_wideRoom hmodel X G word t.sign n' e.1 r0 _ _ _ q y hy)
  let rem : ℤ → ℤ → ComplexSpace (n + k) → ℂ := fun p q x =>
    ∑ e ∈ S, largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
      (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) x *
        paramExtract P (tailK p q e) (fun _ => 0) t.band.val t.band.isLt.le
          (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) x)
  obtain ⟨LQ, hLQ0, hLQ⟩ := nodeScaleLog_lipschitz_retained X G t.band.val (additiveOuterLeadNode hmodel G)
    (by omega)
  have hssl := (inner_retirement_order_local hmodel G hc).2.2.1
  obtain ⟨Ll, hLl0, hLl⟩ := nodeScaleLog_lipschitz_retained X G t.band.val (primaryLead (G.primary r0))
    (by omega)
  refine later_jets_of_doubly_binned_family_rem hmodel X G word R' T hrooms t ht hlast S νf
    (fun e => largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun _ q e => additivePrefix_innerFormalKernel hmodel X G word t.sign n' e.1 r0
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) q)
    (outerLeadLog hmodel G) (innerLeadLog G r0) ?han ?han' ⟨LQ + Ll, by positivity, fun x₀ x h₀ h₁ => ?hlip⟩
    (fun e he => Set.mem_union_right _
      ⟨r0, t.sign, n', e.1, e.2.1, e.2.2, hc, (Finset.mem_sigma.mp he).1, rfl⟩)
    (fun e => analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun _ q e => analyticOnNhd_additivePrefix_innerFormalKernel_wideRoom hmodel X G word t.sign n' e.1 r0
      _ _ _ q)
    ?hkbd
    (fun e he => laterTermLoss_le_sideWeight hmodel X G word R' t ht _
      (largeTerm_count_le hmodel X G word hc t e he))
    rem ?hremAn ?hremBd
    (fun x _ h0 h1 => additiveTransitionFun_P2P4_family hmodel X G word hc t hband hpres hl hj hsl1 hlast
      tr.terms (fun c hc' => ((tr.exact_terms c).mp hc').1) Nn hNch x h0 h1)
  case han' =>
    intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  case han =>
    intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  case hlip =>
    have h1 := hLQ x₀ x h₀ h₁
    have h2 := hLl x₀ x h₀ h₁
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
  case hkbd =>
    intro Y e he
    obtain ⟨Mk, hMk0, hMk⟩ := additivePrefix_innerFormalKernel_late_bound hmodel X G hc word t.sign n' e.1
      (Finset.mem_sigma.mp he).1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) Y
    refine ⟨Mk, hMk0, fun y p q y' _ _ hq hmid _ hY hlate => hMk y q y' hq hmid hY ?_⟩
    have hnot : ¬ (additiveGeomPresentation hmodel X G).Early (t.band.val + 1) (slotHq m) := by
      show ¬ flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHq m)) < t.band.val + 1
      rw [flagFirstIndex_slotHq hmodel X G hc]; omega
    rw [hlate _ hnot]
    simp only [FlagPresentation.pointAt, if_neg hnot]
  case hremAn =>
    intro p q x hx32 h0 _
    have hρo := additiveOrdRadius_pos X G
    have hgeom : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith) hx32
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hgeom).1.1.1.1.1
    refine Finset.analyticAt_fun_sum _ fun e _ => ?_
    refine (analyticAt_comp_of (analyticAt_complexOrdinaryPart_local x)
      (analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 _ hgeom)).mul
      ((analyticAt_flagShiftFrom_local _ _ _ hE).mul ?_)
    exact analyticAt_paramExtract P (htailan p q e) _ _ _ hgeom analyticAt_const h0
  case hremBd =>
    set Nmax : ℕ := S.sup Nn with hNmax
    have hprop := propOuter_pos X G word t.sign n'
    set pr := propOuter X G word t.sign n' with hpr
    refine ⟨(C₀ + 1 / 4 + Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr)) / (3 / 4 * cl),
      fun ρ Kf hρ hρ1 hKf1 => ?_⟩
    have hob : ∀ e : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))),
        ∃ Ko : ℝ, 0 ≤ Ko ∧ ∀ w ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G),
          ‖largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 w‖ ≤ Ko := by
      intro e
      have hρo := additiveOrdRadius_pos X G
      have hsub : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
          additiveGeomOrdDomain X G :=
        Metric.closedBall_subset_ball (by linarith)
      obtain ⟨C, hC⟩ := (isCompact_closedBall (complexify b)
        (3 / 2 * additiveOrdRadius X G)).exists_bound_of_continuousOn
        ((analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2).continuousOn.mono hsub)
      exact ⟨max C 0, le_max_right _ _,
        fun w hw => (hC w (Metric.ball_subset_closedBall hw)).trans (le_max_left _ _)⟩
    choose Ko hKo0 hKo using hob
    have htb : ∀ e : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))),
        ∃ Ct : ℝ, 0 ≤ Ct ∧ (e ∈ S → ∀ (y : ComplexSpace (n + k)) (p : ℤ)
          (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n),
          ∀ q : ℤ,
          |16 * (outerLeadLog hmodel G y).re - p| ≤ 4 → |16 * (innerLeadLog G r0 y).re - q| ≤ 4 →
          y' ∈ additiveGeomMidRoom hmodel X G → ‖y'.1‖ ≤ Kf + 2 →
          y'.1 (slotHQ m) = P.argument (slotHQ m) y → y'.1 (slotHq m) = P.argument (slotHq m) y →
          Nn e ≤ binOrderOuter X G word t.sign n' p →
          ‖tailK p q e (y'.1, (0, y'.2))‖ ≤ Ct * Real.exp (-((Nn e : ℝ) * (outerLeadLog hmodel G y).re))) := by
      intro e
      by_cases he : e ∈ S
      · obtain ⟨Ct, hCt0, h⟩ := additivePrefix_doubleFormalOuterTail_bound hmodel X G hc word t.sign n' e.1
          (Finset.mem_sigma.mp he).1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Kf + 2) (Nn e)
        exact ⟨Ct, hCt0, fun _ y p y' q h1 h2 h3 h4 h5 h6 h7 => h y p q y' h1 h2 h3 h4 h5 h6 h7⟩
      · exact ⟨0, le_rfl, fun h => absurd h he⟩
    choose Ct hCt0 hCt using htb
    let card : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℝ :=
      fun e => ((matchingFinset P t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))).card : ℝ)
    refine ⟨∑ e ∈ S, Ko e * Real.exp (∑ l : Fin m, |νf e l|) * (card e * Ct e * Real.exp ((Nn e : ℝ) * |C₀|) *
        ((((Qd e : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ (Qd e)) * Real.exp ((Qd e : ℝ) * em)),
      Finset.sum_nonneg fun e _ => by have := hKo0 e; have := hCt0 e; positivity, ?_⟩
    intro r sw p q y hsw0 hswmin hMr hr0 hy32 hpoly hcur hlat hRj hRjup hfac hpwin hqwin
    -- the side weight is at least 16
    have hsw16 : 16 ≤ sw := by
      let Pinit := buildInitialPlan_local
        ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G)) R'
      have hwplan : additivePrefixSideWeight hmodel X G word Pinit.working ≤
          (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
        le_max_right _ _
      exact (additivePrefixSideWeight_bounds hmodel X G word Pinit.working hwplan).1.trans hswmin
    -- the real parts from band `j` on
    have hscl : ∀ l : Fin m, t.band.val ≤ l.val →
        |(flagScales (additiveChartExtension G) y l).re| ≤ r + 1 := by
      intro l hl
      rcases eq_or_lt_of_le hl with h | h
      · have hl' : l = t.band := Fin.ext h.symm
        subst hl'
        rw [abs_le]; constructor <;> linarith
      · have h1 := hlat l (Fin.lt_def.mpr h)
        have h2 : r / sw ≤ r := div_le_self hr0 (by linarith)
        linarith
    -- the inner logarithm at its fringe
    have hL := hlow r sw y hsw0 hswmin hr0 hy32 hlat hRj
    -- the bins are beyond the orders
    have hbin : ∀ e ∈ S, Nn e ≤ binOrderOuter X G word t.sign n' p := by
      intro e he
      have hNe : (Nn e : ℝ) ≤ Nmax := by exact_mod_cast Finset.le_sup (f := Nn) he
      unfold binOrderOuter
      apply Nat.le_floor
      have hp1 : (outerLeadLog hmodel G y).re - 1 / 4 ≤ (p : ℝ) / 16 := by
        rw [abs_le] at hpwin; linarith [hpwin.1]
      have hcl0 : 0 < 3 / 4 * cl := by positivity
      have hMr' : C₀ + 1 / 4 + Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr) ≤ 3 / 4 * cl * r := by
        have := (div_le_iff₀ hcl0).mp hMr
        linarith
      have hlog : Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr) ≤ (p : ℝ) / 16 := by linarith
      have hexp : 4 / 3 * ((Nmax : ℝ) + 1) / pr ≤ binAnchor p := by
        unfold binAnchor
        have hpos : 0 < 4 / 3 * ((Nmax : ℝ) + 1) / pr := by positivity
        calc 4 / 3 * ((Nmax : ℝ) + 1) / pr = Real.exp (Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr)) :=
              (Real.exp_log hpos).symm
          _ ≤ Real.exp ((p : ℝ) / 16) := Real.exp_le_exp.mpr hlog
      have h1 : (Nmax : ℝ) + 1 ≤ 3 / 4 * pr * binAnchor p := by
        have := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 3 / 4 * pr)
        have h2 : 3 / 4 * pr * (4 / 3 * ((Nmax : ℝ) + 1) / pr) = (Nmax : ℝ) + 1 := by field_simp
        linarith
      linarith
    -- the shifted arguments at band `j`
    have hsh2 : ∀ u, ‖P.shifted t.band.val u y‖ ≤ Kf * Real.exp (em * (r + 1)) := by
      intro u
      simp only [FlagPresentation.shifted, norm_mul]
      have h1 := norm_flagShiftFrom_le_of_abs (additiveChartExtension G) t.band.val (P.exponent u) y
        (by linarith) hscl
      have h3 : (∑ l : Fin m, |P.exponent u l|) ≤ em := by
        rw [hemdef, additivePrefixExponentMass]
        have hs' : (∑ l : Fin m, |additiveGeomExponent hmodel X G u l|) ≤
            ∑ t' : Fin (5 + 6 * m), ∑ l : Fin m, |additiveGeomExponent hmodel X G t' l| :=
          Finset.single_le_sum (f := fun t' => ∑ l : Fin m, |additiveGeomExponent hmodel X G t' l|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)
        have hc' : 0 ≤ ∑ u : Fin m, |chargeBaseShift hmodel G u| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        change (∑ l : Fin m, |additiveGeomExponent hmodel X G u l|) ≤ _
        linarith
      have h4 : Real.exp ((∑ l : Fin m, |P.exponent u l|) * (r + 1)) ≤ Real.exp (em * (r + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h3 (by linarith))
      rw [mul_comm Kf]
      exact mul_le_mul (h1.trans h4) (hfac u) (norm_nonneg _) (Real.exp_pos _).le
    -- per term
    show ‖∑ e ∈ S, largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart y) *
      (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) y *
        paramExtract P (tailK p q e) (fun _ => 0) t.band.val t.band.isLt.le
          (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e he => ?_
    rw [norm_mul, norm_mul]
    have hsh := norm_flagShiftFrom_le_of_abs (additiveChartExtension G) t.band.val (νf e) y
      (by linarith) hscl
    have hf : ∀ v : Fin P.count → ℂ, (∀ u, ¬ P.Early t.band.val u → v u = 0) → ‖v‖ ≤ ρ / 2 →
        AnalyticAt ℂ (tailK p q e) ((P.pointAt t.band.val y).1 + v, ((0 : ℂ), complexOrdinaryPart y)) ∧
          ‖tailK p q e ((P.pointAt t.band.val y).1 + v, ((0 : ℂ), complexOrdinaryPart y))‖ ≤
            Ct e * Real.exp (-((Nn e : ℝ) * (outerLeadLog hmodel G y).re)) := by
      intro v hv hvn
      have hall : ∀ u, ‖((P.pointAt t.band.val y).1 + v) u - (P.pointAt (t.band.val + 1) y).1 u‖ ≤ ρ := by
        intro u
        have h1 : ((P.pointAt t.band.val y).1 + v) u - (P.pointAt (t.band.val + 1) y).1 u =
            v u + ((P.pointAt t.band.val y).1 u - (P.pointAt (t.band.val + 1) y).1 u) := by
          simp only [Pi.add_apply]; ring
        rw [h1, presentation_pointAt_succ_sub P t.band.val y u]
        have hvu : ‖v u‖ ≤ ρ / 2 := (norm_le_pi_norm v u).trans hvn
        split_ifs with hu
        · exact (norm_add_le _ _).trans (by linarith [hcur u hu])
        · rw [add_zero]; linarith
      obtain ⟨hmid, hnorm⟩ := hpoly ((P.pointAt t.band.val y).1 + v, complexOrdinaryPart y) rfl hall
      have hnot : ¬ P.Early t.band.val (slotHq m) := by
        show ¬ flagFirstIndex (P.exponent (slotHq m)) < t.band.val
        rw [flagFirstIndex_slotHq hmodel X G hc]; omega
      have hslot : ((P.pointAt t.band.val y).1 + v) (slotHq m) = P.argument (slotHq m) y := by
        simp only [Pi.add_apply, hv _ hnot, add_zero, FlagPresentation.pointAt, if_neg hnot]
      have hnotQ : ¬ P.Early t.band.val (slotHQ m) := by
        show ¬ flagFirstIndex (P.exponent (slotHQ m)) < t.band.val
        rw [flagFirstIndex_slotHQ hmodel X G]; omega
      have hslotQ : ((P.pointAt t.band.val y).1 + v) (slotHQ m) = P.argument (slotHQ m) y := by
        simp only [Pi.add_apply, hv _ hnotQ, add_zero, FlagPresentation.pointAt, if_neg hnotQ]
      refine ⟨htailan p q e ((P.pointAt t.band.val y).1 + v, ((0 : ℂ), complexOrdinaryPart y))
        (additiveGeomMidRoom_subset_wideRoom hmodel X G hmid), ?_⟩
      exact hCt e he y p ((P.pointAt t.band.val y).1 + v, complexOrdinaryPart y) q hpwin hqwin hmid hnorm
        hslotQ hslot (hbin e he)
    have hpe := norm_paramExtract_le_of_polydisc P hP0 (tailK p q e) t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y
      (ρ := ρ / 2) (B := Ct e * Real.exp (-((Nn e : ℝ) * (outerLeadLog hmodel G y).re)))
      (W := Kf * Real.exp (em * (r + 1))) (by positivity) (by have := hCt0 e; positivity) (by positivity)
      hf hsh2
    have hNe' : max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em ≤
        3 / 4 * (Nn e : ℝ) * cl := by
      have h1 : (N₀ e : ℝ) ≤ Nn e := by exact_mod_cast le_max_left _ _
      have h2 : 4 / 3 * (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / cl ≤ N₀ e :=
        Nat.le_ceil _
      have h3 := h2.trans h1
      rw [div_le_iff₀ hcl] at h3
      linarith
    exact later_tail_scalar (hKo e _ hy32) (norm_nonneg _) (norm_nonneg _) hsh (norm_nonneg _) hpe
      (by positivity) (hCt0 e) (by linarith) hρ hem0 hr0 hL hNe'


set_option maxHeartbeats 16000000 in
/-- `later_jets_P2P5_proof` for any function with the family identity, at every band with `j + 1 ≤ m`. -/
theorem later_jets_P2P5_gen (hmodel : IsAdditiveModel model)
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
    (hlast : t.band.val + 1 ≤ m) (hl : (primaryLead (G.primary r0)).val < t.band.val) (hj : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hsl0 : t.band.val = flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (f : ComplexSpace (n + k) → ℂ)
    (hfam : ∀ (Nn : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ)
    (hNch : ∀ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues), ∀ c ∈ ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms,
      matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nn e ∧
        matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
          (flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) + 1) ≤ Nn e)
    (x : ComplexSpace (n + k))
    (hroom₀ : (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G)
    (hroom₁ : (((additiveGeomPresentation hmodel X G).pointAt (t.band.val + 1) x).1,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G),
      f x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ᶠ q : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - q) : ℂ) *
        ((((∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                  (additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
                  (fun _ => 0) t.band.val t.band.isLt.le
                  (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) -
        (∑ c ∈ ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
                  (fun _ => 0) (t.band.val + 1) t.band.isLt
                  ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)))) +
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                (fun y => additivePrefix_doubleFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues)
                    e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q y -
                  additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) y)
                (fun _ => 0) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x))) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          f
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set n' := additiveCharge hmodel G t.prefixValues with hn'
  set tr := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht
    with htr
  set P := additiveGeomPresentation hmodel X G with hPdef
  have hP0 : 0 < P.count := by show 0 < 5 + 6 * m; omega
  set S := largeTermIndex X word t.sign n' with hSdef
  set s := flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) with hsdef
  set sl := flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) with hsldef
  set em := additivePrefixExponentMass hmodel X G with hemdef
  have hem0 : 0 ≤ em := additivePrefixExponentMass_nonneg hmodel X G
  obtain ⟨hclo, C₀o, hlowo⟩ := outerLeadLog_re_lower hmodel X G word R' t.band hj
  obtain ⟨hcli, C₀i, hlowi⟩ := innerLeadLog_re_lower hmodel X G word R' hc t.band hsl0
  set cl := min (F.coefficient (additiveOuterLeadNode hmodel G) t.band)
    (F.coefficient (primaryLead (G.primary r0)) t.band) with hcldef
  have hcl : 0 < cl := lt_min hclo hcli
  set C₀ := max C₀o C₀i with hC₀def
  -- the orders
  let νf : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) →
      Space m := fun e => largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2
  let Qd : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => P.matchDegree t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))
  let N₀ : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => ⌈4 / 3 * (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / cl⌉₊
  let Nb : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => tr.terms.sup fun c => max
      (matchesBoundAux P (t.band.val + 1) t.band.isLt
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (s + 1))
      (matchesBoundAux P (t.band.val + 1) t.band.isLt
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (sl + 1))
  let Nn : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => max (N₀ e) (Nb e)
  have hNch : ∀ e ∈ S, ∀ c ∈ tr.terms,
      matchesBoundAux P (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (s + 1) ≤ Nn e ∧
        matchesBoundAux P (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (sl + 1) ≤ Nn e := by
    intro e _ c hc'
    have h := Finset.le_sup (f := fun c => max
      (matchesBoundAux P (t.band.val + 1) t.band.isLt
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (s + 1))
      (matchesBoundAux P (t.band.val + 1) t.band.isLt
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e)) (sl + 1))) hc'
    have h2 : Nb e ≤ Nn e := le_max_right _ _
    exact ⟨(le_max_left _ _).trans (h.trans h2), (le_max_right _ _).trans (h.trans h2)⟩
  -- the tail kernels
  let tailK : ℤ → ℤ → (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) →
      (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ := fun p q e y =>
    additivePrefix_doubleFormalKernel hmodel X G word t.sign n' e.1 r0 (logChoiceUnitCount e.2.1)
        (logChoiceUnitCount e.2.2) p q y -
      additiveFormalInner hmodel X G r0 word t.sign n' e.1 (logChoiceUnitCount e.2.1)
        (logChoiceUnitCount e.2.2) (Nn e) y
  have htailan : ∀ p q e, AnalyticOnNhd ℂ (tailK p q e)
      {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} :=
    fun p q e y hy =>
      (analyticOnNhd_additivePrefix_doubleFormalKernel_wideRoom hmodel X G word t.sign n' e.1 r0 _ _ p q y hy).sub
        (analyticOnNhd_additiveFormalInner_wideRoom hmodel X G r0 word t.sign n' e.1 _ _ _ y hy)
  let rem : ℤ → ℤ → ComplexSpace (n + k) → ℂ := fun p q x =>
    ∑ e ∈ S, largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
      (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) x *
        paramExtract P (tailK p q e) (fun _ => 0) t.band.val t.band.isLt.le
          (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) x)
  obtain ⟨LQ, hLQ0, hLQ⟩ := nodeScaleLog_lipschitz_retained X G t.band.val (additiveOuterLeadNode hmodel G)
    (by omega)
  have hssl := (inner_retirement_order_local hmodel G hc).2.2.1
  obtain ⟨Ll, hLl0, hLl⟩ := nodeScaleLog_lipschitz_retained X G t.band.val (primaryLead (G.primary r0))
    (by omega)
  refine later_jets_of_doubly_binned_family_rem_fun hmodel X G word R' T hrooms t ht hlast f S νf
    (fun e => largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun _ _ e => additiveFormalInner hmodel X G r0 word t.sign n' e.1
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
    (outerLeadLog hmodel G) (innerLeadLog G r0) ?han ?han' ⟨LQ + Ll, by positivity, fun x₀ x h₀ h₁ => ?hlip⟩
    (fun e he => Set.mem_union_right _
      ⟨r0, t.sign, n', e.1, e.2.1, e.2.2, hc, (Finset.mem_sigma.mp he).1, rfl⟩)
    (fun e => analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun _ _ e => analyticOnNhd_additiveFormalInner_wideRoom hmodel X G r0 word t.sign n' e.1 _ _ _)
    ?hkbd
    (fun e he => laterTermLoss_le_sideWeight hmodel X G word R' t ht _
      (largeTerm_count_le hmodel X G word hc t e he))
    rem ?hremAn ?hremBd
    (fun x _ h0 h1 => hfam Nn hNch x h0 h1)
  case han' =>
    intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  case han =>
    intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  case hlip =>
    have h1 := hLQ x₀ x h₀ h₁
    have h2 := hLl x₀ x h₀ h₁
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
  case hkbd =>
    intro Y e _
    obtain ⟨M, c, hM, hc0, hb⟩ := exists_additiveFormalInner_bound hmodel X G r0 word t.sign n' e.1
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e)
    refine ⟨M * (1 + max Y 0) ^ c, by positivity, fun y p q y' _ _ _ hmid _ hY _ => ?_⟩
    refine (hb (y'.1, (0, y'.2)) hmid).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hc0) hM
    have := le_max_left Y 0
    linarith
  case hremAn =>
    intro p q x hx32 h0 _
    have hρo := additiveOrdRadius_pos X G
    have hgeom : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith) hx32
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hgeom).1.1.1.1.1
    refine Finset.analyticAt_fun_sum _ fun e _ => ?_
    refine (analyticAt_comp_of (analyticAt_complexOrdinaryPart_local x)
      (analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 _ hgeom)).mul
      ((analyticAt_flagShiftFrom_local _ _ _ hE).mul ?_)
    exact analyticAt_paramExtract P (htailan p q e) _ _ _ hgeom analyticAt_const h0
  case hremBd =>
    set Nmax : ℕ := S.sup Nn with hNmax
    have hprop := propOuter_pos X G word t.sign n'
    set pr := propOuter X G word t.sign n' with hpr
    have hpropi := propInner_pos X word t.sign n'
    set pri := propInner X word t.sign n' with hpri
    refine ⟨max ((C₀ + 1 / 4 + Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr)) / (3 / 4 * cl))
        ((C₀ + 1 / 4 + Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pri)) / (3 / 4 * cl)),
      fun ρ Kf hρ hρ1 hKf1 => ?_⟩
    have hob : ∀ e : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))),
        ∃ Ko : ℝ, 0 ≤ Ko ∧ ∀ w ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G),
          ‖largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 w‖ ≤ Ko := by
      intro e
      have hρo := additiveOrdRadius_pos X G
      have hsub : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
          additiveGeomOrdDomain X G :=
        Metric.closedBall_subset_ball (by linarith)
      obtain ⟨C, hC⟩ := (isCompact_closedBall (complexify b)
        (3 / 2 * additiveOrdRadius X G)).exists_bound_of_continuousOn
        ((analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2).continuousOn.mono hsub)
      exact ⟨max C 0, le_max_right _ _,
        fun w hw => (hC w (Metric.ball_subset_closedBall hw)).trans (le_max_left _ _)⟩
    choose Ko hKo0 hKo using hob
    have htb : ∀ e : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))),
        ∃ Ct : ℝ, 0 ≤ Ct ∧ (e ∈ S → ∀ (y : ComplexSpace (n + k)) (p : ℤ)
          (y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n),
          ∀ q : ℤ,
          |16 * (outerLeadLog hmodel G y).re - p| ≤ 4 → |16 * (innerLeadLog G r0 y).re - q| ≤ 4 →
          y' ∈ additiveGeomMidRoom hmodel X G → ‖y'.1‖ ≤ Kf + 2 →
          y'.1 (slotHQ m) = P.argument (slotHQ m) y → y'.1 (slotHq m) = P.argument (slotHq m) y →
          Nn e ≤ binOrderOuter X G word t.sign n' p → Nn e ≤ binOrderInner X word t.sign n' q →
          ‖tailK p q e (y'.1, (0, y'.2))‖ ≤ Ct * Real.exp (-((Nn e : ℝ) *
            min (outerLeadLog hmodel G y).re (innerLeadLog G r0 y).re))) := by
      intro e
      by_cases he : e ∈ S
      · obtain ⟨Ct, hCt0, h⟩ := additivePrefix_doubleFormalTail_bound hmodel X G hc word t.sign n' e.1
          (Finset.mem_sigma.mp he).1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Kf + 2) (Nn e)
        exact ⟨Ct, hCt0, fun _ y p y' q h1 h2 h3 h4 h5 h6 h7 h8 => h y p q y' h1 h2 h3 h4 h5 h6 h7 h8⟩
      · exact ⟨0, le_rfl, fun h => absurd h he⟩
    choose Ct hCt0 hCt using htb
    let card : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℝ :=
      fun e => ((matchingFinset P t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))).card : ℝ)
    refine ⟨∑ e ∈ S, Ko e * Real.exp (∑ l : Fin m, |νf e l|) * (card e * Ct e * Real.exp ((Nn e : ℝ) * |C₀|) *
        ((((Qd e : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ (Qd e)) * Real.exp ((Qd e : ℝ) * em)),
      Finset.sum_nonneg fun e _ => by have := hKo0 e; have := hCt0 e; positivity, ?_⟩
    intro r sw p q y hsw0 hswmin hMr hr0 hy32 hpoly hcur hlat hRj hRjup hfac hpwin hqwin
    -- the side weight is at least 16
    have hsw16 : 16 ≤ sw := by
      let Pinit := buildInitialPlan_local
        ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G)) R'
      have hwplan : additivePrefixSideWeight hmodel X G word Pinit.working ≤
          (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
        le_max_right _ _
      exact (additivePrefixSideWeight_bounds hmodel X G word Pinit.working hwplan).1.trans hswmin
    -- the real parts from band `j` on
    have hscl : ∀ l : Fin m, t.band.val ≤ l.val →
        |(flagScales (additiveChartExtension G) y l).re| ≤ r + 1 := by
      intro l hl
      rcases eq_or_lt_of_le hl with h | h
      · have hl' : l = t.band := Fin.ext h.symm
        subst hl'
        rw [abs_le]; constructor <;> linarith
      · have h1 := hlat l (Fin.lt_def.mpr h)
        have h2 : r / sw ≤ r := div_le_self hr0 (by linarith)
        linarith
    -- the inner logarithm at its fringe
    have hLo := hlowo r sw y hsw0 hswmin hr0 hy32 hlat hRj
    have hLi := hlowi r sw y hsw0 hswmin hr0 hy32 hlat hRj
    have hcl1 : cl ≤ F.coefficient (additiveOuterLeadNode hmodel G) t.band := min_le_left _ _
    have hcl2 : cl ≤ F.coefficient (primaryLead (G.primary r0)) t.band := min_le_right _ _
    have hLo' : 3 / 4 * cl * r - C₀ ≤ (outerLeadLog hmodel G y).re := by
      have h1 : C₀o ≤ C₀ := le_max_left _ _
      have h2 := mul_le_mul_of_nonneg_right hcl1 hr0
      nlinarith
    have hLi' : 3 / 4 * cl * r - C₀ ≤ (innerLeadLog G r0 y).re := by
      have h1 : C₀i ≤ C₀ := le_max_right _ _
      have h2 := mul_le_mul_of_nonneg_right hcl2 hr0
      nlinarith
    have hL : 3 / 4 * cl * r - C₀ ≤ min (outerLeadLog hmodel G y).re (innerLeadLog G r0 y).re :=
      le_min hLo' hLi'
    -- the bins are beyond the orders
    have hbin : ∀ e ∈ S, Nn e ≤ binOrderOuter X G word t.sign n' p := by
      intro e he
      have hNe : (Nn e : ℝ) ≤ Nmax := by exact_mod_cast Finset.le_sup (f := Nn) he
      unfold binOrderOuter
      apply Nat.le_floor
      have hp1 : (outerLeadLog hmodel G y).re - 1 / 4 ≤ (p : ℝ) / 16 := by
        rw [abs_le] at hpwin; linarith [hpwin.1]
      have hcl0 : 0 < 3 / 4 * cl := by positivity
      have hMr' : C₀ + 1 / 4 + Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr) ≤ 3 / 4 * cl * r := by
        have := (div_le_iff₀ hcl0).mp ((le_max_left _ _).trans hMr)
        linarith
      have hlog : Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr) ≤ (p : ℝ) / 16 := by linarith
      have hexp : 4 / 3 * ((Nmax : ℝ) + 1) / pr ≤ binAnchor p := by
        unfold binAnchor
        have hpos : 0 < 4 / 3 * ((Nmax : ℝ) + 1) / pr := by positivity
        calc 4 / 3 * ((Nmax : ℝ) + 1) / pr = Real.exp (Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr)) :=
              (Real.exp_log hpos).symm
          _ ≤ Real.exp ((p : ℝ) / 16) := Real.exp_le_exp.mpr hlog
      have h1 : (Nmax : ℝ) + 1 ≤ 3 / 4 * pr * binAnchor p := by
        have := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 3 / 4 * pr)
        have h2 : 3 / 4 * pr * (4 / 3 * ((Nmax : ℝ) + 1) / pr) = (Nmax : ℝ) + 1 := by field_simp
        linarith
      linarith
    have hbini : ∀ e ∈ S, Nn e ≤ binOrderInner X word t.sign n' q := by
      intro e he
      have hNe : (Nn e : ℝ) ≤ Nmax := by exact_mod_cast Finset.le_sup (f := Nn) he
      unfold binOrderInner
      apply Nat.le_floor
      have hp1 : (innerLeadLog G r0 y).re - 1 / 4 ≤ (q : ℝ) / 16 := by
        rw [abs_le] at hqwin; linarith [hqwin.1]
      have hcl0 : 0 < 3 / 4 * cl := by positivity
      have hMr' : C₀ + 1 / 4 + Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pri) ≤ 3 / 4 * cl * r := by
        have := (div_le_iff₀ hcl0).mp ((le_max_right _ _).trans hMr)
        linarith
      have hlog : Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pri) ≤ (q : ℝ) / 16 := by linarith
      have hexp : 4 / 3 * ((Nmax : ℝ) + 1) / pri ≤ binAnchor q := by
        unfold binAnchor
        have hpos : 0 < 4 / 3 * ((Nmax : ℝ) + 1) / pri := by positivity
        calc 4 / 3 * ((Nmax : ℝ) + 1) / pri = Real.exp (Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pri)) :=
              (Real.exp_log hpos).symm
          _ ≤ Real.exp ((q : ℝ) / 16) := Real.exp_le_exp.mpr hlog
      have h1 : (Nmax : ℝ) + 1 ≤ 3 / 4 * pri * binAnchor q := by
        have := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 3 / 4 * pri)
        have h2 : 3 / 4 * pri * (4 / 3 * ((Nmax : ℝ) + 1) / pri) = (Nmax : ℝ) + 1 := by field_simp
        linarith
      linarith
    -- the shifted arguments at band `j`
    have hsh2 : ∀ u, ‖P.shifted t.band.val u y‖ ≤ Kf * Real.exp (em * (r + 1)) := by
      intro u
      simp only [FlagPresentation.shifted, norm_mul]
      have h1 := norm_flagShiftFrom_le_of_abs (additiveChartExtension G) t.band.val (P.exponent u) y
        (by linarith) hscl
      have h3 : (∑ l : Fin m, |P.exponent u l|) ≤ em := by
        rw [hemdef, additivePrefixExponentMass]
        have hs' : (∑ l : Fin m, |additiveGeomExponent hmodel X G u l|) ≤
            ∑ t' : Fin (5 + 6 * m), ∑ l : Fin m, |additiveGeomExponent hmodel X G t' l| :=
          Finset.single_le_sum (f := fun t' => ∑ l : Fin m, |additiveGeomExponent hmodel X G t' l|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)
        have hc' : 0 ≤ ∑ u : Fin m, |chargeBaseShift hmodel G u| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        change (∑ l : Fin m, |additiveGeomExponent hmodel X G u l|) ≤ _
        linarith
      have h4 : Real.exp ((∑ l : Fin m, |P.exponent u l|) * (r + 1)) ≤ Real.exp (em * (r + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h3 (by linarith))
      rw [mul_comm Kf]
      exact mul_le_mul (h1.trans h4) (hfac u) (norm_nonneg _) (Real.exp_pos _).le
    -- per term
    show ‖∑ e ∈ S, largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart y) *
      (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) y *
        paramExtract P (tailK p q e) (fun _ => 0) t.band.val t.band.isLt.le
          (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e he => ?_
    rw [norm_mul, norm_mul]
    have hsh := norm_flagShiftFrom_le_of_abs (additiveChartExtension G) t.band.val (νf e) y
      (by linarith) hscl
    have hf : ∀ v : Fin P.count → ℂ, (∀ u, ¬ P.Early t.band.val u → v u = 0) → ‖v‖ ≤ ρ / 2 →
        AnalyticAt ℂ (tailK p q e) ((P.pointAt t.band.val y).1 + v, ((0 : ℂ), complexOrdinaryPart y)) ∧
          ‖tailK p q e ((P.pointAt t.band.val y).1 + v, ((0 : ℂ), complexOrdinaryPart y))‖ ≤
            Ct e * Real.exp (-((Nn e : ℝ) * min (outerLeadLog hmodel G y).re (innerLeadLog G r0 y).re)) := by
      intro v hv hvn
      have hall : ∀ u, ‖((P.pointAt t.band.val y).1 + v) u - (P.pointAt (t.band.val + 1) y).1 u‖ ≤ ρ := by
        intro u
        have h1 : ((P.pointAt t.band.val y).1 + v) u - (P.pointAt (t.band.val + 1) y).1 u =
            v u + ((P.pointAt t.band.val y).1 u - (P.pointAt (t.band.val + 1) y).1 u) := by
          simp only [Pi.add_apply]; ring
        rw [h1, presentation_pointAt_succ_sub P t.band.val y u]
        have hvu : ‖v u‖ ≤ ρ / 2 := (norm_le_pi_norm v u).trans hvn
        split_ifs with hu
        · exact (norm_add_le _ _).trans (by linarith [hcur u hu])
        · rw [add_zero]; linarith
      obtain ⟨hmid, hnorm⟩ := hpoly ((P.pointAt t.band.val y).1 + v, complexOrdinaryPart y) rfl hall
      have hnot : ¬ P.Early t.band.val (slotHq m) := by
        show ¬ flagFirstIndex (P.exponent (slotHq m)) < t.band.val
        rw [flagFirstIndex_slotHq hmodel X G hc]; omega
      have hslot : ((P.pointAt t.band.val y).1 + v) (slotHq m) = P.argument (slotHq m) y := by
        simp only [Pi.add_apply, hv _ hnot, add_zero, FlagPresentation.pointAt, if_neg hnot]
      have hnotQ : ¬ P.Early t.band.val (slotHQ m) := by
        show ¬ flagFirstIndex (P.exponent (slotHQ m)) < t.band.val
        rw [flagFirstIndex_slotHQ hmodel X G]; omega
      have hslotQ : ((P.pointAt t.band.val y).1 + v) (slotHQ m) = P.argument (slotHQ m) y := by
        simp only [Pi.add_apply, hv _ hnotQ, add_zero, FlagPresentation.pointAt, if_neg hnotQ]
      refine ⟨htailan p q e ((P.pointAt t.band.val y).1 + v, ((0 : ℂ), complexOrdinaryPart y))
        (additiveGeomMidRoom_subset_wideRoom hmodel X G hmid), ?_⟩
      exact hCt e he y p ((P.pointAt t.band.val y).1 + v, complexOrdinaryPart y) q hpwin hqwin hmid hnorm
        hslotQ hslot (hbin e he) (hbini e he)
    have hpe := norm_paramExtract_le_of_polydisc P hP0 (tailK p q e) t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y
      (ρ := ρ / 2) (B := Ct e * Real.exp (-((Nn e : ℝ) *
        min (outerLeadLog hmodel G y).re (innerLeadLog G r0 y).re)))
      (W := Kf * Real.exp (em * (r + 1))) (by positivity) (by have := hCt0 e; positivity) (by positivity)
      hf hsh2
    have hNe' : max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em ≤
        3 / 4 * (Nn e : ℝ) * cl := by
      have h1 : (N₀ e : ℝ) ≤ Nn e := by exact_mod_cast le_max_left _ _
      have h2 : 4 / 3 * (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / cl ≤ N₀ e :=
        Nat.le_ceil _
      have h3 := h2.trans h1
      rw [div_le_iff₀ hcl] at h3
      linarith
    exact later_tail_scalar (hKo e _ hy32) (norm_nonneg _) (norm_nonneg _) hsh (norm_nonneg _) hpe
      (by positivity) (hCt0 e) (by linarith) hρ hem0 hr0 hL hNe'

set_option maxHeartbeats 16000000 in
/-- Later transition jets at `s = σ(i) = σ(l)` (after `l`) for a primary inner clock: both optimal orders retire.
Source: `06-additive.tex:1400–1434`. -/
theorem later_jets_P2P5_proof (hmodel : IsAdditiveModel model)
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
    (hlast : t.band.val + 1 < m) (hl : (primaryLead (G.primary r0)).val < t.band.val) (hj : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hsl0 : t.band.val = flagFirstIndex (F.coefficient (primaryLead (G.primary r0)))) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  exact later_jets_P2P5_gen hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlast.le hl hj hsl0 _
    (fun Nn hNch x h0 h1 => additiveTransitionFun_P2P5_family hmodel X G word hc t hband hpres hl hj hsl0 hlast
      _ (fun c hc' => ((((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).exact_terms c).mp hc').1) Nn hNch x h0 h1)

/-- Later transition jets at `s = σ(i)` after `l` for a primary inner clock. Source: `06-additive.tex:1400–1434`. -/
theorem later_jets_P2ret_proof (hmodel : IsAdditiveModel model)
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
    (hlast : t.band.val + 1 < m) (hl : (primaryLead (G.primary r0)).val < t.band.val) (hj : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  have hssl := (inner_retirement_order_local hmodel G hc).2.2.1
  by_cases hsl : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0)))
  · exact later_jets_P2P4_proof hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlast hl hj hsl
  · exact later_jets_P2P5_proof hmodel X G word R' T seed E' hT hrooms hE t ht hband hpres hc hlast hl hj
      (by omega)

end Hilbert16.AdditiveA

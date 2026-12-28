import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBallInfiniteInner
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RetainedLogMotion
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BandModuli
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BandPhaseLog
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BinFamilyRoomCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRatioPrim
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.InnerClockSlice
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.NoEarlySlots
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.OuterLeadLower
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1P3Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1P3KernelBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1riCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1rsCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P45Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.PrefixDomainCoverage
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.RBandArgs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.SideWeightLater
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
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
/-! # The later transition jets at the replacement of the finite-anchor kernels by infinite-anchor jets -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- No small argument is early at a band `j ≤ σ(i)`. -/
theorem additiveGeom_not_early (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {j : ℕ}
    (hj : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) (t : Fin (5 + 6 * m)) :
    ¬ (additiveGeomPresentation hmodel X G).Early j t := by
  intro h
  have h1 : flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent t) < j := h
  have h2 := additiveGeom_firstIndex_ge hmodel X G t
  omega

/-- A power of a quantity at most `C e^{-c r}` (`C ≥ 1`) is an exponential of a lowered rate. -/
theorem pow_le_exp_of_le_exp {u C c r : ℝ} (hu0 : 0 ≤ u) (hC : 1 ≤ C) (hu : u ≤ C * Real.exp (-(c * r)))
    (N : ℕ) : u ^ N ≤ Real.exp (-((N : ℝ) * (c * r - Real.log C))) := by
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  have h1 : u ^ N ≤ (C * Real.exp (-(c * r))) ^ N := pow_le_pow_left₀ hu0 hu N
  have h2 : C * Real.exp (-(c * r)) = Real.exp (Real.log C - c * r) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hC0]
  refine h1.trans (le_of_eq ?_)
  rw [h2, ← Real.exp_nat_mul]
  congr 1
  ring

set_option maxHeartbeats 16000000 in
/-- Later transition jets at `j = r = s < l` for a primary inner clock: in the outer bins, the family transition of the
infinite-anchor kernels of a finite order `Nn`, plus the extraction of the difference with the fringe kernels, which is
`O(max(|ζ₀|, |ζ₁|)^{Nn} + |Q|^{-Nn})` at the actual arguments of the band (no argument is early there).
Source: `06-additive.tex:1385–1400`; `07-regular.tex:478–509,535–557`. -/
theorem later_jets_P1ret_anchor_proof (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hlast : t.band.val + 1 < m)
    (hrl : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))) < (primaryLead (G.primary r0)).val)
    (hj : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0)))) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word'
          (additiveTransitionFun hmodel X G word t ((additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht).terms)
          ((T.test i).input z)‖ ≤
        K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  set P := additiveGeomPresentation hmodel X G with hPdef
  have hP0 : 0 < P.count := by show 0 < 5 + 6 * m; omega
  set n' := additiveCharge hmodel G t.prefixValues with hn'
  set tr := (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').truncation t ht
    with htr
  set S := largeTermIndex X word t.sign n' with hSdef
  set em := additivePrefixExponentMass hmodel X G with hemdef
  have hem0 : 0 ≤ em := additivePrefixExponentMass_nonneg hmodel X G
  have hρo := additiveOrdRadius_pos X G
  have hord := inner_retirement_order_local hmodel G hc
  obtain ⟨_, _, _, hsr, hsl⟩ := hord
  have hjs : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
    have := hsl (by omega); omega
  have hjm : t.band.val ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) := by omega
  have hjl : t.band.val + 1 ≤ (primaryLead (G.primary r0)).val := by omega
  have hQsub : additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) t.sign ⊆
      additiveInnerRoom X.threshold X.angle t.sign := additiveInnerRoom_threeQuarters_subset X t.sign
  have hnoE : ∀ u, ¬ P.Early t.band.val u := fun u => additiveGeom_not_early hmodel X G hjs.le u
  have hHQ : ∀ j' : ℕ, j' ≤ t.band.val → ¬ P.Early j' (slotHQ m) :=
    fun j' hj' => additiveGeom_not_early hmodel X G (by omega) _
  have hRho0 : ¬ P.Early t.band.val (slotRho m) := hnoE _
  have hpt : ∀ (j' : ℕ) (y : ComplexSpace (n + k)) (u : Fin P.count),
      ¬ P.Early j' u → (P.pointAt j' y).1 u = P.argument u y := by
    intro j' y u hu
    simp only [FlagPresentation.pointAt]
    exact if_neg hu
  have hgeomPt : ∀ y : ComplexSpace (n + k), P.pointAt t.band.val y = additiveGeomPoint hmodel X G y := by
    intro y
    refine Prod.ext (funext fun u => hpt _ y u (hnoE u)) rfl
  let νf : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) →
      Space m := fun e => largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2
  let Qd : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => P.matchDegree t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))
  -- the two rates: the outer logarithm and the profile ratios
  obtain ⟨hcl, C₀, hlow⟩ := outerLeadLog_re_lower hmodel X G word R' t.band hjs
  set cl := F.coefficient (additiveOuterLeadNode hmodel G) t.band with hcldef
  obtain ⟨Mz, Cz0, cz, hcz, hzeta⟩ := additive_rBand_smallArgs hmodel X G word R' hc t.sign hrl t.band hj
  obtain ⟨Cz, hCz1, hCzle⟩ : ∃ Cz : ℝ, 1 ≤ Cz ∧ Cz0 ≤ Cz := ⟨max Cz0 1, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨cl2, hcl2def⟩ : ∃ cl2 : ℝ, cl2 = 4 / 3 * cz := ⟨_, rfl⟩
  have hcl2 : 0 < cl2 := by rw [hcl2def]; positivity
  obtain ⟨clm, hclm, hclmcl, hclmcl2⟩ : ∃ clm : ℝ, 0 < clm ∧ clm ≤ cl ∧ clm ≤ cl2 :=
    ⟨min cl cl2, lt_min hcl hcl2, min_le_left _ _, min_le_right _ _⟩
  let N₀ : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => ⌈4 / 3 * (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / clm⌉₊
  let Nb : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => tr.terms.sup fun c => max
      (matchesBoundAux P (t.band.val + 1) t.band.isLt
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1))
      (matchesBoundAux P (t.band.val + 1) t.band.isLt
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) + 1))
  let Nn : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => max (N₀ e) (Nb e)
  have hNch : ∀ e ∈ S, ∀ c ∈ tr.terms,
      matchesBoundAux P (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e))
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nn e ∧
        matchesBoundAux P (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e))
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r0))) + 1) ≤ Nn e := by
    intro e _ c hc'
    have h := Finset.le_sup (f := fun c => max
      (matchesBoundAux P (t.band.val + 1) t.band.isLt
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1))
      (matchesBoundAux P (t.band.val + 1) t.band.isLt
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) + 1))) hc'
    have h2 : Nb e ≤ Nn e := le_max_right _ _
    exact ⟨(le_max_left _ _).trans (h.trans h2), (le_max_right _ _).trans (h.trans h2)⟩
  -- the comparison of the fringe kernels with the infinite-anchor kernels
  have hcmp : ∀ e : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))),
      ∃ C κc : ℝ, 0 ≤ C ∧ 0 ≤ κc ∧ (e ∈ S →
        ∀ (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) (p : ℤ),
          (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G →
          y ∈ additiveFringeRoomPrim hmodel X G t.sign p →
          y.2.1 ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) t.sign →
          ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ < X.radius / 2 →
          ‖invClockQ hmodel X G (y.1, y.2.2)‖ ≤ 4 / binAnchor p →
          Nn e ≤ binOrderOuter X G word t.sign n' p →
          ‖additivePrefix_largeFringeKernel hmodel X G word t.sign n' e.1 r0 (logChoiceUnitCount e.2.1)
              (logChoiceUnitCount e.2.2) p y -
            additiveInfiniteInner hmodel X G r0 word t.sign n' e.1 (logChoiceUnitCount e.2.1)
              (logChoiceUnitCount e.2.2) (Nn e) y‖ ≤
          C * (1 + ‖y.1‖) ^ κc *
            (max ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 0‖
                ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 1‖ ^ (Nn e) + (binAnchor p)⁻¹ ^ (Nn e))) := by
    intro e
    by_cases he : e ∈ S
    · obtain ⟨C, κc, h1, h2, h⟩ := additiveFringe_infiniteInner_bound hmodel X G hc word t.sign n'
        e.1 (Finset.mem_sigma.mp he).1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e)
      exact ⟨C, κc, h1, h2, fun _ => h⟩
    · exact ⟨0, 0, le_rfl, le_rfl, fun h => absurd h he⟩
  choose Cc κc hCc0 hκc0 hcmpb using hcmp
  -- the remainders
  let Dk : ℤ → (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) →
      (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ := fun p e y =>
    additivePrefix_largeFringeKernel hmodel X G word t.sign n' e.1 r0 (logChoiceUnitCount e.2.1)
        (logChoiceUnitCount e.2.2) p y -
      additiveInfiniteInner hmodel X G r0 word t.sign n' e.1 (logChoiceUnitCount e.2.1)
        (logChoiceUnitCount e.2.2) (Nn e) y
  have hDan : ∀ p e, AnalyticOnNhd ℂ (Dk p e) (additiveFringeRoomPrim hmodel X G t.sign p) :=
    fun p e y hy =>
      ((additivePrefix_largeFringeKernel_room hmodel X G word t.sign n' e.1 r0 _ _ p).2 y hy).sub
        (analyticOnNhd_additiveInfiniteInner_innerRoom hmodel X G r0 word t.sign n' e.1 _ _ _ y ⟨hy.1, hy.2.1⟩)
  let rem : ℤ → ComplexSpace (n + k) → ℂ := fun p x =>
    ∑ e ∈ S, largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
      (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) x *
        paramExtract P (Dk p e) (chartClock0Val G) t.band.val t.band.isLt.le
          (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) x)
  have hUopen : IsOpen {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧ y.2.1 ∈ additiveInnerRoom X.threshold X.angle t.sign} :=
    ((isOpen_additiveGeomRoom_aux hmodel X G (1 / 8) X.radius (by norm_num)).preimage
      (continuous_fst.prodMk continuous_snd.snd)).inter
      ((isOpen_additiveInnerRoom_local X.threshold X.angle t.sign).preimage continuous_snd.fst)
  have hqan : AnalyticOnNhd ℂ (chartClock0Val G) {x | complexOrdinaryPart x ∈ additiveGeomOrdDomain X G} :=
    fun x hx => analyticAt_chartClock0Val G ((additiveGeomOrdDomain_subset_target X G hx).1.1)
  obtain ⟨LlQ, hLlQ0, hLlQ⟩ := nodeScaleLog_lipschitz_retained X G t.band.val (additiveOuterLeadNode hmodel G)
    (by omega)
  have hLQlip : ∀ x₀ x : ComplexSpace (n + k),
      complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
      ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ ≤ LlQ * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
        ∑ l : Fin m, if t.band.val ≤ l.val then
          ‖flagScales (additiveChartExtension G) x l - flagScales (additiveChartExtension G) x₀ l‖ else 0) := by
    intro x₀ x h₀ h₁
    have h := hLlQ x₀ x h₀ h₁
    have heq : outerLeadLog hmodel G x - outerLeadLog hmodel G x₀ =
        nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x -
          nodeScaleLog (additiveChartExtension G) (additiveOuterLeadNode hmodel G) x₀ := by
      simp only [outerLeadLog]; ring
    rw [heq]; exact h
  have hroomBand : ∀ (x : ComplexSpace (n + k)) (p : ℤ),
      (((P.pointAt t.band.val x).1, complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G) →
      (((P.pointAt (t.band.val + 1) x).1, complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G) →
      chartClock0Val G x ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) t.sign →
      ‖chartClock0Val G x‖ < 3 / 5 * Real.exp (outerLeadLog hmodel G x).re →
      |16 * (outerLeadLog hmodel G x).re - p| ≤ 4 →
      ((P.pointAt t.band.val x).1, (chartClock0Val G x, complexOrdinaryPart x)) ∈
        additiveFringeRoomPrim hmodel X G t.sign p := by
    intro x p h0 h1 hq hq35 hwin
    have hgeomθ := (invClockInner_eq_inv_of_late hmodel X G hc (t.band.val + 1) (by omega) x
      (P.pointAt (t.band.val + 1) x).1 (fun u hu => hpt _ x u hu)).1
    have hθ : ‖additiveThetaInner G (additiveGeomPoint hmodel X G x)‖ < 1 / 8 := by
      rw [← hgeomθ]; exact h1.2.2.1
    have hanchor : ‖chartClock0Val G x‖ < binAnchor p := by
      have hw2 : (outerLeadLog hmodel G x).re - 1 / 4 ≤ (p : ℝ) / 16 := by
        rw [abs_le] at hwin; linarith [hwin.1]
      have he : 3 / 4 * Real.exp (outerLeadLog hmodel G x).re ≤ binAnchor p := by
        unfold binAnchor
        have h1 : Real.exp ((outerLeadLog hmodel G x).re - 1 / 4) ≤ Real.exp ((p : ℝ) / 16) :=
          Real.exp_le_exp.mpr hw2
        have h2 : 3 / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
        have h3 : Real.exp ((outerLeadLog hmodel G x).re - 1 / 4) =
            Real.exp (outerLeadLog hmodel G x).re * Real.exp (-(1 / 4 : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
        have hE0 := Real.exp_pos (outerLeadLog hmodel G x).re
        nlinarith
      have hE0 := Real.exp_pos (outerLeadLog hmodel G x).re
      linarith
    exact ⟨h0, hQsub hq, hanchor, additiveFringeRatio_primary hmodel X G hc x p _ h0
      (hpt _ x _ hRho0) hθ hwin⟩
  refine later_jets_of_binned_family_room_fun hmodel X G word R' T hrooms t ht hlast.le
    (additiveTransitionFun hmodel X G word t tr.terms) S νf
    (fun e => largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun _ e => additiveInfiniteInner hmodel X G r0 word t.sign n' e.1
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
    (outerLeadLog hmodel G) (chartClock0Val G) hqan
    (fun _ => {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧
      y.2.1 ∈ additiveInnerRoom X.threshold X.angle t.sign}) (fun _ => hUopen)
    (fun r y => chartClock0Val G y ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) t.sign ∧
      ‖chartClock0Val G y‖ < 3 / 5 * Real.exp (outerLeadLog hmodel G y).re ∧
      (∀ v : Fin m, t.band ≤ v → ‖flagScales (additiveChartExtension G) y v‖ ≤ (2 + r) ^ 2) ∧
      (∀ l : Fin m, t.band ≤ l → l ∉ Set.range F.freeNode →
        |(nodeScaleLog (additiveChartExtension G) l y).im| ≤ 5 / 2))
    ?hgood ?han ⟨LlQ, hLlQ0, hLQlip⟩
    (fun e he => Set.mem_union_right _
      ⟨r0, t.sign, n', e.1, e.2.1, e.2.2, hc, (Finset.mem_sigma.mp he).1, rfl⟩)
    (fun e => analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun _ e => analyticOnNhd_additiveInfiniteInner_innerRoom hmodel X G r0 word t.sign n' e.1 _ _ _)
    ?hkbd
    (fun e he => laterTermLoss_le_sideWeight hmodel X G word R' t ht _
      (largeTerm_count_le hmodel X G word hc t e he))
    ?hroom rem ?hremAn ?hremBd ?hid
  case han =>
    intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  case hkbd =>
    intro Y e _
    obtain ⟨M, c, hM, hc0, hb⟩ := exists_additiveInfiniteInner_bound hmodel X G r0 word t.sign n' e.1
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e)
    refine ⟨M * (1 + max Y 0) ^ c, mul_nonneg hM (Real.rpow_nonneg (by linarith [le_max_right Y 0]) _), ?_⟩
    intro y p y' _ _ hmid _ hnorm _ hg _
    obtain ⟨r', hg'⟩ := hg
    refine (hb (y'.1, (chartClock0Val G y, y'.2)) hmid hg'.1).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM
    exact Real.rpow_le_rpow (by positivity) (by linarith [le_max_left Y 0]) hc0
  case hroom =>
    refine ⟨0, fun ρ hρ hρ1 r sw p y _ _ _ _ _ hpoly hcur _ _ _ _ hg => ?_⟩
    have hq : chartClock0Val G y ∈ additiveInnerRoom X.threshold X.angle t.sign := hQsub hg.1
    refine ⟨⟨?_, hq⟩, ⟨?_, hq⟩, fun y' hy'2 hy'd hy'l => ⟨?_, hq⟩⟩
    · refine additiveGeomMidRoom_subset_wideRoom hmodel X G (hpoly _ rfl fun u => ?_)
      rw [presentation_pointAt_succ_sub P t.band.val y u]
      split_ifs with hu
      · exact (hcur u hu).trans (by linarith)
      · rw [norm_zero]; exact hρ.le
    · refine additiveGeomMidRoom_subset_wideRoom hmodel X G (hpoly _ rfl fun u => ?_)
      rw [sub_self, norm_zero]; exact hρ.le
    · refine additiveGeomMidRoom_subset_wideRoom hmodel X G (hpoly y' hy'2 fun u => ?_)
      by_cases hu : P.Early (t.band.val + 1) u
      · exact hy'd u hu
      · rw [hy'l u hu, sub_self, norm_zero]; exact hρ.le
  case hid =>
    intro x _ hgx h0 h1
    obtain ⟨r', hg⟩ := hgx
    rw [additiveTransitionFun_P1P3_family hmodel X G word hc t hband hpres hrl hj hlast tr.terms
      (fun c hc' => ((tr.exact_terms c).mp hc').1) Nn hNch x h0 h1
      (fun p hp => hroomBand x p h0 h1 hg.1 hg.2.1 (abs_sub_le_of_binBump_ne_zero hp)) (hQsub hg.1)]
  case hremAn =>
    intro p x hx32 hgx hwin h0 h1 _ _
    obtain ⟨r', hg⟩ := hgx
    have hgeom : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith) hx32
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hgeom).1.1.1.1.1
    have hband0 := hroomBand x p h0 h1 hg.1 hg.2.1 hwin
    refine Finset.analyticAt_fun_sum _ fun e _ => ?_
    refine (analyticAt_comp_of (analyticAt_complexOrdinaryPart_local x)
      (analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 _ hgeom)).mul
      ((analyticAt_flagShiftFrom_local _ _ _ hE).mul ?_)
    exact analyticAt_paramExtract P (hDan p e) _ _ _ hgeom (hqan x hgeom) hband0
  case hgood =>
    obtain ⟨Lg, hLg0, hmot⟩ := chartClock0Val_motion_primary X G r0 hc t.band.val (by omega)
    obtain ⟨Hc, hHc, hcov⟩ :=
      additive_band_prefixDomain_coverage hmodel X G word R' T hrooms t.sign t.band hband
    obtain ⟨Hmod, hHmod, hmod⟩ :=
      additive_bandFringe_moduli hmodel X G word R' T hrooms t.sign t.band 0 1 1 one_pos
    obtain ⟨Hph, hHph, hph⟩ := additive_bandFringe_logPhase hmodel X G word R' T hrooms t.sign t.band
    have hLip : ∀ l : Fin m, ∃ L : ℝ, 0 ≤ L ∧ (t.band.val ≤ flagFirstIndex (F.coefficient l) →
        ∀ x₀ x : ComplexSpace (n + k),
          complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
          complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) →
          ‖nodeScaleLog (additiveChartExtension G) l x - nodeScaleLog (additiveChartExtension G) l x₀‖ ≤
            L * (‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
              ∑ l' : Fin m, if t.band.val ≤ l'.val then
                ‖flagScales (additiveChartExtension G) x l' - flagScales (additiveChartExtension G) x₀ l'‖
              else 0)) := by
      intro l
      by_cases h : t.band.val ≤ flagFirstIndex (F.coefficient l)
      · obtain ⟨L, hL0, hL⟩ := nodeScaleLog_lipschitz_retained X G t.band.val l h
        exact ⟨L, hL0, fun _ => hL⟩
      · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
    choose Ll hLl0 hLl using hLip
    set Ls : ℝ := ∑ l : Fin m, Ll l with hLsdef
    have hLs0 : 0 ≤ Ls := Finset.sum_nonneg fun l _ => hLl0 l
    have hLle : ∀ l, Ll l ≤ Ls := fun l =>
      Finset.single_le_sum (f := Ll) (fun l _ => hLl0 l) (Finset.mem_univ l)
    refine ⟨min (1 / (8 * (Lg + 1))) (min (1 / (64 * (LlQ + 1))) (1 / (2 * (Ls + 1)))),
      ⟨Hc.comparisons ++ (Hmod.comparisons ++ Hph.comparisons)⟩, by positivity, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact hHc e h
      · rcases List.mem_append.mp h with h' | h'
        · exact hHmod e h'
        · exact hHph e h'
    · intro i' z hz hready y hy32 hmotion
      have hrc : Hc.Ready (T.test i').path z.re := fun e he => hready e (List.mem_append_left _ he)
      have hrm : Hmod.Ready (T.test i').path z.re :=
        fun e he => hready e (List.mem_append_right _ (List.mem_append_left _ he))
      have hrp : Hph.Ready (T.test i').path z.re :=
        fun e he => hready e (List.mem_append_right _ (List.mem_append_right _ he))
      have hmotA := hmotion.trans (min_le_left _ _)
      have hmotB := hmotion.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hmotC := hmotion.trans ((min_le_right _ _).trans (min_le_right _ _))
      set x₀ := (T.test i').input z with hx₀def
      set mot := ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ +
        ∑ l : Fin m, (if t.band.val ≤ l.val then ‖flagScales (additiveChartExtension G) y l -
          flagScales (additiveChartExtension G) x₀ l‖ else 0) with hmotdef
      have hsum0 : 0 ≤ ∑ l : Fin m, (if t.band.val ≤ l.val then ‖flagScales (additiveChartExtension G) y l -
          flagScales (additiveChartExtension G) x₀ l‖ else 0) :=
        Finset.sum_nonneg fun l _ => by split_ifs <;> positivity
      have hmotHalf : mot ≤ 1 / 2 := by
        have h1 : 1 / (2 * (Ls + 1)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      obtain ⟨hdom, hball0⟩ := hcov i' z hz.1 hrc
      have hdom' : chartClock0Val G x₀ ∈ additiveInnerRoom X.threshold X.angle t.sign ∧
          chartClock0Val G x₀ ∈ additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) t.sign ∧
          ‖chartClock0Val G x₀‖ < (1 / 2) * Real.exp (outerLeadLog hmodel G x₀).re := by
        unfold additivePrefixDomain at hdom
        simp only [hc] at hdom
        rw [if_pos hjm] at hdom
        exact ⟨hdom.2.1, hdom.2.2.1, hdom.2.2.2.1⟩
      obtain ⟨hin0, hmargin, hq0⟩ := hdom'
      have hx₀ : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) :=
        Metric.ball_subset_ball (by linarith) hball0
      have hd := hmot x₀ y hx₀ hy32
      have hlt : ‖chartClock0Val G y - chartClock0Val G x₀‖ < 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hmotA hLg0
        have h2 : Lg * (1 / (8 * (Lg + 1))) < 1 / 2 := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      refine ⟨additiveInnerRoom_ball_half_subset X t.sign hmargin
        (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt), ?_, ?_, ?_⟩
      · -- the inner clock stays below `3/5` of the outer exponential
        have hLm : ‖outerLeadLog hmodel G y - outerLeadLog hmodel G x₀‖ ≤ 1 / 64 := by
          refine (hLQlip _ y hx₀ hy32).trans ?_
          have h1 := mul_le_mul_of_nonneg_left hmotB hLlQ0
          have h2 : LlQ * (1 / (64 * (LlQ + 1))) ≤ 1 / 64 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith
        have hqm' : ‖chartClock0Val G y‖ ≤ ‖chartClock0Val G x₀‖ + 1 / 8 := by
          have := norm_sub_norm_le (chartClock0Val G y) (chartClock0Val G x₀)
          have h3 : Lg * (1 / (8 * (Lg + 1))) ≤ 1 / 8 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          have h1 := mul_le_mul_of_nonneg_left hmotA hLg0
          linarith
        have hq1 : 1 < ‖chartClock0Val G x₀‖ := by
          have h1 := hin0.1
          have h2 := Complex.re_le_norm (chartClock0Val G x₀)
          linarith [X.threshold_large]
        have hre : (outerLeadLog hmodel G x₀).re ≤ (outerLeadLog hmodel G y).re + 1 / 64 := by
          have h1 := (Complex.abs_re_le_norm (outerLeadLog hmodel G y - outerLeadLog hmodel G x₀)).trans hLm
          rw [Complex.sub_re] at h1
          linarith [(abs_le.mp h1).1]
        have he64 : Real.exp (1 / 64 : ℝ) ≤ 64 / 63 := by
          have hx : 63 / 64 ≤ Real.exp (-(1 / 64 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 64 : ℝ))]
          have hprod : Real.exp (1 / 64 : ℝ) * Real.exp (-(1 / 64 : ℝ)) = 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 64 : ℝ)]
        have hE : Real.exp (outerLeadLog hmodel G x₀).re ≤ 64 / 63 * Real.exp (outerLeadLog hmodel G y).re := by
          calc Real.exp (outerLeadLog hmodel G x₀).re ≤ Real.exp ((outerLeadLog hmodel G y).re + 1 / 64) :=
                Real.exp_le_exp.mpr hre
            _ = Real.exp (outerLeadLog hmodel G y).re * Real.exp (1 / 64) := Real.exp_add _ _
            _ ≤ Real.exp (outerLeadLog hmodel G y).re * (64 / 63) :=
                mul_le_mul_of_nonneg_left he64 (Real.exp_pos _).le
            _ = 64 / 63 * Real.exp (outerLeadLog hmodel G y).re := by ring
        linarith
      · -- the scales from `j` on
        obtain ⟨hscale, hM0, hZj, hdecr, -, -, -, -⟩ := hmod i' z hz hrm
        have hRe : (flagScales (additiveChartExtension G) x₀ t.band).re =
            (((T.test i').geometry.determination t.sign t.band).scale t.band z).re := by rw [hscale t.band]
        have hr0 : 0 ≤ (((T.test i').geometry.determination t.sign t.band).scale t.band z).re := by
          rw [← hRe]; exact hM0
        intro v hv
        have hv0 : ‖flagScales (additiveChartExtension G) x₀ v‖ ≤
            (1 + (((T.test i').geometry.determination t.sign t.band).scale t.band z).re) ^ 2 := by
          rcases eq_or_lt_of_le hv with h | h
          · rw [← h, ← hRe]; exact hZj
          · have := hdecr t.band v le_rfl h
            rw [one_mul] at this
            rw [← hRe]; linarith [hZj]
        have hvm : ‖flagScales (additiveChartExtension G) y v - flagScales (additiveChartExtension G) x₀ v‖ ≤ 1 / 2 := by
          have hle : (if t.band.val ≤ v.val then ‖flagScales (additiveChartExtension G) y v -
              flagScales (additiveChartExtension G) x₀ v‖ else 0) ≤
              ∑ l : Fin m, (if t.band.val ≤ l.val then ‖flagScales (additiveChartExtension G) y l -
                flagScales (additiveChartExtension G) x₀ l‖ else 0) :=
            Finset.single_le_sum (f := fun l : Fin m => if t.band.val ≤ l.val then
                ‖flagScales (additiveChartExtension G) y l - flagScales (additiveChartExtension G) x₀ l‖ else 0)
              (fun l _ => by split_ifs <;> positivity) (Finset.mem_univ v)
          rw [if_pos (show t.band.val ≤ v.val from hv)] at hle
          have := norm_nonneg (complexOrdinaryPart y - complexOrdinaryPart x₀)
          linarith
        have := norm_sub_norm_le (flagScales (additiveChartExtension G) y v) (flagScales (additiveChartExtension G) x₀ v)
        nlinarith
      · -- the phases of the dependent logarithms from `j` on
        intro l hl hlnf
        have h2 := hph i' z hz hrp l hl hlnf
        have hlj : t.band.val ≤ flagFirstIndex (F.coefficient l) := by
          have := (dependent_coeff_pos_local hlnf).2
          have : t.band.val ≤ l.val := hl
          omega
        have h3 := hLl l hlj x₀ y hx₀ hy32
        have h4 : Ll l * mot ≤ 1 / 2 := by
          have h5 : Ls * (1 / (2 * (Ls + 1))) ≤ 1 / 2 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          have h6 := mul_le_mul_of_nonneg_left hmotC (hLl0 l)
          have h7 := mul_le_mul_of_nonneg_right (hLle l) (by positivity : (0 : ℝ) ≤ 1 / (2 * (Ls + 1)))
          linarith
        have h8 := (Complex.abs_im_le_norm (nodeScaleLog (additiveChartExtension G) l y -
          nodeScaleLog (additiveChartExtension G) l x₀)).trans (h3.trans h4)
        rw [Complex.sub_im] at h8
        have := abs_sub_abs_le_abs_sub (nodeScaleLog (additiveChartExtension G) l y).im
          (nodeScaleLog (additiveChartExtension G) l x₀).im
        linarith
  case hremBd =>
    set Nmax : ℕ := S.sup Nn with hNmax
    have hprop := propOuter_pos X G word t.sign n'
    set pr := propOuter X G word t.sign n' with hpr
    refine ⟨max Mz ((C₀ + 1 / 4 + Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr)) / (3 / 4 * cl)),
      fun ρ Kf hρ hρ1 hKf1 => ?_⟩
    have hob : ∀ e : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))),
        ∃ Ko : ℝ, 0 ≤ Ko ∧ ∀ w ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G),
          ‖largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 w‖ ≤ Ko := by
      intro e
      have hsub : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
          additiveGeomOrdDomain X G :=
        Metric.closedBall_subset_ball (by linarith)
      obtain ⟨C, hC⟩ := (isCompact_closedBall (complexify b)
        (3 / 2 * additiveOrdRadius X G)).exists_bound_of_continuousOn
        ((analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2).continuousOn.mono hsub)
      exact ⟨max C 0, le_max_right _ _,
        fun w hw => (hC w (Metric.ball_subset_closedBall hw)).trans (le_max_left _ _)⟩
    choose Ko hKo0 hKo using hob
    let Ct : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℝ :=
      fun e => Cc e * (1 + (Kf + 2)) ^ κc e
    have hCt0 : ∀ e, 0 ≤ Ct e := fun e => mul_nonneg (hCc0 e) (Real.rpow_nonneg (by linarith) _)
    let card : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℝ :=
      fun e => ((matchingFinset P t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))).card : ℝ)
    refine ⟨∑ e ∈ S, (Ko e * Real.exp (∑ l : Fin m, |νf e l|) * (card e * Ct e * Real.exp (((Nn e : ℕ) : ℝ) * |Real.log Cz|) *
        ((((Qd e : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ (Qd e)) * Real.exp ((Qd e : ℝ) * em)) +
        Ko e * Real.exp (∑ l : Fin m, |νf e l|) * (card e * Ct e * Real.exp (((Nn e : ℕ) : ℝ) * |C₀ + 1 / 4|) *
        ((((Qd e : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ (Qd e)) * Real.exp ((Qd e : ℝ) * em))),
      Finset.sum_nonneg fun e _ => by
        have hb0 : 0 ≤ (((Qd e : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ (Qd e) :=
          pow_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)
            (add_nonneg (div_nonneg (by linarith) hρ.le) zero_le_one)) _
        have hc0 : 0 ≤ card e := Nat.cast_nonneg _
        have hk : 0 ≤ Ko e * Real.exp (∑ l : Fin m, |νf e l|) := mul_nonneg (hKo0 e) (Real.exp_pos _).le
        exact add_nonneg
          (mul_nonneg hk (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc0 (hCt0 e)) (Real.exp_pos _).le) hb0)
            (Real.exp_pos _).le))
          (mul_nonneg hk (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc0 (hCt0 e)) (Real.exp_pos _).le) hb0)
            (Real.exp_pos _).le)), ?_⟩
    intro r sw p y hsw0 hswmin hMr hr0 hy32 hpoly hcur hlat hRj hRjup hfac hpwin hg
    obtain ⟨hqroom, hq35, hZb, hIm⟩ := hg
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
    -- the outer logarithm at its fringe and the outer orders below the bin order
    have hL := hlow r sw y hsw0 hswmin hr0 hy32 hlat hRj
    have hbinN : ∀ e ∈ S, Nn e ≤ binOrderOuter X G word t.sign n' p := by
      intro e he
      have hNe : (Nn e : ℝ) ≤ Nmax := by exact_mod_cast Finset.le_sup (f := Nn) he
      unfold binOrderOuter
      apply Nat.le_floor
      have hp1 : (outerLeadLog hmodel G y).re - 1 / 4 ≤ (p : ℝ) / 16 := by
        rw [abs_le] at hpwin; linarith [hpwin.1]
      have hcl0 : 0 < 3 / 4 * cl := by positivity
      have hMr' : C₀ + 1 / 4 + Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr) ≤ 3 / 4 * cl * r := by
        have := (div_le_iff₀ hcl0).mp ((le_max_right _ _).trans hMr)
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
    have hanchorInv : ∀ N : ℕ, (binAnchor p)⁻¹ ^ N ≤ Real.exp (-((N : ℝ) * ((outerLeadLog hmodel G y).re - 1 / 4))) := by
      intro N
      have hp1 : (outerLeadLog hmodel G y).re - 1 / 4 ≤ (p : ℝ) / 16 := by
        rw [abs_le] at hpwin; linarith [hpwin.1]
      have h1 : (binAnchor p)⁻¹ ≤ Real.exp (-((outerLeadLog hmodel G y).re - 1 / 4)) := by
        unfold binAnchor
        rw [← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith)
      calc (binAnchor p)⁻¹ ^ N ≤ (Real.exp (-((outerLeadLog hmodel G y).re - 1 / 4))) ^ N :=
            pow_le_pow_left₀ (inv_nonneg.mpr (binAnchor_pos p).le) h1 N
        _ = Real.exp (-((N : ℝ) * ((outerLeadLog hmodel G y).re - 1 / 4))) := by
            rw [← Real.exp_nat_mul]; ring_nf
    -- the band point is the geometric point, in the middle room
    have hall : ∀ u, ‖(P.pointAt t.band.val y).1 u - (P.pointAt (t.band.val + 1) y).1 u‖ ≤ ρ := by
      intro u
      rw [presentation_pointAt_succ_sub P t.band.val y u]
      split_ifs with hu
      · exact (hcur u hu).trans (by linarith)
      · rw [norm_zero]; exact hρ.le
    have hmidP := hpoly ((P.pointAt t.band.val y).1, complexOrdinaryPart y) rfl hall
    have hpair : ((P.pointAt t.band.val y).1, complexOrdinaryPart y) = additiveGeomPoint hmodel X G y := by
      rw [← hgeomPt y]; exact Prod.ext rfl rfl
    have hmidG : additiveGeomPoint hmodel X G y ∈ additiveGeomMidRoom hmodel X G := by
      rw [← hpair]; exact hmidP.1
    -- the profile ratios at the band point
    obtain ⟨hζball, hζmax⟩ := hzeta r sw y hsw0 hswmin ((le_max_left _ _).trans hMr) hy32 hmidG hlat hRj hZb hIm
      (hQsub hqroom)
    have hζmax' : max ‖additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G y) 0‖
        ‖additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G y) 1‖ ≤ Cz * Real.exp (-(cz * r)) :=
      hζmax.trans (mul_le_mul_of_nonneg_right hCzle (Real.exp_pos _).le)
    have hpowζ := fun N : ℕ => pow_le_exp_of_le_exp (le_max_of_le_left (norm_nonneg _)) hCz1 hζmax' N
    -- per term
    show ‖∑ e ∈ S, largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart y) *
      (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) y *
        paramExtract P (Dk p e) (chartClock0Val G) t.band.val t.band.isLt.le
          (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e he => ?_
    rw [norm_mul, norm_mul]
    have hsh := norm_flagShiftFrom_le_of_abs (additiveChartExtension G) t.band.val (νf e) y
      (by linarith) hscl
    have hf : ∀ v : Fin P.count → ℂ, (∀ u, ¬ P.Early t.band.val u → v u = 0) → ‖v‖ ≤ ρ / 2 →
        AnalyticAt ℂ (Dk p e) ((P.pointAt t.band.val y).1 + v, (chartClock0Val G y, complexOrdinaryPart y)) ∧
          ‖Dk p e ((P.pointAt t.band.val y).1 + v, (chartClock0Val G y, complexOrdinaryPart y))‖ ≤
            Ct e * (Real.exp (-(((Nn e : ℕ) : ℝ) * (cz * r - Real.log Cz))) +
              Real.exp (-(((Nn e : ℕ) : ℝ) * ((outerLeadLog hmodel G y).re - 1 / 4)))) := by
      intro v hv _
      have hv0 : v = 0 := funext fun u => hv u (hnoE u)
      subst hv0
      rw [add_zero]
      obtain ⟨hmid, hnorm⟩ := hmidP
      have hwide := additiveGeomMidRoom_subset_wideRoom hmodel X G hmid
      have h1w : ((P.pointAt (t.band.val + 1) y).1, complexOrdinaryPart y) ∈ additiveGeomWideRoom hmodel X G :=
        additiveGeomMidRoom_subset_wideRoom hmodel X G
          (hpoly _ rfl (fun u => by rw [sub_self, norm_zero]; exact hρ.le)).1
      have hroomP := hroomBand y p hwide h1w hqroom hq35 hpwin
      have hslotQ : (P.pointAt t.band.val y).1 (slotHQ m) = P.argument (slotHQ m) y := hpt _ y _ (hHQ _ le_rfl)
      have hiQ := norm_invClockQ_le_of_actual hmodel X G y p _ hmid hslotQ hpwin
      have hsa : ‖additiveSmallArgs hmodel X G ((P.pointAt t.band.val y).1, complexOrdinaryPart y)‖ <
          X.radius / 2 := by rw [hpair]; exact hζball
      have hmaxeq : max ‖additiveSmallArgs hmodel X G ((P.pointAt t.band.val y).1, complexOrdinaryPart y) 0‖
          ‖additiveSmallArgs hmodel X G ((P.pointAt t.band.val y).1, complexOrdinaryPart y) 1‖ =
          max ‖additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G y) 0‖
            ‖additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G y) 1‖ := by rw [hpair]
      refine ⟨hDan p e _ hroomP, ?_⟩
      have hb := hcmpb e he ((P.pointAt t.band.val y).1, (chartClock0Val G y, complexOrdinaryPart y)) p
        hmid hroomP hqroom hsa hiQ (hbinN e he)
      refine hb.trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (hCc0 e))
        (add_le_add ?_ (hanchorInv (Nn e)))
        (add_nonneg (pow_nonneg (le_max_of_le_left (norm_nonneg _)) _)
          (pow_nonneg (inv_nonneg.mpr (binAnchor_pos p).le) _)) (hCt0 e)
      · exact Real.rpow_le_rpow (by positivity) (by linarith) (hκc0 e)
      · rw [hmaxeq]; exact hpowζ (Nn e)
    have hpe := norm_paramExtract_le_of_polydisc_param P hP0 (Dk p e) (chartClock0Val G) t.band.val
      t.band.isLt.le (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y
      (ρ := ρ / 2) (B := Ct e * (Real.exp (-(((Nn e : ℕ) : ℝ) * (cz * r - Real.log Cz))) +
        Real.exp (-(((Nn e : ℕ) : ℝ) * ((outerLeadLog hmodel G y).re - 1 / 4)))))
      (W := Kf * Real.exp (em * (r + 1))) (by positivity) (by have := hCt0 e; positivity) (by positivity)
      hf hsh2
    have hNcl : max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em ≤
        3 / 4 * ((Nn e : ℕ) : ℝ) * clm := by
      have h1 : (N₀ e : ℝ) ≤ Nn e := by exact_mod_cast le_max_left _ _
      have h2 : 4 / 3 * (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / clm ≤ N₀ e :=
        Nat.le_ceil _
      have h3 := h2.trans h1
      rw [div_le_iff₀ hclm] at h3
      linarith
    have hNn0 : (0 : ℝ) ≤ ((Nn e : ℕ) : ℝ) := Nat.cast_nonneg _
    have hL : 3 / 4 * cl2 * r - Real.log Cz ≤ cz * r - Real.log Cz := by
      rw [hcl2def]; nlinarith
    have hN : max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em ≤
        3 / 4 * ((Nn e : ℕ) : ℝ) * cl2 := by
      have := mul_le_mul_of_nonneg_left hclmcl2 (by positivity : (0 : ℝ) ≤ 3 / 4 * ((Nn e : ℕ) : ℝ))
      linarith
    have hN2 : max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em ≤
        3 / 4 * ((Nn e : ℕ) : ℝ) * cl := by
      have := mul_le_mul_of_nonneg_left hclmcl (by positivity : (0 : ℝ) ≤ 3 / 4 * ((Nn e : ℕ) : ℝ))
      linarith
    have hL2 : 3 / 4 * cl * r - (C₀ + 1 / 4) ≤ (outerLeadLog hmodel G y).re - 1 / 4 := by linarith
    set X1 : ℝ := ((((P.matchDegree t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) : ℕ) : ℝ) + 1) *
          (Kf * Real.exp (em * (r + 1)) / (ρ / 2) + 1)) ^
        (P.matchDegree t.band.val t.band.isLt.le
          (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))) with hX1
    have hX10 : 0 ≤ X1 := by rw [hX1]; positivity
    have hpe1 : card e * (Ct e * Real.exp (-(((Nn e : ℕ) : ℝ) * (cz * r - Real.log Cz)))) * X1 ≤
        card e * (Ct e * Real.exp (-(((Nn e : ℕ) : ℝ) * (cz * r - Real.log Cz)))) * X1 := le_rfl
    have hpe2 : card e * (Ct e * Real.exp (-(((Nn e : ℕ) : ℝ) * ((outerLeadLog hmodel G y).re - 1 / 4)))) * X1 ≤
        card e * (Ct e * Real.exp (-(((Nn e : ℕ) : ℝ) * ((outerLeadLog hmodel G y).re - 1 / 4)))) * X1 := le_rfl
    have hcard0 : 0 ≤ card e := Nat.cast_nonneg _
    have hs1 := later_tail_scalar (hKo e _ hy32) (norm_nonneg _) (norm_nonneg _) hsh
      (mul_nonneg (mul_nonneg hcard0 (mul_nonneg (hCt0 e) (Real.exp_pos _).le)) hX10)
      hpe1 hcard0 (hCt0 e) (by linarith) hρ hem0 hr0 hL hN
    have hs2 := later_tail_scalar (hKo e _ hy32) (norm_nonneg _) (norm_nonneg _) hsh
      (mul_nonneg (mul_nonneg hcard0 (mul_nonneg (hCt0 e) (Real.exp_pos _).le)) hX10)
      hpe2 hcard0 (hCt0 e) (by linarith) hρ hem0 hr0 hL2 hN2
    have hsplit : ‖paramExtract P (Dk p e) (chartClock0Val G) t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y‖ ≤
        card e * (Ct e * Real.exp (-(((Nn e : ℕ) : ℝ) * (cz * r - Real.log Cz)))) * X1 +
        card e * (Ct e * Real.exp (-(((Nn e : ℕ) : ℝ) * ((outerLeadLog hmodel G y).re - 1 / 4)))) * X1 := by
      refine hpe.trans (le_of_eq ?_)
      rw [hX1]; ring
    have hsh0 := norm_nonneg (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) y)
    have ho0 := norm_nonneg (largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart y))
    calc ‖largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart y)‖ *
          (‖flagShiftFrom (additiveChartExtension G) t.band.val (νf e) y‖ *
            ‖paramExtract P (Dk p e) (chartClock0Val G) t.band.val t.band.isLt.le
              (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y‖) ≤
        ‖largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart y)‖ *
          (‖flagShiftFrom (additiveChartExtension G) t.band.val (νf e) y‖ *
            (card e * (Ct e * Real.exp (-(((Nn e : ℕ) : ℝ) * (cz * r - Real.log Cz)))) * X1)) +
        ‖largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart y)‖ *
          (‖flagShiftFrom (additiveChartExtension G) t.band.val (νf e) y‖ *
            (card e * (Ct e * Real.exp (-(((Nn e : ℕ) : ℝ) * ((outerLeadLog hmodel G y).re - 1 / 4)))) * X1)) := by
          rw [← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsplit hsh0) ho0
      _ ≤ _ := by
          rw [add_mul]
          exact add_le_add hs1 hs2

end Hilbert16.AdditiveA

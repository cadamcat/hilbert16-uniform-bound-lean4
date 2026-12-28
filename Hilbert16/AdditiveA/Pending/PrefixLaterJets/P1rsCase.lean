import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RetainedLogMotion
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BandModuli
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BandPhase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.DoubleBinFamilyRoomCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRatioPrim
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.InnerClockSlice
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.OuterLeadLower
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1P4Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1P4KernelBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1riCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P45Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4KernelBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.PrefixDomainCoverage
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.SideWeightLater
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ThetaInnerPoint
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
/-! # The later transition jets at the inner replacement of the finite-anchor kernels at `s` -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

set_option maxHeartbeats 16000000 in
/-- Later transition jets at `j = l = s ≤ r` for a primary inner clock: in the outer and inner bins, the family
transition of the inner-binned formal kernels of a finite outer order `Nn`, plus the extraction of the difference with the
fringe kernels, which is `O(e^{-c |q|} + |Q|^{-Nn})` on the fringe balls, where `|q| ≥ M₁ Re Z_l` for every `M₁` and
`Re log Q ≥ c Re Z_s`.
Source: `06-additive.tex:1366–1400`; `07-regular.tex:478–509,535–557`. -/
theorem later_jets_P1ret_innerP4_proof (hmodel : IsAdditiveModel model)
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
    (hlr : (primaryLead (G.primary r0)).val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))))
    (hls : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) = (primaryLead (G.primary r0)).val)
    (hj : t.band.val = (primaryLead (G.primary r0)).val) :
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
  have hdep := dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))
  have hsl : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := by
    have := hdep.2; omega
  have hjs : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by omega
  have hjm : t.band.val ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) := by omega
  have hQsub : additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) t.sign ⊆
      additiveInnerRoom X.threshold X.angle t.sign := additiveInnerRoom_threeQuarters_subset X t.sign
  have hfiQ : flagFirstIndex (P.exponent (slotHQ m)) =
      flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
    have hexp : P.exponent (slotHQ m) =
        (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := by
      show additiveGeomExponent hmodel X G (slotHQ m) = _
      simp [additiveGeomExponent, slotHQ, additiveGeomScalarExp]
    rw [hexp]
    exact (smul_pos_of_pos_local (one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos))
      (outerLead_coeff_pos_local hmodel G).1).2
  have hfiR : flagFirstIndex (P.exponent (slotRho m)) =
      flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) := by
    have hexp : P.exponent (slotRho m) = (1 / (X.denominator : ℝ)) •
        (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))) := by
      show additiveGeomExponent hmodel X G (slotRho m) = _
      simp [additiveGeomExponent, slotRho, additiveGeomScalarExp, hc]
    rw [hexp]
    exact (smul_pos_of_pos_local (one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)) hord.2.1).2
  have hHQ : ∀ j' : ℕ, j' ≤ t.band.val → ¬ P.Early j' (slotHQ m) := by
    intro j' hj' hE
    have : flagFirstIndex (P.exponent (slotHQ m)) < j' := hE
    omega
  have hRho0 : ¬ P.Early t.band.val (slotRho m) := by
    intro hE
    have : flagFirstIndex (P.exponent (slotRho m)) < t.band.val := hE
    omega
  have hHq1 : ¬ P.Early (t.band.val + 1) (slotHq m) := by
    show ¬ flagFirstIndex (P.exponent (slotHq m)) < t.band.val + 1
    rw [flagFirstIndex_slotHq hmodel X G hc]; omega
  have hpt : ∀ (j' : ℕ) (y : ComplexSpace (n + k)) (u : Fin P.count),
      ¬ P.Early j' u → (P.pointAt j' y).1 u = P.argument u y := by
    intro j' y u hu
    simp only [FlagPresentation.pointAt]
    exact if_neg hu
  let νf : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) →
      Space m := fun e => largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2
  let Qd : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => P.matchDegree t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))
  -- the outer orders: beyond the matched bounds of the children and paying the budget at the outer rate
  obtain ⟨hcl, C₀, hlow⟩ := outerLeadLog_re_lower hmodel X G word R' t.band hjs
  set cl := F.coefficient (additiveOuterLeadNode hmodel G) t.band with hcldef
  let N₀ : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => ⌈4 / 3 * (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / cl⌉₊
  let Nb : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => tr.terms.sup fun c =>
      matchesBoundAux P (t.band.val + 1) t.band.isLt
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1)
  let Nn : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => max (N₀ e) (Nb e)
  have hNch : ∀ e ∈ S, ∀ c ∈ tr.terms,
      matchesBoundAux P (t.band.val + 1) t.band.isLt
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nn e := by
    intro e _ c hc'
    exact (Finset.le_sup (f := fun c => matchesBoundAux P (t.band.val + 1) t.band.isLt
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) t.band.isLt (νf e))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1)) hc').trans (le_max_right _ _)
  -- the comparison of the fringe kernels with their formal series
  have hcmp : ∀ e : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))),
      ∃ C c κc Q₀ : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 ≤ κc ∧ (e ∈ S →
        ∀ (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) (p p' : ℤ),
          (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G →
          y ∈ additiveFringeRoomPrim hmodel X G t.sign p →
          ‖invClockQ hmodel X G (y.1, y.2.2)‖ ≤ 4 / binAnchor p →
          invClockInner X G (y.1, y.2.2) = (y.2.1)⁻¹ →
          Q₀ ≤ ‖y.2.1‖ → (1 / 8) * ‖y.2.1‖ ≤ binAnchor p' → binAnchor p' ≤ 8 * ‖y.2.1‖ →
          Nn e ≤ binOrderOuter X G word t.sign n' p →
          ‖additivePrefix_largeFringeKernel hmodel X G word t.sign n' e.1 r0 (logChoiceUnitCount e.2.1)
              (logChoiceUnitCount e.2.2) p y -
            additivePrefix_innerFormalKernel hmodel X G word t.sign n' e.1 r0 (logChoiceUnitCount e.2.1)
              (logChoiceUnitCount e.2.2) (Nn e) p' y‖ ≤
          C * (1 + ‖y.1‖) ^ κc * (Real.exp (-(c * ‖y.2.1‖)) + (binAnchor p)⁻¹ ^ (Nn e))) := by
    intro e
    by_cases he : e ∈ S
    · obtain ⟨C, c, κc, Q₀, h1, h2, h3, h⟩ := additiveFringe_innerFormal_bound hmodel X G hc word t.sign n'
        e.1 (Finset.mem_sigma.mp he).1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e)
      exact ⟨C, c, κc, Q₀, h1, h2, h3, fun _ => h⟩
    · exact ⟨0, 1, 0, 0, le_rfl, one_pos, le_rfl, fun h => absurd h he⟩
  choose Cc cc κc Q₀ hCc0 hcc0 hκc0 hcmpb using hcmp
  set M₁ : ℝ := (∑ e ∈ S, (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / cc e) + 1
    with hM₁
  have hnum0 : ∀ e, 0 ≤ (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) := by
    intro e
    have := le_max_left 0 t.budget
    have : 0 ≤ ∑ l : Fin m, |νf e l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have : 0 ≤ (Qd e : ℝ) * em := mul_nonneg (Nat.cast_nonneg _) hem0
    linarith
  have hM₁pos : 0 < M₁ := by
    have : 0 ≤ ∑ e ∈ S, (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / cc e :=
      Finset.sum_nonneg fun e _ => div_nonneg (hnum0 e) (hcc0 e).le
    rw [hM₁]; linarith
  have hM₁e : ∀ e ∈ S, max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em ≤ cc e * M₁ := by
    intro e he
    have h1 : (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / cc e ≤
        ∑ e ∈ S, (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / cc e :=
      Finset.single_le_sum (f := fun e => (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / cc e)
        (fun e _ => div_nonneg (hnum0 e) (hcc0 e).le) he
    have h2 : (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / cc e ≤ M₁ := by
      rw [hM₁]; linarith
    rw [div_le_iff₀ (hcc0 e)] at h2
    linarith
  -- the remainders
  let Dk : ℤ → ℤ → (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) →
      (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ := fun p p' e y =>
    additivePrefix_largeFringeKernel hmodel X G word t.sign n' e.1 r0 (logChoiceUnitCount e.2.1)
        (logChoiceUnitCount e.2.2) p y -
      additivePrefix_innerFormalKernel hmodel X G word t.sign n' e.1 r0 (logChoiceUnitCount e.2.1)
        (logChoiceUnitCount e.2.2) (Nn e) p' y
  have hDan : ∀ p p' e, AnalyticOnNhd ℂ (Dk p p' e) (additiveFringeRoomPrim hmodel X G t.sign p) :=
    fun p p' e y hy =>
      ((additivePrefix_largeFringeKernel_room hmodel X G word t.sign n' e.1 r0 _ _ p).2 y hy).sub
        (analyticOnNhd_additivePrefix_innerFormalKernel_wideRoom hmodel X G word t.sign n' e.1 r0 _ _ _ p' y hy.1)
  let rem : ℤ → ℤ → ComplexSpace (n + k) → ℂ := fun p p' x =>
    ∑ e ∈ S, largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
      (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) x *
        paramExtract P (Dk p p' e) (chartClock0Val G) t.band.val t.band.isLt.le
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
  obtain ⟨Llq, hLlq0, hLlq⟩ := nodeScaleLog_lipschitz_retained X G t.band.val (primaryLead (G.primary r0))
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
  -- the fringe room at the band point of a nearby bin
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
  refine later_jets_of_doubly_binned_family_room_fun hmodel X G word R' T hrooms t ht hlast.le
    (additiveTransitionFun hmodel X G word t tr.terms) S νf
    (fun e => largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun p p' e => additivePrefix_innerFormalKernel hmodel X G word t.sign n' e.1 r0
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) p')
    (outerLeadLog hmodel G) (innerLeadLog G r0) ?hQan ?hqLan (chartClock0Val G) hqan
    (fun _ _ => {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧
      y.2.1 ∈ additiveInnerRoom X.threshold X.angle t.sign}) (fun _ _ => hUopen)
    (fun r y => chartClock0Val G y ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) t.sign ∧
      ‖chartClock0Val G y‖ < 3 / 5 * Real.exp (outerLeadLog hmodel G y).re ∧ M₁ * r ≤ ‖chartClock0Val G y‖)
    ?hgood ⟨LlQ + Llq, add_nonneg hLlQ0 hLlq0, fun x₀ x h₀ h₁ => ?hlip⟩
    (fun e he => Set.mem_union_right _
      ⟨r0, t.sign, n', e.1, e.2.1, e.2.2, hc, (Finset.mem_sigma.mp he).1, rfl⟩)
    (fun e => analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun p p' e y hy => analyticOnNhd_additivePrefix_innerFormalKernel_wideRoom hmodel X G word t.sign n' e.1 r0
      _ _ _ p' y hy.1)
    ?hkbd
    (fun e he => laterTermLoss_le_sideWeight hmodel X G word R' t ht _
      (largeTerm_count_le hmodel X G word hc t e he))
    ?hroom rem ?hremAn ?hremBd ?hid
  case hQan =>
    intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  case hqLan =>
    intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  case hlip =>
    have h1 := hLQlip x₀ x h₀ h₁
    have h2 := hLlq x₀ x h₀ h₁
    have heq : innerLeadLog G r0 x - innerLeadLog G r0 x₀ =
        nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x -
          nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x₀ := by
      simp only [innerLeadLog]; ring
    rw [heq]
    have hmot0 : 0 ≤ ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ +
        ∑ l : Fin m, (if t.band.val ≤ l.val then ‖flagScales (additiveChartExtension G) x l -
          flagScales (additiveChartExtension G) x₀ l‖ else 0) :=
      add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun l _ => by split_ifs <;> positivity)
    nlinarith
  case hkbd =>
    intro Y e he
    obtain ⟨Mk, hMk0, hMk⟩ := additivePrefix_innerFormalKernel_late_bound hmodel X G hc word t.sign n' e.1
      (Finset.mem_sigma.mp he).1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) Y
    refine ⟨Mk, hMk0, fun y p p' y' _ _ hp' hmid _ hY hlate _ _ => hMk y p' y' hp' hmid hY ?_⟩
    rw [hlate _ hHq1]; exact hpt _ y _ hHq1
  case hroom =>
    refine ⟨0, fun ρ hρ hρ1 r sw p p' y _ _ _ _ _ hpoly hcur _ _ _ _ _ hg => ?_⟩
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
    exact additiveTransitionFun_P1P4_family hmodel X G word hc t hband hpres hlr hls hj hlast tr.terms
      (fun c hc' => ((tr.exact_terms c).mp hc').1) Nn hNch x h0 h1
      (fun p hp => hroomBand x p h0 h1 hg.1 hg.2.1
        (abs_sub_le_of_binBump_ne_zero hp))
  case hremAn =>
    intro p p' x hx32 hgx hwin _ h0 h1 _ _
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
    exact analyticAt_paramExtract P (hDan p p' e) _ _ _ hgeom (hqan x hgeom) hband0
  case hgood =>
    obtain ⟨Lg, hLg0, hmot⟩ := chartClock0Val_motion_primary X G r0 hc t.band.val (by omega)
    obtain ⟨Hc, hHc, hcov⟩ :=
      additive_band_prefixDomain_coverage hmodel X G word R' T hrooms t.sign t.band hband
    obtain ⟨Kq, hKq0, hKq⟩ : ∃ Kq : ℝ, 0 ≤ Kq ∧ ∀ w ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G),
        ‖chartClock0Ord G w‖ ≤ Kq := by
      have hsub : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
          Metric.ball (complexify b) (4 * additiveOrdRadius X G) :=
        Metric.closedBall_subset_ball (by linarith)
      have hcont : ContinuousOn (chartClock0Ord G)
          (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) := fun w hw =>
        (analyticAt_chartClock0Ord G
          (ball_four_additiveOrdRadius_subset X G (hsub hw)).1.1.1.1.2).continuousAt.continuousWithinAt
      obtain ⟨C, hC⟩ := (isCompact_closedBall (complexify b)
        (3 / 2 * additiveOrdRadius X G)).exists_bound_of_continuousOn hcont
      exact ⟨max C 0, le_max_right _ _,
        fun w hw => (hC w (Metric.ball_subset_closedBall hw)).trans (le_max_left _ _)⟩
    have hA₁ : 0 < (G.primary r0).coefficient (primaryLead (G.primary r0)) :=
      (Classical.choose_spec (G.primary r0).positive_leading).1
    have hbelow : ∀ u, u < primaryLead (G.primary r0) → (G.primary r0).coefficient u = 0 :=
      (Classical.choose_spec (G.primary r0).positive_leading).2
    set A₁ : ℝ := (G.primary r0).coefficient (primaryLead (G.primary r0)) with hA₁def
    set Sc : ℝ := ∑ u : Fin m, |(G.primary r0).coefficient u| with hScdef
    have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun _ _ => abs_nonneg _
    set D₀ : ℝ := 2 * Sc / A₁ + 1 with hD₀
    have hD₀pos : 0 < D₀ := by rw [hD₀]; positivity
    set M₂ : ℝ := 4 * M₁ / A₁ + 1 with hM₂
    set M₃ : ℝ := (Kq + 1) / M₁ + 1 with hM₃
    obtain ⟨Hph, hHph, hph⟩ := additive_bandFringe_phase hmodel X G word R' T hrooms t.sign t.band M₂
    obtain ⟨Hmod, hHmod, hmod⟩ :=
      additive_bandFringe_moduli hmodel X G word R' T hrooms t.sign t.band M₃ D₀ 1 one_pos
    refine ⟨min (1 / (8 * (Lg + 1))) (1 / (64 * (LlQ + 1))),
      ⟨Hc.comparisons ++ (Hph.comparisons ++ Hmod.comparisons)⟩, by positivity, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact hHc e h
      · rcases List.mem_append.mp h with h' | h'
        · exact hHph e h'
        · exact hHmod e h'
    · intro i' z hz hready y hy32 hmotion
      have hrc : Hc.Ready (T.test i').path z.re := fun e he => hready e (List.mem_append_left _ he)
      have hrp : Hph.Ready (T.test i').path z.re :=
        fun e he => hready e (List.mem_append_right _ (List.mem_append_left _ he))
      have hrm : Hmod.Ready (T.test i').path z.re :=
        fun e he => hready e (List.mem_append_right _ (List.mem_append_right _ he))
      obtain ⟨hdom, hball0⟩ := hcov i' z hz.1 hrc
      have hdom' : chartClock0Val G ((T.test i').input z) ∈ additiveInnerRoom X.threshold X.angle t.sign ∧
          chartClock0Val G ((T.test i').input z) ∈
            additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) t.sign ∧
          ‖chartClock0Val G ((T.test i').input z)‖ <
            (1 / 2) * Real.exp (outerLeadLog hmodel G ((T.test i').input z)).re := by
        unfold additivePrefixDomain at hdom
        simp only [hc] at hdom
        rw [if_pos hjm] at hdom
        exact ⟨hdom.2.1, hdom.2.2.1, hdom.2.2.2.1⟩
      obtain ⟨hin0, hmargin, hq0⟩ := hdom'
      have hx₀ : complexOrdinaryPart ((T.test i').input z) ∈
          Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) :=
        Metric.ball_subset_ball (by linarith) hball0
      have hd := hmot ((T.test i').input z) y hx₀ hy32
      have hlt : ‖chartClock0Val G y - chartClock0Val G ((T.test i').input z)‖ < 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left (hmotion.trans (min_le_left _ _)) hLg0
        have h2 : Lg * (1 / (8 * (Lg + 1))) < 1 / 2 := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      refine ⟨additiveInnerRoom_ball_half_subset X t.sign hmargin
        (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt), ?_, ?_⟩
      · -- the inner clock stays below `3/5` of the outer exponential
        have hq1 : 1 < ‖chartClock0Val G ((T.test i').input z)‖ := by
          have h1 := hin0.1
          have h2 := Complex.re_le_norm (chartClock0Val G ((T.test i').input z))
          linarith [X.threshold_large]
        have hLm : ‖outerLeadLog hmodel G y - outerLeadLog hmodel G ((T.test i').input z)‖ ≤ 1 / 64 := by
          refine (hLQlip _ y hx₀ hy32).trans ?_
          have h1 := mul_le_mul_of_nonneg_left (hmotion.trans (min_le_right _ _)) hLlQ0
          have h2 : LlQ * (1 / (64 * (LlQ + 1))) ≤ 1 / 64 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith
        have hqm' : ‖chartClock0Val G y‖ ≤ ‖chartClock0Val G ((T.test i').input z)‖ + 1 / 8 := by
          have := norm_sub_norm_le (chartClock0Val G y) (chartClock0Val G ((T.test i').input z))
          have h3 : Lg * (1 / (8 * (Lg + 1))) ≤ 1 / 8 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          have h1 := mul_le_mul_of_nonneg_left (hmotion.trans (min_le_left _ _)) hLg0
          have h4 := hmot ((T.test i').input z) y hx₀ hy32
          linarith
        have hre : (outerLeadLog hmodel G ((T.test i').input z)).re ≤ (outerLeadLog hmodel G y).re + 1 / 64 := by
          have h1 := (Complex.abs_re_le_norm (outerLeadLog hmodel G y -
            outerLeadLog hmodel G ((T.test i').input z))).trans hLm
          rw [Complex.sub_re] at h1
          linarith [(abs_le.mp h1).1]
        have he64 : Real.exp (1 / 64 : ℝ) ≤ 64 / 63 := by
          have hx : 63 / 64 ≤ Real.exp (-(1 / 64 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 64 : ℝ))]
          have hprod : Real.exp (1 / 64 : ℝ) * Real.exp (-(1 / 64 : ℝ)) = 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 64 : ℝ)]
        have hE : Real.exp (outerLeadLog hmodel G ((T.test i').input z)).re ≤
            64 / 63 * Real.exp (outerLeadLog hmodel G y).re := by
          calc Real.exp (outerLeadLog hmodel G ((T.test i').input z)).re ≤
                Real.exp ((outerLeadLog hmodel G y).re + 1 / 64) := Real.exp_le_exp.mpr hre
            _ = Real.exp (outerLeadLog hmodel G y).re * Real.exp (1 / 64) := Real.exp_add _ _
            _ ≤ Real.exp (outerLeadLog hmodel G y).re * (64 / 63) :=
                mul_le_mul_of_nonneg_left he64 (Real.exp_pos _).le
            _ = 64 / 63 * Real.exp (outerLeadLog hmodel G y).re := by ring
        linarith
      -- the inner clock at the test input is at least `2 M₁ r − Kq`
      obtain ⟨hscale, hM3, -, hdecr, -, -, -, -⟩ := hmod i' z hz hrm
      have hphz := hph i' z hz hrp
      set x₀ := (T.test i').input z with hx₀def
      set r := (((T.test i').geometry.determination t.sign t.band).scale t.band z).re with hrdef
      have hRe : (flagScales (additiveChartExtension G) x₀ t.band).re = r := by rw [hscale t.band]
      have hr0 : 0 ≤ r := by
        have : 0 < M₃ := by rw [hM₃]; positivity
        rw [← hRe]; linarith
      have hZl : M₂ * r ≤ ‖flagScales (additiveChartExtension G) x₀ t.band‖ := by rw [← hRe]; exact hphz
      have hlead : (primaryLead (G.primary r0)) = t.band := Fin.ext hj.symm
      -- split the clock sum at the lead
      have hsum := chartClock0Val_eq_sum G x₀
      rw [hc] at hsum
      simp only [clockCoefficients_local] at hsum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t.band)] at hsum
      have herase : ‖∑ u ∈ Finset.univ.erase t.band, (((G.primary r0).coefficient u : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x₀ u‖ ≤
          Sc * (‖flagScales (additiveChartExtension G) x₀ t.band‖ / D₀) := by
        refine (norm_sum_le _ _).trans ?_
        have hle : ∀ u ∈ Finset.univ.erase t.band,
            ‖(((G.primary r0).coefficient u : ℝ) : ℂ) * flagScales (additiveChartExtension G) x₀ u‖ ≤
              |(G.primary r0).coefficient u| * (‖flagScales (additiveChartExtension G) x₀ t.band‖ / D₀) := by
          intro u hu
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hu) with h | h
          · rw [hbelow u (by rw [hlead]; exact h), abs_zero, zero_mul, zero_mul]
          · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [le_div_iff₀ hD₀pos, mul_comm]
            exact hdecr t.band u le_rfl h
        refine (Finset.sum_le_sum hle).trans ?_
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (norm_nonneg _) hD₀pos.le)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      have hSD : Sc / D₀ ≤ A₁ / 2 := by
        rw [div_le_iff₀ hD₀pos, hD₀]
        have : A₁ / 2 * (2 * Sc / A₁ + 1) = Sc + A₁ / 2 := by field_simp
        rw [this]; linarith
      have hqx₀ : A₁ / 2 * ‖flagScales (additiveChartExtension G) x₀ t.band‖ - Kq ≤
          ‖chartClock0Val G x₀‖ := by
        rw [hsum]
        have hlead_eq : (((G.primary r0).coefficient t.band : ℝ) : ℂ) = (A₁ : ℂ) := by rw [hA₁def, hlead]
        rw [hlead_eq]
        have h1 := norm_sub_norm_le ((A₁ : ℂ) * flagScales (additiveChartExtension G) x₀ t.band)
          (-((∑ u ∈ Finset.univ.erase t.band, (((G.primary r0).coefficient u : ℝ) : ℂ) *
            flagScales (additiveChartExtension G) x₀ u) + chartClock0Ord G (complexOrdinaryPart x₀)))
        rw [sub_neg_eq_add, norm_neg, ← add_assoc] at h1
        have h2 : ‖(A₁ : ℂ) * flagScales (additiveChartExtension G) x₀ t.band‖ =
            A₁ * ‖flagScales (additiveChartExtension G) x₀ t.band‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA₁]
        have h3 := norm_add_le (∑ u ∈ Finset.univ.erase t.band, (((G.primary r0).coefficient u : ℝ) : ℂ) *
            flagScales (additiveChartExtension G) x₀ u) (chartClock0Ord G (complexOrdinaryPart x₀))
        have h4 := hKq _ hx₀
        have h5 : Sc * (‖flagScales (additiveChartExtension G) x₀ t.band‖ / D₀) ≤
            A₁ / 2 * ‖flagScales (additiveChartExtension G) x₀ t.band‖ := by
          rw [mul_div_assoc', mul_comm Sc, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hSD (norm_nonneg _) |>.trans_eq' (by ring) |>.trans
            (le_of_eq (by ring))
        linarith
      have hM₁r : Kq + 1 ≤ M₁ * r := by
        have h1 : M₃ ≤ r := by rw [← hRe]; exact hM3
        have h2 : M₁ * M₃ = Kq + 1 + M₁ := by rw [hM₃]; field_simp
        nlinarith
      have hA₁M₂ : A₁ / 2 * (M₂ * r) ≥ 2 * (M₁ * r) := by
        have : A₁ / 2 * M₂ = 2 * M₁ + A₁ / 2 := by rw [hM₂]; field_simp; ring
        nlinarith
      have hyq : ‖chartClock0Val G x₀‖ - 1 / 2 ≤ ‖chartClock0Val G y‖ := by
        have := norm_sub_norm_le (chartClock0Val G x₀) (chartClock0Val G y)
        rw [norm_sub_rev] at this
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hZl (by positivity : (0 : ℝ) ≤ A₁ / 2)]
  case hremBd =>
    set Nmax : ℕ := S.sup Nn with hNmax
    have hprop := propOuter_pos X G word t.sign n'
    set pr := propOuter X G word t.sign n' with hpr
    refine ⟨max ((∑ e ∈ S, |Q₀ e|) / M₁ + 1)
        ((C₀ + 1 / 4 + Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr)) / (3 / 4 * cl)),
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
    refine ⟨∑ e ∈ S, (Ko e * Real.exp (∑ l : Fin m, |νf e l|) * (card e * Ct e * Real.exp (((1 : ℕ) : ℝ) * |(0 : ℝ)|) *
        ((((Qd e : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ (Qd e)) * Real.exp ((Qd e : ℝ) * em)) +
        Ko e * Real.exp (∑ l : Fin m, |νf e l|) * (card e * Ct e * Real.exp (((Nn e : ℕ) : ℝ) * |C₀ + 1 / 4|) *
        ((((Qd e : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ (Qd e)) * Real.exp ((Qd e : ℝ) * em))),
      Finset.sum_nonneg fun e _ => by have := hKo0 e; have := hCt0 e; positivity, ?_⟩
    intro r sw p p' y hsw0 hswmin hMr hr0 hy32 hpoly hcur hlat hRj hRjup hfac hpwin hpwin' hg
    obtain ⟨hqroom, hq35, hqlow⟩ := hg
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
    -- the inner clock is large against the anchors of the comparison
    have hQ₀ : ∀ e ∈ S, Q₀ e ≤ ‖chartClock0Val G y‖ := by
      intro e he
      have h1 : |Q₀ e| ≤ ∑ e ∈ S, |Q₀ e| :=
        Finset.single_le_sum (f := fun e => |Q₀ e|) (fun _ _ => abs_nonneg _) he
      have h2 : (∑ e ∈ S, |Q₀ e|) ≤ M₁ * r := by
        have := (div_le_iff₀ hM₁pos).mp (show (∑ e ∈ S, |Q₀ e|) / M₁ ≤ r by
          linarith [le_max_left ((∑ e ∈ S, |Q₀ e|) / M₁ + 1)
            ((C₀ + 1 / 4 + Real.log (4 / 3 * ((Nmax : ℝ) + 1) / pr)) / (3 / 4 * cl))])
        linarith
      linarith [le_abs_self (Q₀ e)]
    -- the bin anchor is within the factor `8` of the inner clock
    have hgeomθ := (invClockInner_eq_inv_of_late hmodel X G hc (t.band.val + 1) (by omega) y
      (P.pointAt (t.band.val + 1) y).1 (fun u hu => by
        simp only [FlagPresentation.pointAt]; exact if_neg hu)).1
    have hmid1 := (hpoly ((P.pointAt (t.band.val + 1) y).1, complexOrdinaryPart y) rfl
      (fun u => by rw [sub_self, norm_zero]; exact hρ.le)).1
    have hθ1 : ‖additiveThetaInner G (additiveGeomPoint hmodel X G y)‖ ≤ 3 / 32 := by
      rw [← hgeomθ]; exact hmid1.2.2.1
    have hqeq : chartClock0Val G y =
        (1 + additiveThetaInner G (additiveGeomPoint hmodel X G y)) * Complex.exp (innerLeadLog G r0 y) := by
      rw [one_add_additiveThetaInner_geomPoint hmodel X G y hc, mul_assoc, ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero, mul_one]
    have hθlo : 29 / 32 ≤ ‖1 + additiveThetaInner G (additiveGeomPoint hmodel X G y)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-additiveThetaInner G (additiveGeomPoint hmodel X G y))
      rw [sub_neg_eq_add, norm_one, norm_neg] at this
      linarith
    have hθhi : ‖1 + additiveThetaInner G (additiveGeomPoint hmodel X G y)‖ ≤ 35 / 32 := by
      have := norm_add_le (1 : ℂ) (additiveThetaInner G (additiveGeomPoint hmodel X G y))
      rw [norm_one] at this
      linarith
    have hqnorm : ‖chartClock0Val G y‖ =
        ‖1 + additiveThetaInner G (additiveGeomPoint hmodel X G y)‖ * Real.exp (innerLeadLog G r0 y).re := by
      rw [hqeq, norm_mul, Complex.norm_exp]
    have hwin1 : (innerLeadLog G r0 y).re ≤ (p' : ℝ) / 16 + 1 / 4 := by
      rw [abs_le] at hpwin'; linarith [hpwin'.2]
    have hwin2 : (p' : ℝ) / 16 - 1 / 4 ≤ (innerLeadLog G r0 y).re := by
      rw [abs_le] at hpwin'; linarith [hpwin'.1]
    have he1 : Real.exp (1 / 4 : ℝ) ≤ 3 := by
      have h1 : Real.exp (1 / 4 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have h2 := Real.exp_one_lt_d9
      linarith
    have hE1 : Real.exp (innerLeadLog G r0 y).re ≤ 3 * binAnchor p' := by
      unfold binAnchor
      calc Real.exp (innerLeadLog G r0 y).re ≤ Real.exp ((p' : ℝ) / 16 + 1 / 4) := Real.exp_le_exp.mpr hwin1
        _ = Real.exp ((p' : ℝ) / 16) * Real.exp (1 / 4) := Real.exp_add _ _
        _ ≤ Real.exp ((p' : ℝ) / 16) * 3 := mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
        _ = 3 * Real.exp ((p' : ℝ) / 16) := by ring
    have hE2 : binAnchor p' ≤ 3 * Real.exp (innerLeadLog G r0 y).re := by
      unfold binAnchor
      calc Real.exp ((p' : ℝ) / 16) ≤ Real.exp ((innerLeadLog G r0 y).re + 1 / 4) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (innerLeadLog G r0 y).re * Real.exp (1 / 4) := Real.exp_add _ _
        _ ≤ Real.exp (innerLeadLog G r0 y).re * 3 := mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
        _ = 3 * Real.exp (innerLeadLog G r0 y).re := by ring
    have hEpos := Real.exp_pos (innerLeadLog G r0 y).re
    have hbin1 : (1 / 8) * ‖chartClock0Val G y‖ ≤ binAnchor p' := by
      rw [hqnorm]; nlinarith
    have hbin2 : binAnchor p' ≤ 8 * ‖chartClock0Val G y‖ := by
      rw [hqnorm]; nlinarith
    -- the inner clock is below the outer anchor
    have hanchor : ‖chartClock0Val G y‖ < binAnchor p := by
      have hw2 : (outerLeadLog hmodel G y).re - 1 / 4 ≤ (p : ℝ) / 16 := by
        rw [abs_le] at hpwin; linarith [hpwin.1]
      have he : 3 / 4 * Real.exp (outerLeadLog hmodel G y).re ≤ binAnchor p := by
        unfold binAnchor
        have h1 : Real.exp ((outerLeadLog hmodel G y).re - 1 / 4) ≤ Real.exp ((p : ℝ) / 16) :=
          Real.exp_le_exp.mpr hw2
        have h2 : 3 / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
        have h3 : Real.exp ((outerLeadLog hmodel G y).re - 1 / 4) =
            Real.exp (outerLeadLog hmodel G y).re * Real.exp (-(1 / 4 : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
        have hE0 := Real.exp_pos (outerLeadLog hmodel G y).re
        nlinarith
      have hE0 := Real.exp_pos (outerLeadLog hmodel G y).re
      linarith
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
    -- per term
    show ‖∑ e ∈ S, largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart y) *
      (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) y *
        paramExtract P (Dk p p' e) (chartClock0Val G) t.band.val t.band.isLt.le
          (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y)‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e he => ?_
    rw [norm_mul, norm_mul]
    have hsh := norm_flagShiftFrom_le_of_abs (additiveChartExtension G) t.band.val (νf e) y
      (by linarith) hscl
    have hf : ∀ v : Fin P.count → ℂ, (∀ u, ¬ P.Early t.band.val u → v u = 0) → ‖v‖ ≤ ρ / 2 →
        AnalyticAt ℂ (Dk p p' e) ((P.pointAt t.band.val y).1 + v, (chartClock0Val G y, complexOrdinaryPart y)) ∧
          ‖Dk p p' e ((P.pointAt t.band.val y).1 + v, (chartClock0Val G y, complexOrdinaryPart y))‖ ≤
            Ct e * (Real.exp (-(((1 : ℕ) : ℝ) * (cc e * ‖chartClock0Val G y‖))) +
              Real.exp (-(((Nn e : ℕ) : ℝ) * ((outerLeadLog hmodel G y).re - 1 / 4)))) := by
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
      have hslice := invClockInner_eq_inv_of_late hmodel X G hc t.band.val (by omega) y
        ((P.pointAt t.band.val y).1 + v) (fun u hu => by
          simp only [Pi.add_apply, hv u hu, add_zero, FlagPresentation.pointAt]; exact if_neg hu)
      have hinv : invClockInner X G ((P.pointAt t.band.val y).1 + v, complexOrdinaryPart y) =
          (chartClock0Val G y)⁻¹ :=
        hslice.2 (lt_of_le_of_lt hmid.2.2.1 (by norm_num))
      have hwide := additiveGeomMidRoom_subset_wideRoom hmodel X G hmid
      have hslotR : ((P.pointAt t.band.val y).1 + v) (slotRho m) = P.argument (slotRho m) y := by
        simp only [Pi.add_apply, hv _ hRho0, add_zero]; exact hpt _ y _ hRho0
      have hslotQ : ((P.pointAt t.band.val y).1 + v) (slotHQ m) = P.argument (slotHQ m) y := by
        simp only [Pi.add_apply, hv _ (hHQ _ (by omega)), add_zero]; exact hpt _ y _ (hHQ _ (by omega))
      have hθ' : ‖additiveThetaInner G (additiveGeomPoint hmodel X G y)‖ < 1 / 8 :=
        lt_of_le_of_lt hθ1 (by norm_num)
      have hroomP : ((P.pointAt t.band.val y).1 + v, (chartClock0Val G y, complexOrdinaryPart y)) ∈
          additiveFringeRoomPrim hmodel X G t.sign p :=
        ⟨hwide, hQsub hqroom, hanchor, additiveFringeRatio_primary hmodel X G hc y p _ hwide hslotR hθ' hpwin⟩
      have hiQ := norm_invClockQ_le_of_actual hmodel X G y p _ hmid hslotQ hpwin
      refine ⟨hDan p p' e _ hroomP, ?_⟩
      have hb := hcmpb e he ((P.pointAt t.band.val y).1 + v, (chartClock0Val G y, complexOrdinaryPart y)) p p'
        hmid hroomP hiQ hinv (hQ₀ e he) hbin1 hbin2 (hbinN e he)
      refine hb.trans ?_
      rw [Nat.cast_one, one_mul]
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (hCc0 e))
        (add_le_add le_rfl (hanchorInv (Nn e)))
        (add_nonneg (Real.exp_pos _).le (pow_nonneg (inv_nonneg.mpr (binAnchor_pos p).le) _)) (hCt0 e)
      exact Real.rpow_le_rpow (by positivity) (by linarith) (hκc0 e)
    have hpe := norm_paramExtract_le_of_polydisc_param P hP0 (Dk p p' e) (chartClock0Val G) t.band.val
      t.band.isLt.le (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y
      (ρ := ρ / 2) (B := Ct e * (Real.exp (-(((1 : ℕ) : ℝ) * (cc e * ‖chartClock0Val G y‖))) +
        Real.exp (-(((Nn e : ℕ) : ℝ) * ((outerLeadLog hmodel G y).re - 1 / 4)))))
      (W := Kf * Real.exp (em * (r + 1))) (by positivity) (by have := hCt0 e; positivity) (by positivity)
      hf hsh2
    have hL : 3 / 4 * (4 / 3 * cc e * M₁) * r - 0 ≤ cc e * ‖chartClock0Val G y‖ := by
      have := mul_le_mul_of_nonneg_left hqlow (hcc0 e).le
      nlinarith
    have hN : max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em ≤
        3 / 4 * ((1 : ℕ) : ℝ) * (4 / 3 * cc e * M₁) := by
      have := hM₁e e he
      rw [Nat.cast_one]; linarith
    have hN2 : max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em ≤
        3 / 4 * ((Nn e : ℕ) : ℝ) * cl := by
      have h1 : (N₀ e : ℝ) ≤ Nn e := by exact_mod_cast le_max_left _ _
      have h2 : 4 / 3 * (max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em) / cl ≤ N₀ e :=
        Nat.le_ceil _
      have h3 := h2.trans h1
      rw [div_le_iff₀ hcl] at h3
      linarith
    have hL2 : 3 / 4 * cl * r - (C₀ + 1 / 4) ≤ (outerLeadLog hmodel G y).re - 1 / 4 := by linarith
    set X1 : ℝ := ((((P.matchDegree t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) : ℕ) : ℝ) + 1) *
          (Kf * Real.exp (em * (r + 1)) / (ρ / 2) + 1)) ^
        (P.matchDegree t.band.val t.band.isLt.le
          (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))) with hX1
    have hX10 : 0 ≤ X1 := by rw [hX1]; positivity
    have hpe1 : card e * (Ct e * Real.exp (-(((1 : ℕ) : ℝ) * (cc e * ‖chartClock0Val G y‖)))) * X1 ≤
        card e * (Ct e * Real.exp (-(((1 : ℕ) : ℝ) * (cc e * ‖chartClock0Val G y‖)))) * X1 := le_rfl
    have hpe2 : card e * (Ct e * Real.exp (-(((Nn e : ℕ) : ℝ) * ((outerLeadLog hmodel G y).re - 1 / 4)))) * X1 ≤
        card e * (Ct e * Real.exp (-(((Nn e : ℕ) : ℝ) * ((outerLeadLog hmodel G y).re - 1 / 4)))) * X1 := le_rfl
    have hs1 := later_tail_scalar (hKo e _ hy32) (norm_nonneg _) (norm_nonneg _) hsh (by have := hCt0 e; positivity)
      hpe1 (by positivity) (hCt0 e) (by linarith) hρ hem0 hr0 hL hN
    have hs2 := later_tail_scalar (hKo e _ hy32) (norm_nonneg _) (norm_nonneg _) hsh (by have := hCt0 e; positivity)
      hpe2 (by positivity) (hCt0 e) (by linarith) hρ hem0 hr0 hL2 hN2
    have hsplit : ‖paramExtract P (Dk p p' e) (chartClock0Val G) t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y‖ ≤
        card e * (Ct e * Real.exp (-(((1 : ℕ) : ℝ) * (cc e * ‖chartClock0Val G y‖)))) * X1 +
        card e * (Ct e * Real.exp (-(((Nn e : ℕ) : ℝ) * ((outerLeadLog hmodel G y).re - 1 / 4)))) * X1 := by
      refine hpe.trans (le_of_eq ?_)
      rw [hX1]; ring
    have hsh0 := norm_nonneg (flagShiftFrom (additiveChartExtension G) t.band.val (νf e) y)
    have ho0 := norm_nonneg (largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart y))
    calc ‖largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart y)‖ *
          (‖flagShiftFrom (additiveChartExtension G) t.band.val (νf e) y‖ *
            ‖paramExtract P (Dk p p' e) (chartClock0Val G) t.band.val t.band.isLt.le
              (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y‖) ≤
        ‖largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart y)‖ *
          (‖flagShiftFrom (additiveChartExtension G) t.band.val (νf e) y‖ *
            (card e * (Ct e * Real.exp (-(((1 : ℕ) : ℝ) * (cc e * ‖chartClock0Val G y‖)))) * X1)) +
        ‖largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart y)‖ *
          (‖flagShiftFrom (additiveChartExtension G) t.band.val (νf e) y‖ *
            (card e * (Ct e * Real.exp (-(((Nn e : ℕ) : ℝ) * ((outerLeadLog hmodel G y).re - 1 / 4)))) * X1)) := by
          rw [← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsplit hsh0) ho0
      _ ≤ _ := by
          rw [add_mul]
          exact add_le_add hs1 hs2

end Hilbert16.AdditiveA

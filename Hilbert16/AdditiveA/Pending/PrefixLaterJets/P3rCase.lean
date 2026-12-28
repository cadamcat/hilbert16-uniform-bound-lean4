import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBallCauchy
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.RetainedLogMotion
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BandModuli
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BandPhase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BinFamilyRoomCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.InnerClockSlice
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O2Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rDefs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rFamily
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rKernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rKernelBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rLateBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P45Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Case
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.PrefixDomainCoverage
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.SideWeightLater
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ThetaInnerPoint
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
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.Retest.PrefixSupport
/-! # The later transition jets at the inner replacement of the infinite-anchor kernels -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The elementary comparison behind the polydisc bound (as in `ExtractPolydisc.lean`). -/
private theorem p3r_paramTerm_bound_aux {B ρ W : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hW : 0 ≤ W)
    {N Q : ℕ} (hNQ : N ≤ Q) :
    B * ((N : ℝ) + 1) ^ N / ρ ^ N * W ^ N ≤ B * ((((Q : ℕ) : ℝ) + 1) * (W / ρ + 1)) ^ Q := by
  have hw : 0 ≤ W / ρ := div_nonneg hW hρ.le
  have heq : B * ((N : ℝ) + 1) ^ N / ρ ^ N * W ^ N = B * (((N : ℝ) + 1) * (W / ρ)) ^ N := by
    rw [mul_pow, div_pow]
    ring
  have hNQR : (N : ℝ) ≤ ((Q : ℕ) : ℝ) := Nat.cast_le.mpr hNQ
  have hQ0 : (0 : ℝ) ≤ ((Q : ℕ) : ℝ) := Nat.cast_nonneg Q
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hb1 : 0 ≤ ((N : ℝ) + 1) * (W / ρ) := mul_nonneg (by linarith) hw
  have hle : ((N : ℝ) + 1) * (W / ρ) ≤ (((Q : ℕ) : ℝ) + 1) * (W / ρ + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hNQR hw]
  have hge : 1 ≤ (((Q : ℕ) : ℝ) + 1) * (W / ρ + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  rw [heq]
  refine mul_le_mul_of_nonneg_left ?_ hB
  exact (pow_le_pow_left₀ hb1 hle N).trans (pow_le_pow_right₀ hge hNQ)

/-- `norm_paramExtract_le_of_polydisc` (`ExtractPolydisc.lean`) with a parameter function. -/
theorem norm_paramExtract_le_of_polydisc_param {E : FlagChartExtension D} (P : FlagPresentation E)
    (hp : 0 < P.count) (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (qFn : ComplexSpace (n + k) → ℂ) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (x : ComplexSpace (n + k)) {ρ B W : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hf : ∀ v : Fin P.count → ℂ, (∀ u, ¬ P.Early j u → v u = 0) → ‖v‖ ≤ ρ →
      AnalyticAt ℂ f ((P.pointAt j x).1 + v, (qFn x, complexOrdinaryPart x)) ∧
        ‖f ((P.pointAt j x).1 + v, (qFn x, complexOrdinaryPart x))‖ ≤ B)
    (hsh : ∀ u, ‖P.shifted j u x‖ ≤ W) :
    ‖paramExtract P f qFn j hj α x‖ ≤
      ((matchingFinset P j hj α).card : ℝ) * B *
        ((((P.matchDegree j hj α : ℕ) : ℝ) + 1) * (W / ρ + 1)) ^ (P.matchDegree j hj α) := by
  classical
  have hterm : ∀ β ∈ matchingFinset P j hj α,
      ‖smallTaylorCoeffParam f ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)) β *
          ∏ t, P.shifted j t x ^ β t‖ ≤
        B * ((((P.matchDegree j hj α : ℕ) : ℝ) + 1) * (W / ρ + 1)) ^ (P.matchDegree j hj α) := by
    intro β hβ
    have hM : P.Matches j hj α β := (mem_matchingFinset_iff P j hj α hp β).mp hβ
    have hc := norm_smallTaylorCoeffParam_le f ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x))
      (P.Early j) hρ (fun v hv hvr => (hf v hv hvr).1) (fun v hv hvr => (hf v hv hvr).2) β hM.1
    have hprod : ‖∏ t, P.shifted j t x ^ β t‖ ≤ W ^ (∑ t, β t) := by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) (fun t _ => ?_)
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hsh t) _
    have hdeg : ∑ t, β t ≤ P.matchDegree j hj α :=
      Finset.le_sup (f := fun β : Fin P.count → ℕ => ∑ t, β t)
        ((Set.Finite.mem_toFinset (P.matches_finite j hj α)).mpr hM)
    have hkR : (∑ t, (β t : ℝ)) = ((∑ t, β t : ℕ) : ℝ) := by simp [Nat.cast_sum]
    rw [hkR] at hc
    rw [norm_mul]
    exact (mul_le_mul hc hprod (norm_nonneg _)
      (div_nonneg (mul_nonneg hB (pow_nonneg (by positivity) _)) (pow_nonneg hρ.le _))).trans
      (p3r_paramTerm_bound_aux hρ hB hW hdeg)
  have hsum : ‖paramExtract P f qFn j hj α x‖ ≤
      ∑ β ∈ matchingFinset P j hj α,
        B * ((((P.matchDegree j hj α : ℕ) : ℝ) + 1) * (W / ρ + 1)) ^ (P.matchDegree j hj α) := by
    unfold paramExtract
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

set_option maxHeartbeats 16000000 in
/-- Later transition jets at the inner replacement of the infinite-anchor kernels (`j = l`, `r < l`): in the inner
bins the family transition of the profile-truncated formal kernels, plus the extraction of the difference with the
infinite-anchor kernels, which is `O(e^{-c |q|})` on the fringe balls, where `|q| ≥ M₁ Re Z_l` for every `M₁`.
Source: `06-additive.tex:1385–1420`; `07-regular.tex:478–509,535–557`. -/
theorem later_jets_P3ret_proof (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (t : TransitionRequest m)
    (ht : t ∈ (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.transitions)
    (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word)) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hlast : t.band.val + 1 < m) (hr : min (primaryLead (G.primary r0)).val (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0)))) < t.band.val) (hj : t.band.val = (primaryLead (G.primary r0)).val) :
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
  have hrj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) < t.band.val := by
    rcases Nat.lt_or_ge (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) with h | h
    · rw [min_eq_left h.le] at hr; omega
    · rw [min_eq_right h] at hr; exact hr
  have hjl : t.band.val ≤ (primaryLead (G.primary r0)).val := hj.le
  have hdep := dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))
  have hsl : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := by
    have := hdep.2; omega
  have hnotmin : ¬ t.band.val ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) := by
    intro h; exact absurd (lt_of_le_of_lt h hr) (lt_irrefl _)
  have hQsub : additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) t.sign ⊆
      additiveInnerRoom X.threshold X.angle t.sign := additiveInnerRoom_threeQuarters_subset X t.sign
  let νf : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) →
      Space m := fun e => largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2
  let Bf : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => matchesBoundAux P t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) t.band.val + 1
  let Qd : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ :=
    fun e => P.matchDegree t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e))
  -- the comparison of the infinite-anchor kernels with their formal series
  have hcmp : ∀ e : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))),
      ∃ C c κc Q₀ : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 ≤ κc ∧ (e ∈ S →
        ∀ (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) (p : ℤ),
          (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G →
          y.2.1 ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) t.sign →
          invClockInner X G (y.1, y.2.2) = (y.2.1)⁻¹ →
          Q₀ ≤ ‖y.2.1‖ → (1 / 8) * ‖y.2.1‖ ≤ binAnchor p → binAnchor p ≤ 8 * ‖y.2.1‖ →
          ‖additiveInfiniteInner hmodel X G r0 word t.sign n' e.1 (logChoiceUnitCount e.2.1)
              (logChoiceUnitCount e.2.2) (Bf e) y -
            additiveInfiniteFormalKernel hmodel X G word t.sign n' e.1 r0 (logChoiceUnitCount e.2.1)
              (logChoiceUnitCount e.2.2) (Bf e) p y‖ ≤
          C * (1 + ‖y.1‖) ^ κc * Real.exp (-(c * ‖y.2.1‖))) := by
    intro e
    by_cases he : e ∈ S
    · obtain ⟨C, c, κc, Q₀, h1, h2, h3, h⟩ := additiveInfinite_formalKernel_bound hmodel X G hc word t.sign n'
        e.1 (Finset.mem_sigma.mp he).1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Bf e)
      exact ⟨C, c, κc, Q₀, h1, h2, h3, fun _ => h⟩
    · exact ⟨0, 1, 0, 0, le_rfl, one_pos, le_rfl, fun h => absurd h he⟩
  choose Cc cc κc Q₀ hCc0 hcc0 hκc0 hcmpb using hcmp
  -- the ratio of the inner clock to the own real part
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
  let Dk : ℤ → (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) →
      (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ := fun p e y =>
    additiveInfiniteInner hmodel X G r0 word t.sign n' e.1 (logChoiceUnitCount e.2.1)
        (logChoiceUnitCount e.2.2) (Bf e) y -
      additiveInfiniteFormalKernel hmodel X G word t.sign n' e.1 r0 (logChoiceUnitCount e.2.1)
        (logChoiceUnitCount e.2.2) (Bf e) p y
  have hDan : ∀ p e, AnalyticOnNhd ℂ (Dk p e)
      {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧
        y.2.1 ∈ additiveInnerRoom X.threshold X.angle t.sign} :=
    fun p e y hy =>
      (analyticOnNhd_additiveInfiniteInner_innerRoom hmodel X G r0 word t.sign n' e.1 _ _ _ y hy).sub
        (analyticOnNhd_additiveInfiniteFormalKernel_wideRoom hmodel X G word t.sign n' e.1 r0 _ _ _ p y hy.1)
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
  obtain ⟨Ll, hLl0, hLl⟩ := nodeScaleLog_lipschitz_retained X G t.band.val (primaryLead (G.primary r0))
    (by omega)
  have hnotHq1 : ¬ P.Early (t.band.val + 1) (slotHq m) := by
    show ¬ flagFirstIndex (P.exponent (slotHq m)) < t.band.val + 1
    rw [flagFirstIndex_slotHq hmodel X G hc]; omega
  refine later_jets_of_binned_family_room_fun hmodel X G word R' T hrooms t ht hlast.le
    (additiveTransitionFun hmodel X G word t tr.terms) S νf
    (fun e => largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun p e => additiveInfiniteFormalKernel hmodel X G word t.sign n' e.1 r0
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Bf e) p)
    (innerLeadLog G r0) (chartClock0Val G) hqan
    (fun _ => {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧
      y.2.1 ∈ additiveInnerRoom X.threshold X.angle t.sign}) (fun _ => hUopen)
    (fun r y => chartClock0Val G y ∈ additiveInnerRoom (X.threshold + 1 / 2) (3 / 4 * X.angle) t.sign ∧
      M₁ * r ≤ ‖chartClock0Val G y‖)
    ?hgood ?han ⟨Ll, hLl0, fun x₀ x h₀ h₁ => ?hlip⟩
    (fun e he => Set.mem_union_right _
      ⟨r0, t.sign, n', e.1, e.2.1, e.2.2, hc, (Finset.mem_sigma.mp he).1, rfl⟩)
    (fun e => analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2)
    (fun p e y hy => analyticOnNhd_additiveInfiniteFormalKernel_wideRoom hmodel X G word t.sign n' e.1 r0
      _ _ _ p y hy.1)
    ?hkbd
    (fun e he => laterTermLoss_le_sideWeight hmodel X G word R' t ht _
      (largeTerm_count_le hmodel X G word hc t e he))
    ?hroom rem ?hremAn ?hremBd ?hid
  case han =>
    intro x hx
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hx).1.1.1.1.1
    exact analyticAt_const.add (analyticAt_nodeScaleLog _ _ hE)
  case hlip =>
    have h := hLl x₀ x h₀ h₁
    have heq : innerLeadLog G r0 x - innerLeadLog G r0 x₀ =
        nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x -
          nodeScaleLog (additiveChartExtension G) (primaryLead (G.primary r0)) x₀ := by
      simp only [innerLeadLog]; ring
    rw [heq]; exact h
  case hkbd =>
    intro Y e he
    obtain ⟨Mk, hMk0, hMk⟩ := additiveInfiniteFormalKernel_late_bound hmodel X G hc word t.sign n' e.1
      (Finset.mem_sigma.mp he).1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Bf e) Y
    refine ⟨Mk, hMk0, fun y p y' _ hp hmid _ hY hlate _ _ => hMk y p y' (chartClock0Val G y) hp hmid hY ?_⟩
    rw [hlate _ hnotHq1]
    simp only [FlagPresentation.pointAt]
    exact if_neg hnotHq1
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
    exact additiveTransitionFun_P3P4_family hmodel X G word hc t hband hpres hrj hj hlast tr.terms
      (fun c hc' => ((tr.exact_terms c).mp hc').1) x h0 h1 (hQsub hg.1)
  case hremAn =>
    intro p x hx32 _ _ _ _ hU0 _
    have hgeom : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith) hx32
    have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
      (additiveGeomOrdDomain_subset_target X G hgeom).1.1.1.1.1
    refine Finset.analyticAt_fun_sum _ fun e _ => ?_
    refine (analyticAt_comp_of (analyticAt_complexOrdinaryPart_local x)
      (analyticOnNhd_largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 _ hgeom)).mul
      ((analyticAt_flagShiftFrom_local _ _ _ hE).mul ?_)
    exact analyticAt_paramExtract P (hDan p e) _ _ _ hgeom (hqan x hgeom) hU0
  case hgood =>
    obtain ⟨Lg, hLg0, hmot⟩ := chartClock0Val_motion_primary X G r0 hc t.band.val hjl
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
    refine ⟨1 / (4 * (Lg + 1)), ⟨Hc.comparisons ++ (Hph.comparisons ++ Hmod.comparisons)⟩,
      by positivity, ?_, ?_⟩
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
      have hmargin : chartClock0Val G ((T.test i').input z) ∈
          additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) t.sign := by
        unfold additivePrefixDomain at hdom
        simp only [hc] at hdom
        rw [if_neg hnotmin, if_pos hjl] at hdom
        exact hdom.2.2
      have hx₀ : complexOrdinaryPart ((T.test i').input z) ∈
          Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) :=
        Metric.ball_subset_ball (by linarith) hball0
      have hd := hmot ((T.test i').input z) y hx₀ hy32
      have hlt : ‖chartClock0Val G y - chartClock0Val G ((T.test i').input z)‖ < 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hmotion hLg0
        have h2 : Lg * (1 / (4 * (Lg + 1))) < 1 / 2 := by
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      refine ⟨additiveInnerRoom_ball_half_subset X t.sign hmargin
        (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt), ?_⟩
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
    refine ⟨(∑ e ∈ S, |Q₀ e|) / M₁ + 1, fun ρ Kf hρ hρ1 hKf1 => ?_⟩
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
    refine ⟨∑ e ∈ S, Ko e * Real.exp (∑ l : Fin m, |νf e l|) * (card e * Ct e * Real.exp (((1 : ℕ) : ℝ) * |(0 : ℝ)|) *
        ((((Qd e : ℝ) + 1) * (2 * Kf / ρ + 1)) ^ (Qd e)) * Real.exp ((Qd e : ℝ) * em)),
      Finset.sum_nonneg fun e _ => by have := hKo0 e; have := hCt0 e; positivity, ?_⟩
    intro r sw p y hsw0 hswmin hMr hr0 hy32 hpoly hcur hlat hRj hRjup hfac hpwin hg
    obtain ⟨hqroom, hqlow⟩ := hg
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
        have := (div_le_iff₀ hM₁pos).mp (show (∑ e ∈ S, |Q₀ e|) / M₁ ≤ r by linarith)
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
    have hwin1 : (innerLeadLog G r0 y).re ≤ (p : ℝ) / 16 + 1 / 4 := by
      rw [abs_le] at hpwin; linarith [hpwin.2]
    have hwin2 : (p : ℝ) / 16 - 1 / 4 ≤ (innerLeadLog G r0 y).re := by
      rw [abs_le] at hpwin; linarith [hpwin.1]
    have he1 : Real.exp (1 / 4 : ℝ) ≤ 3 := by
      have h1 : Real.exp (1 / 4 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have h2 := Real.exp_one_lt_d9
      linarith
    have hE1 : Real.exp (innerLeadLog G r0 y).re ≤ 3 * binAnchor p := by
      unfold binAnchor
      calc Real.exp (innerLeadLog G r0 y).re ≤ Real.exp ((p : ℝ) / 16 + 1 / 4) := Real.exp_le_exp.mpr hwin1
        _ = Real.exp ((p : ℝ) / 16) * Real.exp (1 / 4) := Real.exp_add _ _
        _ ≤ Real.exp ((p : ℝ) / 16) * 3 := mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
        _ = 3 * Real.exp ((p : ℝ) / 16) := by ring
    have hE2 : binAnchor p ≤ 3 * Real.exp (innerLeadLog G r0 y).re := by
      unfold binAnchor
      calc Real.exp ((p : ℝ) / 16) ≤ Real.exp ((innerLeadLog G r0 y).re + 1 / 4) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (innerLeadLog G r0 y).re * Real.exp (1 / 4) := Real.exp_add _ _
        _ ≤ Real.exp (innerLeadLog G r0 y).re * 3 := mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
        _ = 3 * Real.exp (innerLeadLog G r0 y).re := by ring
    have hEpos := Real.exp_pos (innerLeadLog G r0 y).re
    have hbin1 : (1 / 8) * ‖chartClock0Val G y‖ ≤ binAnchor p := by
      rw [hqnorm]; nlinarith
    have hbin2 : binAnchor p ≤ 8 * ‖chartClock0Val G y‖ := by
      rw [hqnorm]; nlinarith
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
            Ct e * Real.exp (-(((1 : ℕ) : ℝ) * (cc e * ‖chartClock0Val G y‖))) := by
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
      refine ⟨hDan p e _ ⟨additiveGeomMidRoom_subset_wideRoom hmodel X G hmid, hQsub hqroom⟩, ?_⟩
      have hb := hcmpb e he ((P.pointAt t.band.val y).1 + v, (chartClock0Val G y, complexOrdinaryPart y)) p
        hmid hqroom hinv (hQ₀ e he) hbin1 hbin2
      refine hb.trans ?_
      rw [Nat.cast_one, one_mul]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hCc0 e)) (Real.exp_pos _).le
      exact Real.rpow_le_rpow (by positivity) (by linarith) (hκc0 e)
    have hpe := norm_paramExtract_le_of_polydisc_param P hP0 (Dk p e) (chartClock0Val G) t.band.val
      t.band.isLt.le (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (νf e)) y
      (ρ := ρ / 2) (B := Ct e * Real.exp (-(((1 : ℕ) : ℝ) * (cc e * ‖chartClock0Val G y‖))))
      (W := Kf * Real.exp (em * (r + 1))) (by positivity) (by have := hCt0 e; positivity) (by positivity)
      hf hsh2
    have hL : 3 / 4 * (4 / 3 * cc e * M₁) * r - 0 ≤ cc e * ‖chartClock0Val G y‖ := by
      have := mul_le_mul_of_nonneg_left hqlow (hcc0 e).le
      nlinarith
    have hN : max 0 t.budget + 1 + (∑ l : Fin m, |νf e l|) + (Qd e : ℝ) * em ≤
        3 / 4 * ((1 : ℕ) : ℝ) * (4 / 3 * cc e * M₁) := by
      have := hM₁e e he
      rw [Nat.cast_one]; linarith
    exact later_tail_scalar (hKo e _ hy32) (norm_nonneg _) (norm_nonneg _) hsh (norm_nonneg _) hpe
      (by positivity) (hCt0 e) (by linarith) hρ hem0 hr0 hL hN

end Hilbert16.AdditiveA

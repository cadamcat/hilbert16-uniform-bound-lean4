import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeTerminalBoundedCoeff
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BoundedPrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.BoundedFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.BoundedKey
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.GeomRoom
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeAssembly
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.ParamExtractLast
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.SeriesCoeff
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomExponentLead
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The terminal identity for a bounded inner clock

For an ordinary (bounded) inner clock, the coefficient of the canonical terminal array at an exponent
`ν` is the germ of the prefix value at the last band and label `ν`, read at the real ordinary points
with free coordinates `1`.
Source: `06-additive.tex:1173–1252,1389–1434,1713–1748`; `07-regular.tex:433–509`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

section Case

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
  (G : PrimitiveFlagMap model D)

theorem geom_an_boundedLastFun {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℕ) (δ : Fin π.2 → Option (Fin m)) (B : ℕ)
    {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n} (hy : y ∈ additiveGeomRoom hmodel X G) :
    AnalyticAt ℂ (additiveBoundedLastFun hmodel X G word sign n' π δ B) y :=
  (geom_an_boundedPrefactorUnit hmodel X G _ _ hy).mul
    (Finset.analyticAt_fun_sum _ fun κ0 _ => Finset.analyticAt_fun_sum _ fun κ1 _ =>
      ((((geom_an_boundedFormal X G word sign n' π ![κ0, κ1] hc) y.2 hy.1).comp analyticAt_snd).mul
        ((geom_an_boundedGenFun hmodel X G 0 hy).pow κ0)).mul
        ((geom_an_boundedGenFun hmodel X G 1 hy).pow κ1))

/-- The last-band coefficient identity of a bounded inner clock, for one prefactor and one choice of
logarithms. -/
theorem additiveBounded_key {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (word : List (Fin a)) (sign : Bool) {N : ℕ}
    {π : ℤ × ℕ} (hπ : π ∈ X.boundedPrefactors word sign N) (δ : Fin π.2 → Option (Fin m))
    (α : Space m) :
    (Function.support fun κ : Fin 2 → ℕ => X.terminal.boundedGerm G v word sign (N, π, κ) *
        ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
          boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ) y *
            ∏ g, additiveBoundedGenFun hmodel X G g y ^ κ g)).coeff (exponentOfCoordinates m α)).Finite ∧
      ((additiveGeomPresentation hmodel X G).flagEvaluation
          (additiveBoundedLastFun hmodel X G word sign N π δ
            (matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl α m + 1))).coeff
          (exponentOfCoordinates m α) =
        ∑ᶠ κ : Fin 2 → ℕ, X.terminal.boundedGerm G v word sign (N, π, κ) *
          ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
            boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ) y *
              ∏ g, additiveBoundedGenFun hmodel X G g y ^ κ g)).coeff (exponentOfCoordinates m α) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B, B = matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl α m + 1 :=
    ⟨_, rfl⟩
  rw [← hB]
  set P := additiveGeomPresentation hmodel X G
  have hVo : IsOpen (additiveGeomOrdDomain X G) := Metric.isOpen_ball
  have hcA : ∀ κ : Fin 2 → ℕ, AnalyticOnNhd ℂ
      (fun w => X.boundedFormal word sign N π κ (chartClock0Ord G w) (chartBoundedOrd G w))
      (additiveGeomOrdDomain X G) := fun κ => geom_an_boundedFormal X G word sign N π κ hc
  have hrest : ∀ κ0 κ1 : ℕ, P.SmallAnalytic (fun y =>
      boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ) y *
        (y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y)) ^ κ0 *
        (additiveSmallArgs hmodel X G y 2) ^ κ1) := fun κ0 κ1 =>
    teSA_geom hmodel X G fun y hy => ((geom_an_boundedPrefactorUnit hmodel X G _ _ hy).mul
      ((geom_an_boundedGenFun hmodel X G 0 hy).pow κ0)).mul ((geom_an_boundedGenFun hmodel X G 1 hy).pow κ1)
  have hcS : ∀ κ : Fin 2 → ℕ, P.SmallAnalytic (fun y =>
      X.boundedFormal word sign N π κ (chartClock0Ord G y.2) (chartBoundedOrd G y.2)) :=
    fun κ => teSA_ordinary P _ hVo (complexify_mem_geomOrd X G) (hcA κ)
  have hLHS : (P.flagEvaluation (additiveBoundedLastFun hmodel X G word sign N π δ B)).coeff
      (exponentOfCoordinates m α) =
      ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
        ordinaryGermAt b (fun t => X.boundedFormal word sign N π ![κ0, κ1]
          (chartClock0Ord G (complexify t)) (chartBoundedOrd G (complexify t))) *
          boundedTermCoeff hmodel X G π.1 (logChoiceUnitCount δ) α κ0 κ1 := by
    have hfun : additiveBoundedLastFun hmodel X G word sign N π δ B = fun y =>
        ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
          X.boundedFormal word sign N π ![κ0, κ1] (chartClock0Ord G y.2) (chartBoundedOrd G y.2) *
            (boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ) y *
              (y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y)) ^ κ0 *
              (additiveSmallArgs hmodel X G y 2) ^ κ1) := by
      funext y
      unfold additiveBoundedLastFun
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ0 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ1 _ => ?_
      ring
    have hsa : ∀ κ0 κ1 : ℕ, P.SmallAnalytic (fun y =>
        X.boundedFormal word sign N π ![κ0, κ1] (chartClock0Ord G y.2) (chartBoundedOrd G y.2) *
          (boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ) y *
            (y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y)) ^ κ0 *
            (additiveSmallArgs hmodel X G y 2) ^ κ1)) := fun κ0 κ1 =>
      teSA_mul P (hcS _) (hrest κ0 κ1)
    rw [hfun, teEval_sum P _ (fun κ0 _ => teSA_sum P _ fun κ1 _ => hsa κ0 κ1), teCoeff_sum]
    refine Finset.sum_congr rfl fun κ0 _ => ?_
    rw [teEval_sum P _ (fun κ1 _ => hsa κ0 κ1), teCoeff_sum]
    refine Finset.sum_congr rfl fun κ1 _ => ?_
    rw [P.flagEvaluation_mul (hcS _) (hrest κ0 κ1)]
    have hO := teEval_ordinary P
      (fun w => X.boundedFormal word sign N π ![κ0, κ1] (chartClock0Ord G w) (chartBoundedOrd G w))
    rw [hO, teCoeff_const_mul]
    rfl
  obtain ⟨T4, hT4⟩ : ∃ T4 : Finset (Fin 2 → ℕ), T4 = (Finset.range B ×ˢ Finset.range B).image
      (fun q : ℕ × ℕ => ![q.1, q.2]) := ⟨_, rfl⟩
  have hκeq : ∀ κ : Fin 2 → ℕ, κ = ![κ 0, κ 1] := fun κ => by
    funext i
    fin_cases i <;> rfl
  have hsupp : (Function.support fun κ : Fin 2 → ℕ => X.terminal.boundedGerm G v word sign (N, π, κ) *
      (P.flagEvaluation (fun y => boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ) y *
        ∏ g, additiveBoundedGenFun hmodel X G g y ^ κ g)).coeff (exponentOfCoordinates m α)) ⊆ ↑T4 := by
    intro κ hκ
    rw [Function.mem_support, boundedGenCoeff_eq] at hκ
    have hA : boundedTermCoeff hmodel X G π.1 (logChoiceUnitCount δ) α (κ 0) (κ 1) ≠ 0 :=
      fun h => hκ (by rw [h, mul_zero])
    have h0 : κ 0 < B := by
      by_contra hcon
      exact hA (boundedTermCoeff_eq_zero hmodel X G hc _ _ α _ _ (Or.inl (hB ▸ not_lt.mp hcon)))
    have h1 : κ 1 < B := by
      by_contra hcon
      exact hA (boundedTermCoeff_eq_zero hmodel X G hc _ _ α _ _ (Or.inr (hB ▸ not_lt.mp hcon)))
    rw [Finset.mem_coe, hT4, Finset.mem_image]
    exact ⟨(κ 0, κ 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr h0, Finset.mem_range.mpr h1⟩,
      (hκeq κ).symm⟩
  refine ⟨(Finset.finite_toSet T4).subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, hT4, Finset.sum_image, hLHS, Finset.sum_product]
  · refine Finset.sum_congr rfl fun κ0 _ => Finset.sum_congr rfl fun κ1 _ => ?_
    rw [boundedGerm_eq X G hc word sign hπ, boundedGenCoeff_eq]
    rfl
  · intro p _ q _ hpq
    have h0 := congrFun hpq 0
    have h1 := congrFun hpq 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    exact Prod.ext h0 h1

/-- At the last band, the prefix value of a bounded inner clock is its last branch. -/
theorem additivePrefixValue_last_ordinary {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (word : List (Fin a)) (sign : Bool) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign m le_rfl ν x =
      ∑ π ∈ X.boundedPrefactors word sign (additiveCharge hmodel G ν),
        ∑ δ : Fin π.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) m
              (boundedPrefactorShift hmodel X G (additiveCharge hmodel G ν) π.1 δ) x *
            boundedPrefactorOrd hmodel X G (additiveCharge hmodel G ν) π.1 δ (complexOrdinaryPart x) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (fun y => additiveBoundedLastFun hmodel X G word sign (additiveCharge hmodel G ν) π δ
                (matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl
                  (ν - restrictSpacePrefix m le_rfl
                    (boundedPrefactorShift hmodel X G (additiveCharge hmodel G ν) π.1 δ)) m + 1)
                (y.1, y.2.2))
              (fun _ => 0) m le_rfl
              (ν - restrictSpacePrefix m le_rfl
                (boundedPrefactorShift hmodel X G (additiveCharge hmodel G ν) π.1 δ)) x := by
  have hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < m :=
    flagFirstIndex_lt_of_pos_local (outerLead_coeff_pos_local hmodel G).1
  unfold additivePrefixValue
  dsimp only
  cases hc' : G.clockExpression 0 with
  | primary r0 =>
      rw [hc] at hc'
      cases hc'
  | ordinary v' =>
      dsimp only
      rw [if_neg (not_le.mpr hs)]
      rfl

theorem boundedPrefactorOrd_germ_analyticAt (N : ℕ) (bpow : ℤ) {fpow : ℕ}
    (δ : Fin fpow → Option (Fin m)) :
    AnalyticAt ℝ (fun t : Space n => boundedPrefactorOrd hmodel X G N bpow δ (complexify t)) b :=
  teAnalyticAt_comp_complexify
    (analyticOnNhd_boundedPrefactorOrd hmodel X G N bpow δ _ (complexify_mem_geomOrd X G))

/-- The germ of the last prefix value of a bounded inner clock. -/
theorem additivePrefixValue_last_ordinary_germ {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (word : List (Fin a)) (sign : Bool) (ν : Space m) :
    ordinaryGermAt b (fun t => additivePrefixValue hmodel X G word sign m le_rfl ν
        (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ)))) =
      ∑ π ∈ X.boundedPrefactors word sign (additiveCharge hmodel G ν),
        ∑ δ : Fin π.2 → Option (Fin m),
          ordinaryGermAt b (fun t =>
              boundedPrefactorOrd hmodel X G (additiveCharge hmodel G ν) π.1 δ (complexify t)) *
            ((additiveGeomPresentation hmodel X G).flagEvaluation
              (additiveBoundedLastFun hmodel X G word sign (additiveCharge hmodel G ν) π δ
                (matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl
                  (ν - boundedPrefactorShift hmodel X G (additiveCharge hmodel G ν) π.1 δ) m + 1))).coeff
              (exponentOfCoordinates m
                (ν - boundedPrefactorShift hmodel X G (additiveCharge hmodel G ν) π.1 δ)) := by
  classical
  have hcount : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  have hPE := fun (π : ℤ × ℕ) (δ : Fin π.2 → Option (Fin m)) =>
    paramExtract_last_germ (k := k) (additiveGeomPresentation hmodel X G) hcount
      (f := additiveBoundedLastFun hmodel X G word sign (additiveCharge hmodel G ν) π δ
        (matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl
          (ν - boundedPrefactorShift hmodel X G (additiveCharge hmodel G ν) π.1 δ) m + 1))
      (teSA_geom hmodel X G fun y hy => geom_an_boundedLastFun hmodel X G hc word sign _ π δ _ hy)
      (complexify_mem_geomOrd X G)
      (ν - boundedPrefactorShift hmodel X G (additiveCharge hmodel G ν) π.1 δ)
  have hfun : (fun t : Space n => additivePrefixValue hmodel X G word sign m le_rfl ν
      (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ)))) = fun t =>
      ∑ π ∈ X.boundedPrefactors word sign (additiveCharge hmodel G ν),
        ∑ δ : Fin π.2 → Option (Fin m),
          boundedPrefactorOrd hmodel X G (additiveCharge hmodel G ν) π.1 δ (complexify t) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (fun y => additiveBoundedLastFun hmodel X G word sign (additiveCharge hmodel G ν) π δ
                (matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl
                  (ν - boundedPrefactorShift hmodel X G (additiveCharge hmodel G ν) π.1 δ) m + 1)
                (y.1, y.2.2))
              (fun _ => 0) m le_rfl
              (ν - boundedPrefactorShift hmodel X G (additiveCharge hmodel G ν) π.1 δ)
              (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ))) := by
    funext t
    rw [additivePrefixValue_last_ordinary hmodel X G hc word sign ν]
    simp only [flagShiftFrom_last_one, one_mul, complexOrdinaryPart_append_one]
    rfl
  rw [hfun, teGerm_sum]
  · refine Finset.sum_congr rfl fun π _ => ?_
    rw [teGerm_sum]
    · refine Finset.sum_congr rfl fun δ _ => ?_
      rw [teGerm_mul (boundedPrefactorOrd_germ_analyticAt hmodel X G _ π.1 δ) (hPE π δ).1,
        (hPE π δ).2]
    · intro δ _
      exact (boundedPrefactorOrd_germ_analyticAt hmodel X G _ π.1 δ).mul (hPE π δ).1
  · intro π _
    exact Finset.analyticAt_fun_sum _ fun δ _ =>
      (boundedPrefactorOrd_germ_analyticAt hmodel X G _ π.1 δ).mul (hPE π δ).1

/-- The node-`i` coordinate of a bounded prefactor shift is the charge times the leading outer
coefficient. -/
theorem boundedPrefactorShift_lead (N : ℕ) (bpow : ℤ) {fpow : ℕ} (δ : Fin fpow → Option (Fin m)) :
    boundedPrefactorShift hmodel X G N bpow δ (additiveOuterLeadNode hmodel G) =
      N * additiveOuterLeadCoeff hmodel G := by
  have hcb := (chargeBaseShift_leading_local hmodel G).2.1
  have hlcs : ∀ o : Option (Fin m),
      logChoiceShift F (additiveOuterLeadNode hmodel G) o (additiveOuterLeadNode hmodel G) = 0 := by
    intro o
    cases o with
    | none => rfl
    | some v =>
        simp only [logChoiceShift]
        split_ifs with hv
        · have hvl : additiveOuterLeadNode hmodel G < v := by
            by_contra hcon
            exact hv (F.triangular _ v (not_lt.mp hcon))
          simp [F.triangular v _ (le_of_lt hvl)]
        · rfl
  show ((N : ℝ) • chargeBaseShift hmodel G -
      ((bpow : ℝ) / X.denominator) • F.coefficient (additiveOuterLeadNode hmodel G) +
      (∑ t, logChoiceShift F (additiveOuterLeadNode hmodel G) (δ t)))
        (additiveOuterLeadNode hmodel G) = _
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [F.triangular _ _ le_rfl, hcb, Finset.sum_eq_zero fun t _ => hlcs (δ t)]
  ring

/-- Coefficients of flag evaluations vanish at bounded prefactor shifts of another charge. -/
theorem flagEvaluation_coeff_eq_zero_of_charge_bounded {N : ℕ} (bpow : ℤ) {fpow : ℕ}
    (δ : Fin fpow → Option (Fin m)) (ν : Space m)
    (hN : N ≠ additiveCharge hmodel G ν) (f : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ) :
    ((additiveGeomPresentation hmodel X G).flagEvaluation f).coeff
      (exponentOfCoordinates m (ν - boundedPrefactorShift hmodel X G N bpow δ)) = 0 := by
  apply teEval_coeff_eq_zero
  intro β hβ
  exfalso
  apply hN
  have h := congrArg (exponentCoordinates m) hβ
  unfold FlagPresentation.productExponent at h
  rw [exponentCoordinates_ofCoordinates, exponentCoordinates_ofCoordinates] at h
  have hz : ∀ t : Fin (5 + 6 * m),
      additiveGeomExponent hmodel X G t (additiveOuterLeadNode hmodel G) = 0 :=
    fun t => additiveGeomExponent_eq_zero_of_le_lead hmodel X G t le_rfl
  have hi : (0 : ℝ) = ν (additiveOuterLeadNode hmodel G) -
      boundedPrefactorShift hmodel X G N bpow δ (additiveOuterLeadNode hmodel G) := by
    have h' := congrFun h (additiveOuterLeadNode hmodel G)
    rw [Finset.sum_apply, Pi.sub_apply] at h'
    rw [← h']
    symm
    refine Finset.sum_eq_zero fun t _ => ?_
    show (β t : ℝ) * additiveGeomExponent hmodel X G t (additiveOuterLeadNode hmodel G) = 0
    rw [hz t, mul_zero]
  rw [boundedPrefactorShift_lead hmodel X G] at hi
  have hA := additiveOuterLeadCoeff_pos hmodel G
  have hνi : ν (additiveOuterLeadNode hmodel G) / additiveOuterLeadCoeff hmodel G = N := by
    field_simp
    linarith
  unfold additiveCharge
  rw [dif_pos (additiveOuterLeadNode hmodel G).isLt]
  have : ν ⟨(additiveOuterLeadNode hmodel G).val, (additiveOuterLeadNode hmodel G).isLt⟩ /
      additiveOuterLeadCoeff hmodel G = N := hνi
  rw [this]
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  constructor <;> push_cast <;> linarith

/-- The coefficient of a formal monomial of a bounded inner clock at an exponent. -/
theorem boundedMonomial_coeff {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (p : ℕ × (ℤ × ℕ) × (Fin 2 → ℕ)) (ν : Space m) :
    (X.terminal.boundedMonomial G p).coeff (exponentOfCoordinates m ν) =
      ∑ δ : Fin p.2.1.2 → Option (Fin m),
        ordinaryGermAt b (fun t => boundedPrefactorOrd hmodel X G p.1 p.2.1.1 δ (complexify t)) *
          ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
            boundedPrefactorUnit hmodel X G p.2.1.1 (logChoiceUnitCount δ) y *
              ∏ g, additiveBoundedGenFun hmodel X G g y ^ p.2.2 g)).coeff
            (exponentOfCoordinates m (ν - boundedPrefactorShift hmodel X G p.1 p.2.1.1 δ)) := by
  rw [boundedMonomial_eq hmodel X G hc p, teCoeff_sum]
  exact Finset.sum_congr rfl fun δ _ => teCoeff_const_mono_mul _ _ _ _

/-- The terminal identity for a bounded inner clock. -/
theorem additiveTerminal_coeff_ordinary {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (word : List (Fin a)) (sign : Bool) (ν : Space m) :
    ((additiveATerminalArray X.terminal G word) sign).coeff (exponentOfCoordinates m ν) =
      ordinaryGermAt b (fun t => additivePrefixValue hmodel X G word sign m le_rfl ν
        (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ)))) := by
  classical
  rw [additiveChargeTerminal_coeff_bounded hmodel X G hc word sign,
    additivePrefixValue_last_ordinary_germ hmodel X G hc word sign ν]
  set n' := additiveCharge hmodel G ν with hn'
  set μ := exponentOfCoordinates m ν with hμ
  let C : ∀ (N : ℕ) (π : ℤ × ℕ), (Fin π.2 → Option (Fin m)) → (Fin 2 → ℕ) → ComplexOrdinaryGerm b :=
    fun N π δ κ => ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
      boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ) y *
        ∏ g, additiveBoundedGenFun hmodel X G g y ^ κ g)).coeff
      (exponentOfCoordinates m (ν - boundedPrefactorShift hmodel X G N π.1 δ))
  let O : ∀ (N : ℕ) (π : ℤ × ℕ), (Fin π.2 → Option (Fin m)) → ComplexOrdinaryGerm b :=
    fun N π δ => ordinaryGermAt b (fun t => boundedPrefactorOrd hmodel X G N π.1 δ (complexify t))
  let L : ℕ → (ℤ × ℕ) → (Fin 2 → ℕ) → ComplexOrdinaryGerm b :=
    fun N π κ => X.terminal.boundedGerm G v word sign (N, π, κ)
  set Fn : ℕ × (ℤ × ℕ) × (Fin 2 → ℕ) → ComplexOrdinaryGerm b :=
    fun p => X.terminal.boundedGerm G v word sign p * (X.terminal.boundedMonomial G p).coeff μ with hFn
  have hF : ∀ N π κ, Fn (N, π, κ) = ∑ δ, O N π δ * (L N π κ * C N π δ κ) := by
    intro N π κ
    simp only [hFn]
    rw [hμ, boundedMonomial_coeff hmodel X G hc (N, π, κ) ν, Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    ring
  have hCz : ∀ N π δ κ, N ≠ n' → C N π δ κ = 0 := fun N π δ κ hN =>
    flagEvaluation_coeff_eq_zero_of_charge_bounded hmodel X G π.1 δ ν hN _
  have hLz : ∀ N π κ, π ∉ X.boundedPrefactors word sign N → L N π κ = 0 := fun N π κ hπ =>
    boundedGerm_eq_zero_of_not_mem X G word sign N π κ hπ
  have hkey := fun (π : ℤ × ℕ) (hπ : π ∈ X.boundedPrefactors word sign n')
      (δ : Fin π.2 → Option (Fin m)) =>
    additiveBounded_key hmodel X G hc word sign hπ δ (ν - boundedPrefactorShift hmodel X G n' π.1 δ)
  have hsupp : Function.support Fn ⊆ ⋃ π ∈ (X.boundedPrefactors word sign n' : Set (ℤ × ℕ)),
      ⋃ δ : Fin π.2 → Option (Fin m),
        (fun κ => (n', π, κ)) '' Function.support (fun κ => L n' π κ * C n' π δ κ) := by
    rintro ⟨N, π, κ⟩ hp
    rw [Function.mem_support, hF] at hp
    have hN : N = n' := by
      by_contra hN
      exact hp (Finset.sum_eq_zero fun δ _ => by rw [hCz N π δ κ hN, mul_zero, mul_zero])
    subst hN
    have hπ : π ∈ X.boundedPrefactors word sign n' := by
      by_contra hπ
      exact hp (Finset.sum_eq_zero fun δ _ => by rw [hLz n' π κ hπ, zero_mul, mul_zero])
    obtain ⟨δ, -, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    have hne : L n' π κ * C n' π δ κ ≠ 0 := fun h => hδ (by rw [h, mul_zero])
    simp only [Set.mem_iUnion, Set.mem_image, Function.mem_support]
    exact ⟨π, hπ, δ, κ, hne, rfl⟩
  have hfin : (Function.support Fn).Finite := by
    refine Set.Finite.subset ?_ hsupp
    refine Set.Finite.biUnion (X.boundedPrefactors word sign n').finite_toSet fun π hπ => ?_
    exact Set.finite_iUnion fun δ => ((hkey π hπ δ).1).image _
  have h1 : ∑ᶠ p, Fn p = ∑ᶠ q : (ℤ × ℕ) × (Fin 2 → ℕ), Fn (n', q) := by
    rw [finsum_curry Fn hfin]
    refine finsum_eq_single _ n' fun N hN => finsum_eq_zero_of_forall_eq_zero fun q => ?_
    obtain ⟨π, κ⟩ := q
    rw [hF]
    exact Finset.sum_eq_zero fun δ _ => by rw [hCz N π δ κ hN, mul_zero, mul_zero]
  have hfin' : (Function.support fun q : (ℤ × ℕ) × (Fin 2 → ℕ) => Fn (n', q)).Finite := by
    refine (hfin.image Prod.snd).subset fun q hq => ⟨(n', q), hq, rfl⟩
  have h2 : ∑ᶠ q : (ℤ × ℕ) × (Fin 2 → ℕ), Fn (n', q) =
      ∑ π ∈ X.boundedPrefactors word sign n', ∑ᶠ κ, Fn (n', π, κ) := by
    rw [finsum_curry (fun q : (ℤ × ℕ) × (Fin 2 → ℕ) => Fn (n', q)) hfin']
    refine finsum_eq_sum_of_support_subset _ fun π hπ => ?_
    rw [Finset.mem_coe]
    by_contra hπ'
    exact hπ (finsum_eq_zero_of_forall_eq_zero fun κ => by
      rw [hF]
      exact Finset.sum_eq_zero fun δ _ => by rw [hLz n' π κ hπ', zero_mul, mul_zero])
  rw [h1, h2]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hfδ : ∀ δ, Function.HasFiniteSupport (fun κ => O n' π δ * (L n' π κ * C n' π δ κ)) :=
    fun δ => ((hkey π hπ δ).1).subset fun κ hκ h =>
      hκ (by simp only at h ⊢; rw [h, mul_zero])
  rw [finsum_congr fun κ => hF n' π κ, ← sum_finsum_comm _ _ fun δ _ => hfδ δ]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [← mul_finsum' _ _ (hkey π hπ δ).1, (hkey π hπ δ).2]

end Case

end Hilbert16.AdditiveA

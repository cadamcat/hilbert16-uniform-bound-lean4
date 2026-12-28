import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.ChargeTerminalLargeCoeff
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.GeomRoom
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeKey
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.ParamExtractLast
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
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The terminal identity for a large inner clock

For a primary inner clock, the coefficient of the canonical terminal array at an exponent `ν` is the
germ of the prefix value at the last band and label `ν`, read at the real ordinary points with free
coordinates `1`.
Source: `06-additive.tex:1173–1252,1366–1434,1713–1748`; `07-regular.tex:433–509`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

theorem flagShiftFrom_last_one (E : FlagChartExtension D) (ν : Space m) (z : ComplexSpace (n + k)) :
    flagShiftFrom E m ν z = 1 := by
  unfold flagShiftFrom
  have hsum : ∑ l : Fin m, (if m ≤ l.val then (ν l : ℂ) * flagScales E z l else 0) = 0 :=
    Finset.sum_eq_zero fun l _ => if_neg (not_le.mpr l.isLt)
  rw [hsum, neg_zero, Complex.exp_zero]

theorem complexOrdinaryPart_append_one (w : ComplexSpace n) :
    complexOrdinaryPart (Fin.append w (fun _ : Fin k => (1 : ℂ))) = w := by
  funext j
  simp [complexOrdinaryPart, Fin.append_left]

section Assembly

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
  (G : PrimitiveFlagMap model D)

/-- At the last band, the prefix value of a primary inner clock is its last branch. -/
theorem additivePrefixValue_last_primary {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (word : List (Fin a)) (sign : Bool) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign m le_rfl ν x =
      ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G ν),
        ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) m
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G ν) π γ δ) x *
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G ν) π γ δ (complexOrdinaryPart x) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (fun y => additiveLargeLastFun hmodel X G r0 word sign (additiveCharge hmodel G ν) π γ δ
                (matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl
                  (ν - restrictSpacePrefix m le_rfl
                    (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G ν) π γ δ)) m + 1)
                (y.1, y.2.2))
              (fun _ => 0) m le_rfl
              (ν - restrictSpacePrefix m le_rfl
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G ν) π γ δ)) x := by
  have hl : (primaryLead (G.primary r0)).val < m := (primaryLead (G.primary r0)).isLt
  have hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < m :=
    flagFirstIndex_lt_of_pos_local (outerLead_coeff_pos_local hmodel G).1
  have hsl : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < m :=
    flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local (primaryLead_not_free_local _)).1
  unfold additivePrefixValue
  dsimp only
  cases hc' : G.clockExpression 0 with
  | ordinary v =>
      rw [hc] at hc'
      cases hc'
  | primary r0' =>
      rw [hc] at hc'
      cases hc'
      dsimp only
      have h1 : ¬ m ≤ min (primaryLead (G.primary r0)).val
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r0)))) :=
        not_le.mpr (lt_of_le_of_lt (min_le_left _ _) hl)
      have h2 : ¬ ((primaryLead (G.primary r0)).val < m ∧
          m ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :=
        fun h => absurd h.2 (not_le.mpr hs)
      have h3 : ¬ m ≤ (primaryLead (G.primary r0)).val := not_le.mpr hl
      have h4 : ¬ m ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := not_le.mpr hsl
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      rfl

theorem geom_an_largeLastFun (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m))
    (B : ℕ) {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n} (hy : y ∈ additiveGeomRoom hmodel X G) :
    AnalyticAt ℂ (additiveLargeLastFun hmodel X G r0 word sign n' π γ δ B) y :=
  (geom_an_largePrefactorUnit hmodel X G r0 π _ _ hy).mul
    (Finset.analyticAt_fun_sum _ fun jQ _ => Finset.analyticAt_fun_sum _ fun jq _ =>
      ((geom_an_formalSeries hmodel X G word sign n' π jQ jq hy).mul
        ((geom_an_invClockQ hmodel X G hy).pow jQ)).mul ((geom_an_invClockInner hmodel X G hy).pow jq))

theorem largePrefactorOrd_germ_analyticAt (r0 : Fin G.primaryCount) (N : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)) :
    AnalyticAt ℝ (fun t : Space n => largePrefactorOrd hmodel X G r0 N π γ δ (complexify t)) b :=
  teAnalyticAt_comp_complexify
    (analyticOnNhd_largePrefactorOrd hmodel X G r0 N π γ δ _ (complexify_mem_geomOrd X G))

/-- The germ of the last prefix value of a primary inner clock. -/
theorem additivePrefixValue_last_primary_germ {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (word : List (Fin a)) (sign : Bool) (ν : Space m) :
    ordinaryGermAt b (fun t => additivePrefixValue hmodel X G word sign m le_rfl ν
        (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ)))) =
      ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G ν),
        ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
          ordinaryGermAt b (fun t =>
              largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G ν) π γ δ (complexify t)) *
            ((additiveGeomPresentation hmodel X G).flagEvaluation
              (additiveLargeLastFun hmodel X G r0 word sign (additiveCharge hmodel G ν) π γ δ
                (matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl
                  (ν - largePrefactorShift hmodel X G r0 (additiveCharge hmodel G ν) π γ δ) m + 1))).coeff
              (exponentOfCoordinates m
                (ν - largePrefactorShift hmodel X G r0 (additiveCharge hmodel G ν) π γ δ)) := by
  classical
  have hcount : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  have hPE := fun (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m))
      (δ : Fin π.2.2.2 → Option (Fin m)) =>
    paramExtract_last_germ (k := k) (additiveGeomPresentation hmodel X G) hcount
      (f := additiveLargeLastFun hmodel X G r0 word sign (additiveCharge hmodel G ν) π γ δ
        (matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl
          (ν - largePrefactorShift hmodel X G r0 (additiveCharge hmodel G ν) π γ δ) m + 1))
      (teSA_geom hmodel X G fun y hy => geom_an_largeLastFun hmodel X G r0 word sign _ π γ δ _ hy)
      (complexify_mem_geomOrd X G)
      (ν - largePrefactorShift hmodel X G r0 (additiveCharge hmodel G ν) π γ δ)
  have hfun : (fun t : Space n => additivePrefixValue hmodel X G word sign m le_rfl ν
      (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ)))) = fun t =>
      ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G ν),
        ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G ν) π γ δ (complexify t) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (fun y => additiveLargeLastFun hmodel X G r0 word sign (additiveCharge hmodel G ν) π γ δ
                (matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl
                  (ν - largePrefactorShift hmodel X G r0 (additiveCharge hmodel G ν) π γ δ) m + 1)
                (y.1, y.2.2))
              (fun _ => 0) m le_rfl
              (ν - largePrefactorShift hmodel X G r0 (additiveCharge hmodel G ν) π γ δ)
              (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ))) := by
    funext t
    rw [additivePrefixValue_last_primary hmodel X G hc word sign ν]
    simp only [flagShiftFrom_last_one, one_mul, complexOrdinaryPart_append_one]
    rfl
  rw [hfun, teGerm_sum]
  · refine Finset.sum_congr rfl fun π _ => ?_
    rw [teGerm_sum]
    · refine Finset.sum_congr rfl fun γ _ => ?_
      rw [teGerm_sum]
      · refine Finset.sum_congr rfl fun δ _ => ?_
        rw [teGerm_mul (largePrefactorOrd_germ_analyticAt hmodel X G r0 _ π γ δ) (hPE π γ δ).1,
          (hPE π γ δ).2]
      · intro δ _
        exact (largePrefactorOrd_germ_analyticAt hmodel X G r0 _ π γ δ).mul (hPE π γ δ).1
    · intro γ _
      exact Finset.analyticAt_fun_sum _ fun δ _ =>
        (largePrefactorOrd_germ_analyticAt hmodel X G r0 _ π γ δ).mul (hPE π γ δ).1
  · intro π _
    exact Finset.analyticAt_fun_sum _ fun γ _ => Finset.analyticAt_fun_sum _ fun δ _ =>
      (largePrefactorOrd_germ_analyticAt hmodel X G r0 _ π γ δ).mul (hPE π γ δ).1

/-- The node-`i` coordinate of a prefactor shift is the charge times the leading outer coefficient. -/
theorem largePrefactorShift_lead {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (N : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m))
    (δ : Fin π.2.2.2 → Option (Fin m)) :
    largePrefactorShift hmodel X G r0 N π γ δ (additiveOuterLeadNode hmodel G) =
      N * additiveOuterLeadCoeff hmodel G := by
  have hil : additiveOuterLeadNode hmodel G < primaryLead (G.primary r0) :=
    (inner_retirement_order_local hmodel G hc).1
  have hcb := (chargeBaseShift_leading_local hmodel G).2.1
  have hlcs : ∀ (uLead : Fin m), additiveOuterLeadNode hmodel G ≤ uLead → ∀ o : Option (Fin m),
      logChoiceShift F uLead o (additiveOuterLeadNode hmodel G) = 0 := by
    intro uLead hu o
    cases o with
    | none => rfl
    | some v =>
        simp only [logChoiceShift]
        split_ifs with hv
        · have hvl : uLead < v := by
            by_contra hcon
            exact hv (F.triangular uLead v (not_lt.mp hcon))
          simp [F.triangular v _ (le_of_lt (lt_of_le_of_lt hu hvl))]
        · rfl
  show ((N : ℝ) • chargeBaseShift hmodel G -
      ((π.1 : ℝ) / X.denominator) • F.coefficient (primaryLead (G.primary r0)) -
      ((π.2.1 : ℝ) / X.denominator) • F.coefficient (additiveOuterLeadNode hmodel G) +
      (∑ t, logChoiceShift F (primaryLead (G.primary r0)) (γ t)) +
      (∑ t, logChoiceShift F (additiveOuterLeadNode hmodel G) (δ t)))
        (additiveOuterLeadNode hmodel G) = _
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [F.triangular _ _ (le_of_lt hil), F.triangular _ _ le_rfl, hcb,
    Finset.sum_eq_zero fun t _ => hlcs _ (le_of_lt hil) (γ t),
    Finset.sum_eq_zero fun t _ => hlcs _ le_rfl (δ t)]
  ring

/-- Coefficients of flag evaluations vanish at prefactor shifts of another charge. -/
theorem flagEvaluation_coeff_eq_zero_of_charge {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) {N : ℕ} (π : ℤ × ℤ × ℕ × ℕ)
    (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)) (ν : Space m)
    (hN : N ≠ additiveCharge hmodel G ν) (f : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ) :
    ((additiveGeomPresentation hmodel X G).flagEvaluation f).coeff
      (exponentOfCoordinates m (ν - largePrefactorShift hmodel X G r0 N π γ δ)) = 0 := by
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
      largePrefactorShift hmodel X G r0 N π γ δ (additiveOuterLeadNode hmodel G) := by
    have h' := congrFun h (additiveOuterLeadNode hmodel G)
    rw [Finset.sum_apply, Pi.sub_apply] at h'
    rw [← h']
    symm
    refine Finset.sum_eq_zero fun t _ => ?_
    show (β t : ℝ) * additiveGeomExponent hmodel X G t (additiveOuterLeadNode hmodel G) = 0
    rw [hz t, mul_zero]
  rw [largePrefactorShift_lead hmodel X G hc] at hi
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

end Assembly

end Hilbert16.AdditiveA

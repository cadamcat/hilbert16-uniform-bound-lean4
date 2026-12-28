import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallExtract
import Hilbert16.AdditiveA.Pending.PrefixBallFormalInner
import Hilbert16.AdditiveA.Pending.PrefixBallPointMotion
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Prefix values of a primary inner clock after both first indices on small balls
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The germ of the large prefactor in the ordinary inputs is holomorphic on the ordinary domain. -/
private theorem analyticAt_largePrefactorOrd_germ (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m))
    {w : ComplexSpace n} (hw : w ∈ additiveGeomOrdDomain X G) :
    AnalyticAt ℂ (fun z => largePrefactorOrd hmodel X G r0 n' π γ δ z) w := by
  let E := additiveChartExtension G
  have htarget := additiveGeomOrdDomain_subset_target X G hw
  have hE : w ∈ E.domain := htarget.1.1.1.1.1
  have hc0 : w ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
  have hc1 : w ∈ (additiveChartData G).clock1.domain := htarget.1.1.1.2
  have hbg (u : Fin m) : AnalyticAt ℂ (fun z => E.background z u) w :=
    E.background_analytic u w hE
  have h1 : AnalyticAt ℂ (fun z => Complex.exp (-(n' : ℂ) *
      (chartClock1Ord G z - chartClock0Ord G z))) w :=
    (analyticAt_const.mul ((analyticAt_chartClock1Ord G hc1).sub
      (analyticAt_chartClock0Ord G hc0))).cexp
  have h2 : AnalyticAt ℂ (fun z => Complex.exp (((π.1 : ℂ) / (X.denominator : ℂ)) *
      ((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
        E.background z (primaryLead (G.primary r0))))) w :=
    (analyticAt_const.mul (analyticAt_const.add (hbg _))).cexp
  have h3 : AnalyticAt ℂ (fun z => Complex.exp (((π.2.1 : ℂ) / (X.denominator : ℂ)) *
      ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        E.background z (additiveOuterLeadNode hmodel G)))) w :=
    (analyticAt_const.mul (analyticAt_const.add (hbg _))).cexp
  have hchoice (uLead : Fin m) (o : Option (Fin m)) :
      AnalyticAt ℂ (fun z => logChoiceOrd E uLead z o) w := by
    cases o with
    | none => exact analyticAt_const
    | some v =>
        by_cases hv : F.coefficient uLead v ≠ 0
        · have heq : (fun z : ComplexSpace n => logChoiceOrd E uLead z (some v)) =
              fun z : ComplexSpace n => (F.coefficient uLead v : ℂ) * Complex.exp (E.background z v) := by
            funext z
            simp only [logChoiceOrd, if_pos hv]
          rw [heq]
          exact analyticAt_const.mul ((hbg v).cexp)
        · have heq : (fun z : ComplexSpace n => logChoiceOrd E uLead z (some v)) =
              fun _ : ComplexSpace n => 0 := by
            funext z
            simp only [logChoiceOrd, if_neg hv]
          rw [heq]
          exact analyticAt_const
  have hp1 : AnalyticAt ℂ (fun z => ∏ t : Fin π.2.2.1,
      logChoiceOrd E (primaryLead (G.primary r0)) z (γ t)) w :=
    Finset.analyticAt_fun_prod _ fun t _ => hchoice _ (γ t)
  have hp2 : AnalyticAt ℂ (fun z => ∏ t : Fin π.2.2.2,
      logChoiceOrd E (additiveOuterLeadNode hmodel G) z (δ t)) w :=
    Finset.analyticAt_fun_prod _ fun t _ => hchoice _ (δ t)
  exact (((h1.mul h2).mul h3).mul hp1).mul hp2

/-- Bound on the flag shift monomial when the scales from node `j` on move by at most `1` and
their real parts are at most `s` at the centre. -/
private theorem norm_flagShiftFrom_le (E : FlagChartExtension D) (j : ℕ) (ν : Space m)
    {s : ℝ} (hs0 : 0 ≤ s) {x₀ x : ComplexSpace (n + k)}
    (hs : ∀ l : Fin m, j ≤ l.val → |(flagScales E x₀ l).re| ≤ s)
    (hm : ∀ l : Fin m, j ≤ l.val → ‖flagScales E x l - flagScales E x₀ l‖ ≤ 1) :
    ‖flagShiftFrom E j ν x‖ ≤ Real.exp ((∑ l : Fin m, |ν l|) * (s + 1)) := by
  have hterm : ∀ l : Fin m, -(if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0).re ≤
      |ν l| * (s + 1) := by
    intro l
    by_cases h : j ≤ l.val
    · have hdiff : |(flagScales E x l).re - (flagScales E x₀ l).re| ≤ 1 := by
        have h2 := Complex.abs_re_le_norm (flagScales E x l - flagScales E x₀ l)
        rw [Complex.sub_re] at h2
        exact h2.trans (hm l h)
      have hz0 := abs_le.mp (hs l h)
      have hzd := abs_le.mp hdiff
      have hre : |(flagScales E x l).re| ≤ s + 1 :=
        abs_le.mpr ⟨by linarith [hz0.1, hzd.1], by linarith [hz0.2, hzd.2]⟩
      rw [if_pos h, Complex.re_ofReal_mul]
      calc -(ν l * (flagScales E x l).re) ≤ |ν l * (flagScales E x l).re| := neg_le_abs _
        _ = |ν l| * |(flagScales E x l).re| := abs_mul _ _
        _ ≤ |ν l| * (s + 1) := mul_le_mul_of_nonneg_left hre (abs_nonneg _)
    · rw [if_neg h, Complex.zero_re, neg_zero]
      exact mul_nonneg (abs_nonneg _) (by linarith)
  unfold flagShiftFrom
  rw [Complex.norm_exp, Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib,
    Finset.sum_mul]
  apply Real.exp_le_exp.mpr
  exact Finset.sum_le_sum fun l _ => hterm l

/-- The formal inner function of a primary inner clock is holomorphic on the wide room. -/
private theorem analyticAt_additiveFormalInner_wide (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B) y := by
  unfold additiveFormalInner
  refine (analyticAt_largePrefactorUnit hmodel X G r0 π uExp vExp hy).mul ?_
  refine Finset.analyticAt_fun_sum _ fun jQ _ => Finset.analyticAt_fun_sum _ fun jq _ => ?_
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π jQ jq y hy).mul
    ((analyticAt_invClockQ hmodel X G hy).pow jQ)).mul
    ((analyticAt_invClockInner hmodel X G hy).pow jq))

/-- For one index of the last branch, the parameterized extraction is holomorphic and bounded
on small balls, with constants from the extraction lemma. -/
private theorem paramExtract_formalInner_ball (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ) (j : ℕ) (hj : j ≤ m) (α' : Space j) :
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (additiveChartExtension G) x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ (paramExtract (additiveGeomPresentation hmodel X G)
            (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B) (fun _ => 0) j hj α')
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖paramExtract (additiveGeomPresentation hmodel X G)
              (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B) (fun _ => 0) j hj α' x‖
            ≤ M * Real.exp (c * s) := by
  obtain ⟨M, c, hM, hc, hbd⟩ :=
    exists_additiveFormalInner_bound hmodel X G r0 word sign n' π uExp vExp B
  obtain ⟨C₀, ε₀, M', c', hC, hε, hM', hc', hall⟩ :=
    additiveParamExtract_ball hmodel X G j hj α'
      (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B) (fun _ => 0)
      Set.univ Set.univ (Set.subset_univ _)
      (fun y hy => analyticAt_additiveFormalInner_wide hmodel X G r0 word sign n' π uExp vExp B
        hy.1)
      ⟨M, c, hM, hc, fun y hy _ => hbd y hy⟩
      (fun _ _ => analyticAt_const)
      ⟨0, le_rfl, fun _ _ => by simp⟩
  exact ⟨C₀, ε₀, M', c', hC, hε, hM', hc', fun W s hW hs x₀ hx₀ hord hsc hsr =>
    hall W s hW hs x₀ hx₀ hord hsc hsr (Set.subset_univ _)⟩

/-- The shift rate of one index: the sum of the absolute shift exponents. -/
private def prefactorShiftRate (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)) : ℝ :=
  ∑ l : Fin m, |largePrefactorShift hmodel X G r0 n' π γ δ l|

private theorem prefactorShiftRate_nonneg (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m))
    (δ : Fin π.2.2.2 → Option (Fin m)) :
    0 ≤ prefactorShiftRate hmodel X G r0 n' π γ δ :=
  Finset.sum_nonneg fun l _ => abs_nonneg _

/-- A single index term is at most the total over the prefactor set. -/
private theorem le_sum3_of_nonneg (S : Finset (ℤ × ℤ × ℕ × ℕ))
    (f : (π : ℤ × ℤ × ℕ × ℕ) → (Fin π.2.2.1 → Option (Fin m)) →
      (Fin π.2.2.2 → Option (Fin m)) → ℝ)
    (hf : ∀ π γ δ, 0 ≤ f π γ δ) {π : ℤ × ℤ × ℕ × ℕ} (hπ : π ∈ S)
    (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)) :
    f π γ δ ≤ ∑ π' ∈ S, ∑ γ' : Fin π'.2.2.1 → Option (Fin m),
      ∑ δ' : Fin π'.2.2.2 → Option (Fin m), f π' γ' δ' := by
  calc f π γ δ ≤ ∑ δ' : Fin π.2.2.2 → Option (Fin m), f π γ δ' :=
        Finset.single_le_sum (f := fun δ' => f π γ δ') (fun δ' _ => hf π γ δ') (Finset.mem_univ δ)
    _ ≤ ∑ γ' : Fin π.2.2.1 → Option (Fin m), ∑ δ' : Fin π.2.2.2 → Option (Fin m), f π γ' δ' :=
        Finset.single_le_sum (f := fun γ' => ∑ δ' : Fin π.2.2.2 → Option (Fin m), f π γ' δ')
          (fun γ' _ => Finset.sum_nonneg fun δ' _ => hf π γ' δ') (Finset.mem_univ γ)
    _ ≤ ∑ π' ∈ S, ∑ γ' : Fin π'.2.2.1 → Option (Fin m),
          ∑ δ' : Fin π'.2.2.2 → Option (Fin m), f π' γ' δ' :=
        Finset.single_le_sum
          (f := fun π' => ∑ γ' : Fin π'.2.2.1 → Option (Fin m),
            ∑ δ' : Fin π'.2.2.2 → Option (Fin m), f π' γ' δ')
          (fun π' _ => Finset.sum_nonneg fun γ' _ => Finset.sum_nonneg fun δ' _ => hf π' γ' δ')
          hπ

private theorem sum3_nonneg (S : Finset (ℤ × ℤ × ℕ × ℕ))
    (f : (π : ℤ × ℤ × ℕ × ℕ) → (Fin π.2.2.1 → Option (Fin m)) →
      (Fin π.2.2.2 → Option (Fin m)) → ℝ)
    (hf : ∀ π γ δ, 0 ≤ f π γ δ) :
    0 ≤ ∑ π ∈ S, ∑ γ : Fin π.2.2.1 → Option (Fin m),
      ∑ δ : Fin π.2.2.2 → Option (Fin m), f π γ δ :=
  Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun γ _ =>
    Finset.sum_nonneg fun δ _ => hf π γ δ

private theorem norm_sum3_le (S : Finset (ℤ × ℤ × ℕ × ℕ))
    (f : (π : ℤ × ℤ × ℕ × ℕ) → (Fin π.2.2.1 → Option (Fin m)) →
      (Fin π.2.2.2 → Option (Fin m)) → ℂ) :
    ‖∑ π ∈ S, ∑ γ : Fin π.2.2.1 → Option (Fin m),
        ∑ δ : Fin π.2.2.2 → Option (Fin m), f π γ δ‖ ≤
      ∑ π ∈ S, ∑ γ : Fin π.2.2.1 → Option (Fin m),
        ∑ δ : Fin π.2.2.2 → Option (Fin m), ‖f π γ δ‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun π _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => norm_sum_le _ _))

/-- Rewrites the prefix value of the last primary branch as the finite sum of its summands. -/
private theorem additivePrefixValue_primary_last (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlj : (primaryLead (G.primary r0)).val < j)
    (hsj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hslj : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < j) :
    additivePrefixValue hmodel X G word sign j hj α =
      fun x => ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
        ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) j
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) x *
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ
              (complexOrdinaryPart x) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additiveFormalInner hmodel X G r0 word sign (additiveCharge hmodel G α) π
                (logChoiceUnitCount γ) (logChoiceUnitCount δ)
                (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                  (α - restrictSpacePrefix j hj
                    (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) j + 1))
              (fun _ => 0) j hj
              (α - restrictSpacePrefix j hj
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) x := by
  have h1 : ¬ j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) :=
    fun h => (not_le.mpr hlj) (h.trans (min_le_left _ _))
  have h2 : ¬ ((primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :=
    fun h => (not_le.mpr hsj) h.2
  have h3 : ¬ j ≤ (primaryLead (G.primary r0)).val := not_le.mpr hlj
  have h4 : ¬ j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) :=
    not_le.mpr hslj
  unfold additivePrefixValue
  dsimp only
  rw [hc]
  dsimp only
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  rfl

/- Proof sketch. As `additivePrefix_ball_ordinary` (`Pending/PrefixBallOrdinary.lean`). With `hc`,
`hlj`, `hsj`, `hslj` the definition (`additivePrefixValue`, `PrefixShifts.lean`) takes its last
branch: the finite sum over `π ∈ X.prefactors word sign n'`, `γ`, `δ` of
`flagShiftFrom E j νp x * largePrefactorOrd … (ord x) * paramExtract P
(additiveFormalInner hmodel X G r0 word sign n' π (logChoiceUnitCount γ) (logChoiceUnitCount δ) B)
(fun _ => 0) j hj α' x`, and the domain is `P.extractDomain j` (`additivePrefixDomain`, last
branch: `¬ j ≤ min l r` and `¬ j ≤ l` from `hlj`). Apply `additiveParamExtract_ball` with
`g := fun _ => 0`, `Qan = Qbd := univ`, `hf_an` the `hV_an` step of the last primary case of the proof
of `analyticOnNhd_additivePrefixValue_of_not_weighted` (`Pending/PrefixValueHolo.lean`), `hf_bd` from
`exists_additiveFormalInner_bound`. Shift factor and the germ `largePrefactorOrd` (analytic on
`additiveGeomOrdDomain X G`, as the private `analyticOnNhd_largePrefactorOrd_shift` there) as in the
ordinary case. Source: `06-additive.tex:1350–1384`; `07-regular.tex:528–557`. -/
/-- After the inner leading node and the first indices of both leads, the prefix value of a
primary inner clock is holomorphic and bounded by `M exp (c s)` on complex balls of radius
`ε₀ exp (-c s) (C₀ W)^{-(m+1)}` about points of the prefix domain with ordinary part in the
ordinary ball. Source: `06-additive.tex:1350–1384`; `07-regular.tex:528–557`. -/
theorem additivePrefix_ball_formal (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlj : (primaryLead (G.primary r0)).val < j)
    (hsj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hslj : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < j) :
    ∃ C₀ ε₀ M c : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (additiveChartExtension G) x₀ l).re| ≤ s) →
        AnalyticOnNhd ℂ (additivePrefixValue hmodel X G word sign j hj α)
          (Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1))) ∧
        ∀ x ∈ Metric.ball x₀ (ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)),
          ‖additivePrefixValue hmodel X G word sign j hj α x‖ ≤ M * Real.exp (c * s) := by
  classical
  obtain ⟨C_pm, hC_pm, hmot⟩ := additiveGeom_point_motion hmodel X G
  have hval := additivePrefixValue_primary_last hmodel X G hc word sign j hj α hlj hsj hslj
  have hpar := fun (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m))
      (δ : Fin π.2.2.2 → Option (Fin m)) =>
    paramExtract_formalInner_ball hmodel X G r0 word sign (additiveCharge hmodel G α) π
      (logChoiceUnitCount γ) (logChoiceUnitCount δ)
      (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
        (α - restrictSpacePrefix j hj
          (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) j + 1)
      j hj (α - restrictSpacePrefix j hj
          (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ))
  choose Cc εc Mc cc hCc hεc hMc hcc hball using hpar
  have hgerm : ∀ (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m))
      (δ : Fin π.2.2.2 → Option (Fin m)), ∃ Gb : ℝ, 0 ≤ Gb ∧
        ∀ w ∈ Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G),
          ‖largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ w‖ ≤ Gb := by
    intro π γ δ
    have hsub : Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G) ⊆
        additiveGeomOrdDomain X G := by
      intro w hw
      have hρ := additiveOrdRadius_pos X G
      rw [Metric.mem_closedBall] at hw
      unfold additiveGeomOrdDomain
      rw [Metric.mem_ball]
      linarith
    have hcont : ContinuousOn
        (fun w => largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ w)
        (Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G)) :=
      fun w hw => ((analyticAt_largePrefactorOrd_germ hmodel X G r0 _ π γ δ
        (hsub hw)).continuousAt).continuousWithinAt
    obtain ⟨Gb, hGb⟩ := (isCompact_closedBall (complexify b)
      (3 / 2 * additiveOrdRadius X G)).exists_bound_of_continuousOn hcont
    exact ⟨max Gb 0, le_max_right _ _, fun w hw => (hGb w hw).trans (le_max_left _ _)⟩
  choose Gb hGb0 hGb using hgerm
  set S := X.prefactors word sign (additiveCharge hmodel G α) with hS
  have hCpos : ∀ (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m))
      (δ : Fin π.2.2.2 → Option (Fin m)), 0 ≤ Cc π γ δ :=
    fun π γ δ => by linarith [hCc π γ δ]
  have hεinv : ∀ (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m))
      (δ : Fin π.2.2.2 → Option (Fin m)), 0 ≤ 1 / εc π γ δ :=
    fun π γ δ => (one_div_pos.mpr (hεc π γ δ)).le
  have hcnn : ∀ (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m))
      (δ : Fin π.2.2.2 → Option (Fin m)),
      0 ≤ cc π γ δ + prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α) π γ δ :=
    fun π γ δ => add_nonneg (hcc π γ δ) (prefactorShiftRate_nonneg hmodel X G r0 _ π γ δ)
  have hMnn : ∀ (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m))
      (δ : Fin π.2.2.2 → Option (Fin m)),
      0 ≤ Mc π γ δ * Real.exp (prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α) π γ δ)
        * Gb π γ δ :=
    fun π γ δ => mul_nonneg (mul_nonneg (hMc π γ δ) (Real.exp_pos _).le) (hGb0 π γ δ)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = C_pm + ∑ π ∈ S, ∑ γ : Fin π.2.2.1 → Option (Fin m),
      ∑ δ : Fin π.2.2.2 → Option (Fin m), Cc π γ δ := ⟨_, rfl⟩
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = 1 / (2 + ∑ π ∈ S, ∑ γ : Fin π.2.2.1 → Option (Fin m),
      ∑ δ : Fin π.2.2.2 → Option (Fin m), 1 / εc π γ δ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ π ∈ S, ∑ γ : Fin π.2.2.1 → Option (Fin m),
      ∑ δ : Fin π.2.2.2 → Option (Fin m),
        Mc π γ δ * Real.exp (prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α) π γ δ)
          * Gb π γ δ := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, c = ∑ π ∈ S, ∑ γ : Fin π.2.2.1 → Option (Fin m),
      ∑ δ : Fin π.2.2.2 → Option (Fin m),
        (cc π γ δ + prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α) π γ δ) :=
    ⟨_, rfl⟩
  have hSumC : 0 ≤ ∑ π ∈ S, ∑ γ : Fin π.2.2.1 → Option (Fin m),
      ∑ δ : Fin π.2.2.2 → Option (Fin m), Cc π γ δ :=
    sum3_nonneg S Cc hCpos
  have hSumε : 0 ≤ ∑ π ∈ S, ∑ γ : Fin π.2.2.1 → Option (Fin m),
      ∑ δ : Fin π.2.2.2 → Option (Fin m), 1 / εc π γ δ :=
    sum3_nonneg S (fun π γ δ => 1 / εc π γ δ) hεinv
  have hc0 : 0 ≤ c := by
    rw [hc']
    exact sum3_nonneg S
      (fun π γ δ => cc π γ δ + prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α) π γ δ)
      hcnn
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact sum3_nonneg S
      (fun π γ δ => Mc π γ δ * Real.exp (prefactorShiftRate hmodel X G r0
        (additiveCharge hmodel G α) π γ δ) * Gb π γ δ) hMnn
  have hε₀pos : 0 < ε₀ := by
    rw [hε₀]
    exact div_pos one_pos (by linarith)
  have hε₀le : ε₀ ≤ 1 := by
    rw [hε₀, div_le_one (by linarith)]
    linarith
  have hcle_all : ∀ (π : ℤ × ℤ × ℕ × ℕ), π ∈ S → ∀ (γ : Fin π.2.2.1 → Option (Fin m))
      (δ : Fin π.2.2.2 → Option (Fin m)),
      cc π γ δ + prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α) π γ δ ≤ c := by
    intro π hπ γ δ
    rw [hc']
    exact le_sum3_of_nonneg S
      (fun π γ δ => cc π γ δ + prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α) π γ δ)
      hcnn hπ γ δ
  have hεle_all : ∀ (π : ℤ × ℤ × ℕ × ℕ), π ∈ S → ∀ (γ : Fin π.2.2.1 → Option (Fin m))
      (δ : Fin π.2.2.2 → Option (Fin m)), ε₀ ≤ εc π γ δ := by
    intro π hπ γ δ
    have h1 : 1 / εc π γ δ ≤ ∑ π' ∈ S, ∑ γ' : Fin π'.2.2.1 → Option (Fin m),
        ∑ δ' : Fin π'.2.2.2 → Option (Fin m), 1 / εc π' γ' δ' :=
      le_sum3_of_nonneg S (fun π γ δ => 1 / εc π γ δ) hεinv hπ γ δ
    have h2 : 1 ≤ (∑ π' ∈ S, ∑ γ' : Fin π'.2.2.1 → Option (Fin m),
        ∑ δ' : Fin π'.2.2.2 → Option (Fin m), 1 / εc π' γ' δ') * εc π γ δ :=
      (div_le_iff₀ (hεc π γ δ)).mp h1
    rw [hε₀, div_le_iff₀ (by linarith)]
    nlinarith [hεc π γ δ]
  have hCC_all : ∀ (π : ℤ × ℤ × ℕ × ℕ), π ∈ S → ∀ (γ : Fin π.2.2.1 → Option (Fin m))
      (δ : Fin π.2.2.2 → Option (Fin m)), Cc π γ δ ≤ C₀ := by
    intro π hπ γ δ
    have h1 : Cc π γ δ ≤ ∑ π' ∈ S, ∑ γ' : Fin π'.2.2.1 → Option (Fin m),
        ∑ δ' : Fin π'.2.2.2 → Option (Fin m), Cc π' γ' δ' :=
      le_sum3_of_nonneg S Cc hCpos hπ γ δ
    rw [hC₀]
    linarith [hC_pm]
  refine ⟨C₀, ε₀, M, c, ?_, hε₀pos, hM0, hc0, ?_⟩
  · rw [hC₀]
    linarith [hC_pm, hSumC]
  · intro W s hW hs x₀ hx₀ hord hsc hsr
    have hx₀' := additivePrefixDomain_subset_extractDomain hmodel X G sign j hx₀
    have hρ := additiveOrdRadius_pos X G
    have hW0 : 0 < W := by linarith
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1) :=
      ⟨_, rfl⟩
    rw [hval, ← hr]
    have hCpm : C_pm ≤ C₀ := by
      have := hSumC
      linarith
    have hr_pm : r ≤ 1 / (C_pm * W) ^ (m + 1) := by
      rw [hr]
      have he : Real.exp (-(c * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := mul_nonneg hc0 hs
        linarith)
      have hnum : ε₀ * Real.exp (-(c * s)) ≤ 1 := by
        calc ε₀ * Real.exp (-(c * s)) ≤ 1 * 1 :=
              mul_le_mul hε₀le he (Real.exp_pos _).le zero_le_one
          _ = 1 := one_mul 1
      calc ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)
          ≤ 1 / (C₀ * W) ^ (m + 1) :=
            div_le_div_of_nonneg_right hnum (pow_nonneg (mul_nonneg (by linarith) hW0.le) _)
        _ ≤ 1 / (C_pm * W) ^ (m + 1) :=
            div_le_div_of_nonneg_left zero_le_one (pow_pos (mul_pos (by linarith) hW0) _)
              (pow_le_pow_left₀ (mul_nonneg (by linarith) hW0.le)
                (mul_le_mul_of_nonneg_right hCpm hW0.le) _)
    have hr_i : ∀ (π : ℤ × ℤ × ℕ × ℕ), π ∈ S → ∀ (γ : Fin π.2.2.1 → Option (Fin m))
        (δ : Fin π.2.2.2 → Option (Fin m)),
        r ≤ εc π γ δ * Real.exp (-(cc π γ δ * s)) / (Cc π γ δ * W) ^ (m + 1) := by
      intro π hπ γ δ
      have hcle := hcle_all π hπ γ δ
      have hRnn := prefactorShiftRate_nonneg hmodel X G r0 (additiveCharge hmodel G α) π γ δ
      have hcc_le : cc π γ δ ≤ c := by linarith
      have hexp : Real.exp (-(c * s)) ≤ Real.exp (-(cc π γ δ * s)) :=
        Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_right hcc_le hs
          linarith)
      have hden : (Cc π γ δ * W) ^ (m + 1) ≤ (C₀ * W) ^ (m + 1) :=
        pow_le_pow_left₀ (mul_nonneg (hCpos π γ δ) hW0.le)
          (mul_le_mul_of_nonneg_right (hCC_all π hπ γ δ) hW0.le) _
      rw [hr]
      calc ε₀ * Real.exp (-(c * s)) / (C₀ * W) ^ (m + 1)
          ≤ εc π γ δ * Real.exp (-(cc π γ δ * s)) / (C₀ * W) ^ (m + 1) :=
            div_le_div_of_nonneg_right
              (mul_le_mul (hεle_all π hπ γ δ) hexp (Real.exp_pos _).le (hεc π γ δ).le)
              (pow_nonneg (mul_nonneg (by linarith) hW0.le) _)
        _ ≤ εc π γ δ * Real.exp (-(cc π γ δ * s)) / (Cc π γ δ * W) ^ (m + 1) :=
            div_le_div_of_nonneg_left (mul_nonneg (hεc π γ δ).le (Real.exp_pos _).le)
              (pow_pos (mul_pos (by linarith [hCc π γ δ]) hW0) _) hden
    have hpt : ∀ x ∈ Metric.ball x₀ r,
        complexOrdinaryPart x ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ∧
        ∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x l - flagScales (additiveChartExtension G) x₀ l‖
            ≤ 1 := by
      intro x hx
      have hxd : ‖x - x₀‖ < 1 / (C_pm * W) ^ (m + 1) := by
        have h1 := Metric.mem_ball.mp hx
        rw [dist_eq_norm] at h1
        exact h1.trans_le hr_pm
      obtain ⟨h1, _, h3, _⟩ := hmot j W 1 hW one_pos le_rfl x₀ x hord hsc hxd
      exact ⟨h1, fun l hl => h3 l hl⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hord', hsc'⟩ := hpt x hx
      have hxord : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
        Metric.ball_subset_ball (by linarith) hord'
      have hE : complexOrdinaryPart x ∈ (additiveChartExtension G).domain :=
        (additiveGeomOrdDomain_subset_target X G hxord).1.1.1.1.1
      refine Finset.analyticAt_fun_sum _ fun π hπ =>
        Finset.analyticAt_fun_sum _ fun γ _ => Finset.analyticAt_fun_sum _ fun δ _ => ?_
      have hA := (hball π γ δ W s hW hs x₀ hx₀' hord hsc hsr).1
      exact (((analyticAt_flagShiftFrom_local (additiveChartExtension G) j
          (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) hE).mul
        (analyticAt_comp_of (analyticAt_complexOrdinaryPart_local x)
          (analyticAt_largePrefactorOrd_germ hmodel X G r0 _ π γ δ hxord))).mul
        (hA x (Metric.ball_subset_ball (hr_i π hπ γ δ) hx)))
    · intro x hx
      obtain ⟨hord', hsc'⟩ := hpt x hx
      dsimp only
      refine le_trans (norm_sum3_le S _) ?_
      rw [hM]
      simp only [Finset.sum_mul]
      refine Finset.sum_le_sum fun π hπ => Finset.sum_le_sum fun γ _ =>
        Finset.sum_le_sum fun δ _ => ?_
      rw [norm_mul, norm_mul]
      have hsh := norm_flagShiftFrom_le (additiveChartExtension G) j
        (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) hs hsr hsc'
      have hgm := hGb π γ δ (complexOrdinaryPart x) (Metric.ball_subset_closedBall hord')
      have hpm := (hball π γ δ W s hW hs x₀ hx₀' hord hsc hsr).2 x
        (Metric.ball_subset_ball (hr_i π hπ γ δ) hx)
      have hcle := hcle_all π hπ γ δ
      have hkey : Real.exp (prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α) π γ δ
            * (s + 1)) * Gb π γ δ * (Mc π γ δ * Real.exp (cc π γ δ * s)) ≤
          Mc π γ δ * Real.exp (prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α) π γ δ)
            * Gb π γ δ * Real.exp (c * s) := by
        have e1 : Real.exp (prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α) π γ δ
            * (s + 1)) = Real.exp (prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α)
            π γ δ) * Real.exp (prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α)
            π γ δ * s) := by
          rw [← Real.exp_add]
          ring_nf
        have e2 : Real.exp (prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α) π γ δ
            * s) * Real.exp (cc π γ δ * s) = Real.exp ((cc π γ δ
            + prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α) π γ δ) * s) := by
          rw [← Real.exp_add]
          ring_nf
        have e3 : Real.exp ((cc π γ δ + prefactorShiftRate hmodel X G r0
            (additiveCharge hmodel G α) π γ δ) * s) ≤ Real.exp (c * s) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcle hs)
        have e4 : 0 ≤ Mc π γ δ * Real.exp (prefactorShiftRate hmodel X G r0
            (additiveCharge hmodel G α) π γ δ) * Gb π γ δ := hMnn π γ δ
        calc Real.exp (prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α) π γ δ
              * (s + 1)) * Gb π γ δ * (Mc π γ δ * Real.exp (cc π γ δ * s))
            = (Mc π γ δ * Real.exp (prefactorShiftRate hmodel X G r0
                (additiveCharge hmodel G α) π γ δ) * Gb π γ δ) *
              (Real.exp (prefactorShiftRate hmodel X G r0 (additiveCharge hmodel G α) π γ δ
                * s) * Real.exp (cc π γ δ * s)) := by
              rw [e1]
              ring
          _ = (Mc π γ δ * Real.exp (prefactorShiftRate hmodel X G r0
                (additiveCharge hmodel G α) π γ δ) * Gb π γ δ) *
              Real.exp ((cc π γ δ + prefactorShiftRate hmodel X G r0
                (additiveCharge hmodel G α) π γ δ) * s) := by rw [e2]
          _ ≤ (Mc π γ δ * Real.exp (prefactorShiftRate hmodel X G r0
                (additiveCharge hmodel G α) π γ δ) * Gb π γ δ) * Real.exp (c * s) :=
              mul_le_mul_of_nonneg_left e3 e4
          _ = Mc π γ δ * Real.exp (prefactorShiftRate hmodel X G r0
                (additiveCharge hmodel G α) π γ δ) * Gb π γ δ * Real.exp (c * s) := by ring
      refine le_trans (mul_le_mul (mul_le_mul hsh hgm (norm_nonneg _) (Real.exp_pos _).le) hpm
        (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (hGb0 π γ δ))) hkey

end Hilbert16.AdditiveA

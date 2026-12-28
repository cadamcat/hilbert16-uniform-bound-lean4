import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.GeomRoom
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeGenerators
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.SeriesCoeff
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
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
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The last-band coefficient identity of a large inner clock

For a primary inner clock, a prefactor and logarithm choices, the coefficient at a prefix of the flag
evaluation of the function extracted by the last band of the prefix values (the unit prefactor times
the finite double series in `Q⁻¹`, `q⁻¹` of the convergent series of the formal coefficients in the
small arguments) is the finite sum of the terminal coefficient germs times the coefficients of the
flag evaluations of the unit prefactor times the generator monomials. The truncation of the double
series at the matching bound loses nothing: every matching multi-index has degree below it in the
slots of `Q^{-1/d}` and `q^{-1/d}`.
Source: `06-additive.tex:1173–1252,1713–1748`; `07-regular.tex:478–509`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

section Key

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
  (G : PrimitiveFlagMap model D)

/-- The function extracted at the last band of the prefix values of a large inner clock. -/
def additiveLargeLastFun (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m))
    (B : ℕ) : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ :=
  fun y => largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ) (logChoiceUnitCount δ) y *
    ∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range B,
      chargeSeries (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2))
        (additiveSmallArgs hmodel X G y) * invClockQ hmodel X G y ^ jQ * invClockInner X G y ^ jq

theorem additiveSmallArgs_zero_primary {r0 : Fin G.primaryCount}
    (hc : G.clockExpression 0 = .primary r0) (w : ComplexSpace n) (i : Fin 5) :
    additiveSmallArgs hmodel X G (0, w) i = 0 := by
  fin_cases i <;> simp [additiveSmallArgs, hc]

theorem chartBoundedOrd_agrees_real {t : Space n}
    (ht : t ∈ Metric.ball b (additiveChartExtension G).radius) :
    chartBoundedOrd G (complexify t) = complexify (G.boundedArguments t) := by
  funext j
  simp only [chartBoundedOrd, AdditiveChartData.boundedOrd, complexify]
  exact ((additiveChartData G).bounded j).real_agreement t ht

theorem chartBoundedOrd_mem_room {w : ComplexSpace n} (hw : w ∈ additiveGeomOrdDomain X G) :
    chartBoundedOrd G w ∈ X.room :=
  (additiveGeomOrdDomain_subset_target X G hw).1.2

theorem analyticAt_chartBoundedOrd_geom {w : ComplexSpace n} (hw : w ∈ additiveGeomOrdDomain X G) :
    AnalyticAt ℂ (chartBoundedOrd G) w :=
  analyticAt_chartBoundedOrd G fun idx =>
    Set.mem_iInter.mp (additiveGeomOrdDomain_subset_target X G hw).1.1.2 idx

theorem geom_an_invClockQ {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) : AnalyticAt ℂ (invClockQ hmodel X G) y := by
  have hne : 1 + additiveThetaQ hmodel G y ≠ 0 := by
    intro h
    have h1 : additiveThetaQ hmodel G y = -1 := by linear_combination h
    have := hy.2.1
    rw [h1, norm_neg, norm_one] at this
    norm_num at this
  exact ((geom_an_coord _ y).pow _).mul ((analyticAt_const.add (geom_an_thetaQ hmodel X G hy)).inv hne)

theorem geom_an_invClockInner {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) : AnalyticAt ℂ (invClockInner X G) y := by
  have hne : 1 + additiveThetaInner G y ≠ 0 := by
    intro h
    have h1 : additiveThetaInner G y = -1 := by linear_combination h
    have := hy.2.2.1
    rw [h1, norm_neg, norm_one] at this
    norm_num at this
  exact ((geom_an_coord _ y).pow _).mul
    ((analyticAt_const.add (geom_an_thetaInner hmodel X G hy)).inv hne)

theorem geom_an_formalSeries (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (jQ jq : ℕ) {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n} (hy : y ∈ additiveGeomRoom hmodel X G) :
    AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n =>
      chargeSeries (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G z.2))
        (additiveSmallArgs hmodel X G z)) y := by
  have hwide : ((y.1, ((0 : ℂ), y.2)).1, (y.1, ((0 : ℂ), y.2)).2.2) ∈
      additiveGeomWideRoom hmodel X G := by
    refine ⟨hy.1, lt_trans hy.2.1 (by norm_num), lt_trans hy.2.2.1 (by norm_num), ?_⟩
    have h := hy.2.2.2
    rw [Metric.mem_ball] at h ⊢
    linarith [X.radius_positive]
  have h1 := analyticOnNhd_formalSeries hmodel X G word sign n' π jQ jq (y.1, ((0 : ℂ), y.2)) hwide
  have hι : AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n =>
      (z.1, ((0 : ℂ), z.2))) y :=
    analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  exact analyticAt_comp_of hι h1

theorem unitPower_pow_denominator (θ : ℂ) (hθ : 1 + θ ≠ 0) :
    unitPower (-1 / (X.denominator : ℝ)) θ ^ X.denominator = (1 + θ)⁻¹ := by
  have hd : (X.denominator : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr X.denominator_pos.ne'
  unfold unitPower
  rw [← Complex.exp_nat_mul]
  have : (X.denominator : ℂ) * ((((-1 / (X.denominator : ℝ)) : ℝ) : ℂ) * Complex.log (1 + θ)) =
      -Complex.log (1 + θ) := by
    push_cast
    field_simp
  rw [this, Complex.exp_neg, Complex.exp_log hθ]

/-- The large terminal coefficient germ at a charge index. -/
theorem largeGerm_chargeIndex (word : List (Fin a)) (sign : Bool) {n' : ℕ} {π : ℤ × ℤ × ℕ × ℕ}
    (hπ : π ∈ X.prefactors word sign n') (jQ jq : ℕ) (κ : Fin 5 → ℕ) :
    X.terminal.largeGerm G word sign (n', π, chargeIndex X.denominator jQ jq κ) =
      ordinaryGermAt b (fun t => X.formal word sign n' π jQ jq κ (chartBoundedOrd G (complexify t))) := by
  have hd := X.denominator_pos
  unfold AdditiveATerminalData.largeGerm
  apply teGerm_congr
  filter_upwards [eventually_chartBall G] with t ht
  rw [chartBoundedOrd_agrees_real G ht]
  have h1 : chargeIndex X.denominator jQ jq κ 1 = X.denominator * jQ := rfl
  have h2 : chargeIndex X.denominator jQ jq κ 2 = X.denominator * jq := rfl
  have hκ : ![chargeIndex X.denominator jQ jq κ 0, chargeIndex X.denominator jQ jq κ 3,
      chargeIndex X.denominator jQ jq κ 4, chargeIndex X.denominator jQ jq κ 5,
      chargeIndex X.denominator jQ jq κ 6] = κ := by
    funext i
    fin_cases i <;> rfl
  simp only [AdditiveChargeData.terminal]
  rw [if_pos ⟨hπ, by rw [h1]; exact Dvd.intro _ rfl, by rw [h2]; exact Dvd.intro _ rfl⟩, h1, h2,
    Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd, hκ]

theorem largeGerm_eq_zero_of_not_dvd (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (κ : Fin 7 → ℕ)
    (h : ¬ (X.denominator ∣ κ 1 ∧ X.denominator ∣ κ 2)) :
    X.terminal.largeGerm G word sign (n', π, κ) = 0 := by
  unfold AdditiveATerminalData.largeGerm
  have hz : (fun t : Space n => X.terminal.large word sign n' π κ (G.boundedArguments t)) =
      fun _ => 0 := by
    funext t
    simp only [AdditiveChargeData.terminal]
    rw [if_neg fun h' => h ⟨h'.2.1, h'.2.2⟩]
  rw [hz]
  exact teGerm_zero

theorem chargeIndex_decompose {κ : Fin 7 → ℕ} (h : X.denominator ∣ κ 1 ∧ X.denominator ∣ κ 2) :
    κ = chargeIndex X.denominator (κ 1 / X.denominator) (κ 2 / X.denominator)
      ![κ 0, κ 3, κ 4, κ 5, κ 6] := by
  funext i
  fin_cases i
  · rfl
  · exact (Nat.mul_div_cancel' h.1).symm
  · exact (Nat.mul_div_cancel' h.2).symm
  all_goals rfl

theorem chargeIndex_injective {d : ℕ} (hd : 0 < d) {jQ jq jQ' jq' : ℕ} {κ κ' : Fin 5 → ℕ}
    (h : chargeIndex d jQ jq κ = chargeIndex d jQ' jq' κ') : jQ = jQ' ∧ jq = jq' ∧ κ = κ' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  simp only [chargeIndex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
  refine ⟨Nat.eq_of_mul_eq_mul_left hd h1, Nat.eq_of_mul_eq_mul_left hd h2, ?_⟩
  funext i
  fin_cases i
  · exact h0
  · exact h3
  · exact h4
  · exact h5
  · exact h6

/-- The generator monomial at a charge index is the inverse clock powers times the small argument
monomial, on the room of the geometric presentation. -/
theorem genFun_prod_chargeIndex {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (jQ jq : ℕ) (κ : Fin 5 → ℕ) {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) :
    ∏ g, additiveLargeGenFun hmodel X G g y ^ chargeIndex X.denominator jQ jq κ g =
      invClockQ hmodel X G y ^ jQ * invClockInner X G y ^ jq *
        ∏ i, additiveSmallArgs hmodel X G y i ^ κ i := by
  have hQ : 1 + additiveThetaQ hmodel G y ≠ 0 := by
    intro h
    have h1 : additiveThetaQ hmodel G y = -1 := by linear_combination h
    have := hy.2.1
    rw [h1, norm_neg, norm_one] at this
    norm_num at this
  have hq : 1 + additiveThetaInner G y ≠ 0 := by
    intro h
    have h1 : additiveThetaInner G y = -1 := by linear_combination h
    have := hy.2.2.1
    rw [h1, norm_neg, norm_one] at this
    norm_num at this
  have eQ : (y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y)) ^
      (X.denominator * jQ) = invClockQ hmodel X G y ^ jQ := by
    rw [pow_mul, mul_pow, unitPower_pow_denominator X _ hQ]
    rfl
  have eq : (y.1 (slotHq m) * unitPower (-1 / (X.denominator : ℝ)) (additiveThetaInner G y)) ^
      (X.denominator * jq) = invClockInner X G y ^ jq := by
    rw [pow_mul, mul_pow, unitPower_pow_denominator X _ hq]
    rfl
  rw [Fin.prod_univ_seven, Fin.prod_univ_five]
  show additiveSmallArgs hmodel X G y 0 ^ κ 0 *
      (y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y)) ^
        (X.denominator * jQ) *
      (y.1 (slotHq m) * unitPower (-1 / (X.denominator : ℝ)) (additiveThetaInner G y)) ^
        (X.denominator * jq) *
      additiveSmallArgs hmodel X G y 1 ^ κ 1 * additiveSmallArgs hmodel X G y 2 ^ κ 2 *
      additiveSmallArgs hmodel X G y 3 ^ κ 3 * additiveSmallArgs hmodel X G y 4 ^ κ 4 = _
  rw [eQ, eq]
  ring

theorem geom_one_add_thetaQ_ne {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) : 1 + additiveThetaQ hmodel G y ≠ 0 := by
  intro h
  have h1 : additiveThetaQ hmodel G y = -1 := by linear_combination h
  have := hy.2.1
  rw [h1, norm_neg, norm_one] at this
  norm_num at this

theorem geom_one_add_thetaInner_ne {y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n}
    (hy : y ∈ additiveGeomRoom hmodel X G) : 1 + additiveThetaInner G y ≠ 0 := by
  intro h
  have h1 : additiveThetaInner G y = -1 := by linear_combination h
  have := hy.2.2.1
  rw [h1, norm_neg, norm_one] at this
  norm_num at this

theorem geom_fibre_lt {α : Space m} {β : Fin (5 + 6 * m) → ℕ}
    (hβ : (additiveGeomPresentation hmodel X G).productExponent β = exponentOfCoordinates m α)
    (t : Fin (5 + 6 * m)) :
    β t < matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl α m + 1 := by
  have hM := (teMatches_last_iff (additiveGeomPresentation hmodel X G) α β).mpr hβ
  have := matches_le_boundAux (additiveGeomPresentation hmodel X G) m le_rfl α (by simp) hM m le_rfl t
    (flagFirstIndex_lt_of_pos_local ((additiveGeomPresentation hmodel X G).exponent_positive t))
  omega

/-- High powers of the inverse clocks have zero coefficient at a prefix: the slots `Q^{-1/d}` and
`q^{-1/d}` of a matching multi-index have degree below the matching bound. -/
theorem largeTerm_coeff_eq_zero_of_trunc (r0 : Fin G.primaryCount) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ)
    (α : Space m) (jQ jq : ℕ) (κ : Fin 5 → ℕ)
    (hj : matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl α m + 1 ≤ jQ ∨
      matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl α m + 1 ≤ jq) :
    ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
      largePrefactorUnit hmodel X G r0 π uExp vExp y * invClockQ hmodel X G y ^ jQ *
        invClockInner X G y ^ jq * ∏ i, additiveSmallArgs hmodel X G y i ^ κ i)).coeff
        (exponentOfCoordinates m α) = 0 := by
  classical
  set P := additiveGeomPresentation hmodel X G
  set B := matchesBoundAux P m le_rfl α m + 1
  have hd := X.denominator_pos
  obtain ⟨ρ0, hρ0, hsub⟩ := exists_ball_prod_subset (isOpen_geomRoom hmodel X G)
    (geomRoom_zero_mem hmodel X G)
  have hV : IsOpen (Metric.ball (complexify b) ρ0) := Metric.isOpen_ball
  have hbV : complexify b ∈ Metric.ball (complexify b) ρ0 := Metric.mem_ball_self hρ0
  have an : ∀ {f : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ},
      (∀ y ∈ additiveGeomRoom hmodel X G, AnalyticAt ℂ f y) →
      AnalyticOnNhd ℂ f (Metric.ball 0 ρ0 ×ˢ Metric.ball (complexify b) ρ0) :=
    fun h y hy => h y (hsub hy)
  have hu := an fun y hy => geom_an_largePrefactorUnit hmodel X G r0 π uExp vExp hy
  have hiQ := an fun y hy => geom_an_invClockQ hmodel X G hy
  have hiq := an fun y hy => geom_an_invClockInner hmodel X G hy
  have hinvQ : AnalyticOnNhd ℂ (fun y => (1 + additiveThetaQ hmodel G y)⁻¹)
      (Metric.ball 0 ρ0 ×ˢ Metric.ball (complexify b) ρ0) :=
    an fun y hy => (analyticAt_const.add (geom_an_thetaQ hmodel X G hy)).inv
      (geom_one_add_thetaQ_ne hmodel X G hy)
  have hinvq : AnalyticOnNhd ℂ (fun y => (1 + additiveThetaInner G y)⁻¹)
      (Metric.ball 0 ρ0 ×ˢ Metric.ball (complexify b) ρ0) :=
    an fun y hy => (analyticAt_const.add (geom_an_thetaInner hmodel X G hy)).inv
      (geom_one_add_thetaInner_ne hmodel X G hy)
  have hprod : AnalyticOnNhd ℂ (fun y => ∏ i, additiveSmallArgs hmodel X G y i ^ κ i)
      (Metric.ball 0 ρ0 ×ˢ Metric.ball (complexify b) ρ0) :=
    an fun y hy => Finset.analyticAt_fun_prod _ fun i _ =>
      (geom_an_smallArgs hmodel X G hy i).pow (κ i)
  have hcoord : ∀ s, AnalyticOnNhd ℂ (fun y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n => y.1 s)
      (Metric.ball 0 ρ0 ×ˢ Metric.ball (complexify b) ρ0) := fun s y _ => geom_an_coord s y
  -- the order of the whole term in a slot of an inverse clock
  have hterm : ∀ (s : Fin (5 + 6 * m)) {N₁ N₂ : ℕ} (w : ComplexSpace n),
      w ∈ Metric.ball (complexify b) ρ0 →
      SlotOrder {s} N₁ (fun y => invClockQ hmodel X G y ^ jQ) w →
      SlotOrder {s} N₂ (fun y => invClockInner X G y ^ jq) w →
      SlotOrder {s} (0 + N₁ + N₂ + 0) (fun y =>
        largePrefactorUnit hmodel X G r0 π uExp vExp y * invClockQ hmodel X G y ^ jQ *
          invClockInner X G y ^ jq * ∏ i, additiveSmallArgs hmodel X G y i ^ κ i) w := by
    intro s N₁ N₂ w hw h1 h2
    have e1 := SlotOrder.mul hρ0 hV hu (fun y hy => (hiQ y hy).pow jQ) hw (slotOrder_zero _ _ w) h1
    have e2 := SlotOrder.mul hρ0 hV (fun y hy => (hu y hy).mul ((hiQ y hy).pow jQ))
      (fun y hy => (hiq y hy).pow jq) hw e1 h2
    exact SlotOrder.mul hρ0 hV (fun y hy => ((hu y hy).mul ((hiQ y hy).pow jQ)).mul ((hiq y hy).pow jq))
      hprod hw e2 (slotOrder_zero _ _ w)
  have hclock : ∀ (s : Fin (5 + 6 * m)) {θ : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ}
      (hθ : AnalyticOnNhd ℂ (fun y => (1 + θ y)⁻¹) (Metric.ball 0 ρ0 ×ˢ Metric.ball (complexify b) ρ0))
      (j : ℕ) (w : ComplexSpace n), w ∈ Metric.ball (complexify b) ρ0 →
      SlotOrder {s} (j * (X.denominator * 1 + 0))
        (fun y => (y.1 s ^ X.denominator * (1 + θ y)⁻¹) ^ j) w := by
    intro s θ hθ j w hw
    have h1 : SlotOrder {s} 1 (fun y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n => y.1 s) w :=
      slotOrder_coord (Finset.mem_singleton_self s) w
    have h2 := SlotOrder.pow hρ0 hV (hcoord s) hw h1 X.denominator
    have h3 := SlotOrder.mul hρ0 hV (fun y hy => (hcoord s y hy).pow X.denominator) hθ hw h2
      (slotOrder_zero _ _ w)
    exact SlotOrder.pow hρ0 hV (fun y hy => ((hcoord s y hy).pow X.denominator).mul (hθ y hy)) hw h3 j
  rcases hj with hjQ | hjq
  · apply teEval_coeff_eq_zero_of_slotOrder P (T := {slotHQ m}) (N := B)
    · filter_upwards [teComplexify_eventually hV hbV] with t ht
      have h := hterm (slotHQ m) (complexify t) ht (hclock (slotHQ m) hinvQ jQ _ ht)
        (slotOrder_zero _ _ _)
      refine h.mono ?_
      have : jQ ≤ jQ * (X.denominator * 1 + 0) := by
        simp only [mul_one, add_zero]
        exact Nat.le_mul_of_pos_right jQ hd
      omega
    · intro β hβ
      rw [Finset.sum_singleton]
      exact geom_fibre_lt hmodel X G hβ _
  · apply teEval_coeff_eq_zero_of_slotOrder P (T := {slotHq m}) (N := B)
    · filter_upwards [teComplexify_eventually hV hbV] with t ht
      have h := hterm (slotHq m) (complexify t) ht (slotOrder_zero _ _ _)
        (hclock (slotHq m) hinvq jq _ ht)
      refine h.mono ?_
      have : jq ≤ jq * (X.denominator * 1 + 0) := by
        simp only [mul_one, add_zero]
        exact Nat.le_mul_of_pos_right jq hd
      omega
    · intro β hβ
      rw [Finset.sum_singleton]
      exact geom_fibre_lt hmodel X G hβ _

/-- The coefficient at a prefix of the flag evaluation of a term of the double series. -/
def largeTermCoeff (r0 : Fin G.primaryCount) (π : ℤ × ℤ × ℕ × ℕ) (uE vE : ℕ) (α : Space m)
    (jQ jq : ℕ) (κ : Fin 5 → ℕ) : ComplexOrdinaryGerm b :=
  ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
    largePrefactorUnit hmodel X G r0 π uE vE y * invClockQ hmodel X G y ^ jQ *
      invClockInner X G y ^ jq * ∏ i, additiveSmallArgs hmodel X G y i ^ κ i)).coeff
      (exponentOfCoordinates m α)

theorem largeGenCoeff_chargeIndex {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (π : ℤ × ℤ × ℕ × ℕ) (uE vE : ℕ) (α : Space m) (jQ jq : ℕ) (κ : Fin 5 → ℕ) :
    ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
      largePrefactorUnit hmodel X G r0 π uE vE y *
        ∏ g, additiveLargeGenFun hmodel X G g y ^ chargeIndex X.denominator jQ jq κ g)).coeff
        (exponentOfCoordinates m α) = largeTermCoeff hmodel X G r0 π uE vE α jQ jq κ := by
  unfold largeTermCoeff
  congr 1
  apply teEval_congr_open _ (isOpen_geomRoom hmodel X G) (geomRoom_zero_mem hmodel X G)
  intro y hy
  rw [genFun_prod_chargeIndex hmodel X G hc jQ jq κ hy]
  ring

theorem geom_fibre_total_lt {α : Space m} {β : Fin (5 + 6 * m) → ℕ}
    (hβ : (additiveGeomPresentation hmodel X G).productExponent β = exponentOfCoordinates m α) :
    ∑ t, β t < (5 + 6 * m) * (matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl α m + 1)
      + 1 := by
  have h1 : ∑ t, β t ≤ ∑ _t : Fin (5 + 6 * m),
      (matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl α m + 1) :=
    Finset.sum_le_sum fun t _ => (geom_fibre_lt hmodel X G hβ t).le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

/-- Terms of large degree in the small arguments have zero coefficient. -/
theorem largeTermCoeff_eq_zero_of_big {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (π : ℤ × ℤ × ℕ × ℕ) (uE vE : ℕ) (α : Space m) (jQ jq : ℕ) {N : ℕ}
    (hN : ∀ β, (additiveGeomPresentation hmodel X G).productExponent β = exponentOfCoordinates m α →
      ∑ t, β t < N) (κ : Fin 5 → ℕ) (hκ : κ ∉ Fintype.piFinset (fun _ : Fin 5 => Finset.range N)) :
    largeTermCoeff hmodel X G r0 π uE vE α jQ jq κ = 0 := by
  obtain ⟨ρ0, hρ0, hsub⟩ := exists_ball_prod_subset (isOpen_geomRoom hmodel X G)
    (geomRoom_zero_mem hmodel X G)
  unfold largeTermCoeff
  refine flagEvaluation_coeff_mul_prod_pow_eq_zero (additiveGeomPresentation hmodel X G) hρ0
    Metric.isOpen_ball (Metric.mem_ball_self hρ0) (ζ := fun i y => additiveSmallArgs hmodel X G y i)
    (fun i y hy => geom_an_smallArgs hmodel X G (hsub hy) i)
    (fun i w => additiveSmallArgs_zero_primary hmodel X G hc w i)
    (h := fun y => largePrefactorUnit hmodel X G r0 π uE vE y * invClockQ hmodel X G y ^ jQ *
      invClockInner X G y ^ jq)
    (fun y hy => ((geom_an_largePrefactorUnit hmodel X G r0 π uE vE (hsub hy)).mul
      ((geom_an_invClockQ hmodel X G (hsub hy)).pow jQ)).mul
        ((geom_an_invClockInner hmodel X G (hsub hy)).pow jq)) κ ?_
  intro β hβ
  obtain ⟨i, hi⟩ : ∃ i, N ≤ κ i := by
    by_contra hcon
    push_neg at hcon
    exact hκ (Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (hcon i))
  calc ∑ t, β t < N := hN β hβ
    _ ≤ κ i := hi
    _ ≤ ∑ j, κ j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

set_option maxHeartbeats 1600000 in
/-- One term of the double series: the coefficient of the flag evaluation of the inverse clock powers
times the convergent series of the formal coefficients. -/
theorem largeSeriesTerm_coeff {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uE vE : ℕ) (α : Space m)
    (jQ jq : ℕ) {N : ℕ} (hN : ∀ β, (additiveGeomPresentation hmodel X G).productExponent β =
      exponentOfCoordinates m α → ∑ t, β t < N) :
    ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
      (largePrefactorUnit hmodel X G r0 π uE vE y * invClockQ hmodel X G y ^ jQ *
        invClockInner X G y ^ jq) *
      chargeSeries (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2))
        (fun i => additiveSmallArgs hmodel X G y i))).coeff (exponentOfCoordinates m α) =
      ∑ κ ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range N),
        ordinaryGermAt b (fun t => X.formal word sign n' π jQ jq κ (chartBoundedOrd G (complexify t))) *
          largeTermCoeff hmodel X G r0 π uE vE α jQ jq κ := by
  obtain ⟨ρ0, hρ0, hsub⟩ := exists_ball_prod_subset (isOpen_geomRoom hmodel X G)
    (geomRoom_zero_mem hmodel X G)
  have hVord : ∀ w ∈ Metric.ball (complexify b) ρ0, w ∈ additiveGeomOrdDomain X G := fun w hw =>
    (hsub (show ((0 : Fin (5 + 6 * m) → ℂ), w) ∈
      Metric.ball (0 : Fin (5 + 6 * m) → ℂ) ρ0 ×ˢ Metric.ball (complexify b) ρ0 from
        ⟨Metric.mem_ball_self hρ0, hw⟩)).1
  have hhan : AnalyticOnNhd ℂ (fun y =>
      largePrefactorUnit hmodel X G r0 π uE vE y * invClockQ hmodel X G y ^ jQ *
        invClockInner X G y ^ jq) (Metric.ball 0 ρ0 ×ˢ Metric.ball (complexify b) ρ0) := fun y hy =>
    ((geom_an_largePrefactorUnit hmodel X G r0 π _ _ (hsub hy)).mul
      ((geom_an_invClockQ hmodel X G (hsub hy)).pow jQ)).mul
        ((geom_an_invClockInner hmodel X G (hsub hy)).pow jq)
  have hz : ∀ i, AnalyticOnNhd ℂ (fun y => additiveSmallArgs hmodel X G y i)
      (Metric.ball 0 ρ0 ×ˢ Metric.ball (complexify b) ρ0) :=
    fun i y hy => geom_an_smallArgs hmodel X G (hsub hy) i
  have hca : ∀ κ, AnalyticOnNhd ℂ (fun w => X.formal word sign n' π jQ jq κ (chartBoundedOrd G w))
      (Metric.ball (complexify b) ρ0) := fun κ w hw =>
    (X.formal_analytic word sign n' π jQ jq κ _ (chartBoundedOrd_mem_room X G (hVord w hw))).comp
      (analyticAt_chartBoundedOrd_geom X G (hVord w hw))
  have hser : AnalyticOnNhd ℂ (fun y =>
      (largePrefactorUnit hmodel X G r0 π uE vE y * invClockQ hmodel X G y ^ jQ *
        invClockInner X G y ^ jq) *
      chargeSeries (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2))
        (fun i => additiveSmallArgs hmodel X G y i))
      (Metric.ball 0 ρ0 ×ˢ Metric.ball (complexify b) ρ0) := fun y hy =>
    (hhan y hy).mul (geom_an_formalSeries hmodel X G word sign n' π jQ jq (hsub hy))
  obtain ⟨Gc, hGc, hfb⟩ := X.formal_bound word sign n' π
  have hsmall : ∀ y ∈ Metric.ball (0 : Fin (5 + 6 * m) → ℂ) ρ0 ×ˢ Metric.ball (complexify b) ρ0,
      ∀ i, ‖additiveSmallArgs hmodel X G y i‖ < 2 * X.radius / 2 := by
    intro y hy i
    have h := (hsub hy).2.2.2
    rw [Metric.mem_ball, dist_zero_right] at h
    have h2 := norm_le_pi_norm (additiveSmallArgs hmodel X G y) i
    linarith [X.radius_positive]
  have hcb : ∀ κ, ∀ w ∈ Metric.ball (complexify b) ρ0,
      ‖X.formal word sign n' π jQ jq κ (chartBoundedOrd G w)‖ ≤
        Gc ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (∑ i, κ i) :=
    fun κ w hw => hfb jQ jq κ _ (chartBoundedOrd_mem_room X G (hVord w hw))
  have h := flagEvaluation_coeff_mul_chargeSeries (additiveGeomPresentation hmodel X G) hρ0
    Metric.isOpen_ball (Metric.mem_ball_self hρ0)
    (ζ := fun i y => additiveSmallArgs hmodel X G y i) hz
    (fun i w => additiveSmallArgs_zero_primary hmodel X G hc w i) hhan
    (c := fun κ w => X.formal word sign n' π jQ jq κ (chartBoundedOrd G w)) hca
    (by linarith [X.radius_positive] : (0 : ℝ) < 2 * X.radius) hcb hsmall hser hN
  exact h

/-- The coefficient of the extracted function of a large inner clock as a finite triple sum. -/
theorem largeLastFun_coeff_eq_sum {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)) (α : Space m) (B : ℕ)
    {N : ℕ} (hN : ∀ β, (additiveGeomPresentation hmodel X G).productExponent β =
      exponentOfCoordinates m α → ∑ t, β t < N) :
    ((additiveGeomPresentation hmodel X G).flagEvaluation
        (additiveLargeLastFun hmodel X G r0 word sign n' π γ δ B)).coeff (exponentOfCoordinates m α) =
      ∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range B,
        ∑ κ ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range N),
          ordinaryGermAt b (fun t => X.formal word sign n' π jQ jq κ (chartBoundedOrd G (complexify t))) *
            largeTermCoeff hmodel X G r0 π (logChoiceUnitCount γ) (logChoiceUnitCount δ) α jQ jq κ := by
  classical
  have hsa : ∀ jQ jq, (additiveGeomPresentation hmodel X G).SmallAnalytic (fun y =>
      (largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ) (logChoiceUnitCount δ) y *
        invClockQ hmodel X G y ^ jQ * invClockInner X G y ^ jq) *
      chargeSeries (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2))
        (fun i => additiveSmallArgs hmodel X G y i)) := fun jQ jq =>
    teSA_geom hmodel X G fun y hy =>
      (((geom_an_largePrefactorUnit hmodel X G r0 π _ _ hy).mul
        ((geom_an_invClockQ hmodel X G hy).pow jQ)).mul
          ((geom_an_invClockInner hmodel X G hy).pow jq)).mul
        (geom_an_formalSeries hmodel X G word sign n' π jQ jq hy)
  have hfun : additiveLargeLastFun hmodel X G r0 word sign n' π γ δ B = fun y =>
      ∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range B,
        (largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ) (logChoiceUnitCount δ) y *
          invClockQ hmodel X G y ^ jQ * invClockInner X G y ^ jq) *
        chargeSeries (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2))
          (fun i => additiveSmallArgs hmodel X G y i) := by
    funext y
    unfold additiveLargeLastFun
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun jQ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun jq _ => ?_
    ring
  rw [hfun, teEval_sum (additiveGeomPresentation hmodel X G) _
      (fun jQ _ => teSA_sum (additiveGeomPresentation hmodel X G) _ fun jq _ => hsa jQ jq),
    teCoeff_sum]
  refine Finset.sum_congr rfl fun jQ _ => ?_
  rw [teEval_sum (additiveGeomPresentation hmodel X G) _ (fun jq _ => hsa jQ jq), teCoeff_sum]
  exact Finset.sum_congr rfl fun jq _ =>
    largeSeriesTerm_coeff hmodel X G hc word sign n' π _ _ α jQ jq hN

/-- The last-band coefficient identity of a large inner clock, for one prefactor and one choice of
logarithms. -/
theorem additiveLarge_key {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) {n' : ℕ} {π : ℤ × ℤ × ℕ × ℕ}
    (hπ : π ∈ X.prefactors word sign n') (γ : Fin π.2.2.1 → Option (Fin m))
    (δ : Fin π.2.2.2 → Option (Fin m)) (α : Space m) :
    (Function.support fun κ : Fin 7 → ℕ => X.terminal.largeGerm G word sign (n', π, κ) *
        ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
          largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ) (logChoiceUnitCount δ) y *
            ∏ g, additiveLargeGenFun hmodel X G g y ^ κ g)).coeff (exponentOfCoordinates m α)).Finite ∧
      ((additiveGeomPresentation hmodel X G).flagEvaluation
          (additiveLargeLastFun hmodel X G r0 word sign n' π γ δ
            (matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl α m + 1))).coeff
          (exponentOfCoordinates m α) =
        ∑ᶠ κ : Fin 7 → ℕ, X.terminal.largeGerm G word sign (n', π, κ) *
          ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
            largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ) (logChoiceUnitCount δ) y *
              ∏ g, additiveLargeGenFun hmodel X G g y ^ κ g)).coeff (exponentOfCoordinates m α) := by
  classical
  have hd := X.denominator_pos
  obtain ⟨B, hB⟩ : ∃ B, B = matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl α m + 1 :=
    ⟨_, rfl⟩
  rw [← hB]
  have hN := fun β (hβ : (additiveGeomPresentation hmodel X G).productExponent β =
      exponentOfCoordinates m α) => geom_fibre_total_lt hmodel X G hβ
  rw [← hB] at hN
  obtain ⟨S5, hS5⟩ : ∃ S5 : Finset (Fin 5 → ℕ),
      S5 = Fintype.piFinset (fun _ : Fin 5 => Finset.range ((5 + 6 * m) * B + 1)) := ⟨_, rfl⟩
  obtain ⟨T7, hT7⟩ : ∃ T7 : Finset (Fin 7 → ℕ), T7 = ((Finset.range B ×ˢ Finset.range B) ×ˢ S5).image
      (fun p : (ℕ × ℕ) × (Fin 5 → ℕ) => chargeIndex X.denominator p.1.1 p.1.2 p.2) := ⟨_, rfl⟩
  have hAtr : ∀ jQ jq κ, B ≤ jQ ∨ B ≤ jq →
      largeTermCoeff hmodel X G r0 π (logChoiceUnitCount γ) (logChoiceUnitCount δ) α jQ jq κ = 0 :=
    fun jQ jq κ h => largeTerm_coeff_eq_zero_of_trunc hmodel X G r0 π _ _ α jQ jq κ (hB ▸ h)
  have hsupp : (Function.support fun κ : Fin 7 → ℕ => X.terminal.largeGerm G word sign (n', π, κ) *
      ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
        largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ) (logChoiceUnitCount δ) y *
          ∏ g, additiveLargeGenFun hmodel X G g y ^ κ g)).coeff (exponentOfCoordinates m α)) ⊆ ↑T7 := by
    intro κ hκ
    rw [Function.mem_support] at hκ
    by_cases hdv : X.denominator ∣ κ 1 ∧ X.denominator ∣ κ 2
    · have hκeq := chargeIndex_decompose X hdv
      rw [hκeq, largeGenCoeff_chargeIndex hmodel X G hc] at hκ
      have hA : largeTermCoeff hmodel X G r0 π (logChoiceUnitCount γ) (logChoiceUnitCount δ) α
          (κ 1 / X.denominator) (κ 2 / X.denominator) ![κ 0, κ 3, κ 4, κ 5, κ 6] ≠ 0 :=
        fun h => hκ (by rw [h, mul_zero])
      have hjQ : κ 1 / X.denominator < B := by
        by_contra hcon
        exact hA (hAtr _ _ _ (Or.inl (not_lt.mp hcon)))
      have hjq : κ 2 / X.denominator < B := by
        by_contra hcon
        exact hA (hAtr _ _ _ (Or.inr (not_lt.mp hcon)))
      have hκ5 : ![κ 0, κ 3, κ 4, κ 5, κ 6] ∈ S5 := by
        by_contra hcon
        rw [hS5] at hcon
        exact hA (largeTermCoeff_eq_zero_of_big hmodel X G hc π _ _ α _ _ hN _ hcon)
      rw [Finset.mem_coe, hT7, Finset.mem_image]
      exact ⟨((κ 1 / X.denominator, κ 2 / X.denominator), ![κ 0, κ 3, κ 4, κ 5, κ 6]),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hjQ, Finset.mem_range.mpr hjq⟩, hκ5⟩, hκeq.symm⟩
    · exact absurd (by rw [largeGerm_eq_zero_of_not_dvd X G word sign n' π κ hdv, zero_mul]) hκ
  refine ⟨(Finset.finite_toSet T7).subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, hT7, Finset.sum_image,
    largeLastFun_coeff_eq_sum hmodel X G hc word sign n' π γ δ α B hN, ← hS5,
    Finset.sum_product, Finset.sum_product]
  · refine Finset.sum_congr rfl fun jQ _ => Finset.sum_congr rfl fun jq _ =>
      Finset.sum_congr rfl fun κ _ => ?_
    rw [largeGerm_chargeIndex X G word sign hπ, largeGenCoeff_chargeIndex hmodel X G hc]
  · intro p _ q _ hpq
    obtain ⟨h1, h2, h3⟩ := chargeIndex_injective hd hpq
    exact Prod.ext (Prod.ext h1 h2) h3

end Key

end Hilbert16.AdditiveA

import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.BoundedFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.GeomFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.GeomRoom
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeKey
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.MatchesWeighted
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
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The last-band coefficient identity of a bounded inner clock

For an ordinary inner clock, a prefactor and logarithm choices, the coefficient at a prefix of the
flag evaluation of the function extracted by the last band of the prefix values (the unit prefactor
times the finite double sum of the bounded formal coefficients times the powers of `Q^{-1/d}` and
`Q^{-1/d} log Q`) is the finite sum of the terminal coefficient germs times the coefficients of the
flag evaluations of the unit prefactor times the generator monomials. The truncation at the matching
bound loses nothing: a matching multi-index has degree below it in the slot of `Q^{-1/d}`, and in the
slots of `Q^{-1/d}` and of the logarithmic blocks of the outer clock together (their shifts share the
first index of the outer clock and their value there).
Source: `06-additive.tex:1173–1252,1389–1434,1713–1748`; `07-regular.tex:478–509`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

theorem slotOrder_zero_fun {p : ℕ} (T : Finset (Fin p)) (N : ℕ) (w : ComplexSpace n) :
    SlotOrder T N (fun _ : (Fin p → ℂ) × ComplexSpace n => (0 : ℂ)) w := by
  intro γ _
  unfold smallTaylorCoeff
  rw [iteratedFDeriv_fun_zero]
  simp

/-- A log-linear combination `y_s · U + ∑_u c_u y_{(blk, u)}` has order one in a set of slots
containing `s` and the used block slots. -/
theorem slotOrder_logLinear {m' : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {V : Set (ComplexSpace n)} (hV : IsOpen V)
    (s : Fin (5 + 6 * m')) (blk : Fin 6) (c : Space m') {T : Finset (Fin (5 + 6 * m'))}
    (hs : s ∈ T) (hT : ∀ u, c u ≠ 0 → slotBlock blk u ∈ T)
    {U : (Fin (5 + 6 * m') → ℂ) × ComplexSpace n → ℂ} (hU : AnalyticOnNhd ℂ U (Metric.ball 0 ρ ×ˢ V))
    {w : ComplexSpace n} (hw : w ∈ V) :
    SlotOrder T 1 (fun y => y.1 s * U y +
      ∑ u : Fin m', if c u ≠ 0 then ((c u : ℝ) : ℂ) * y.1 (slotBlock blk u) else 0) w := by
  classical
  have hmem : ((0 : Fin (5 + 6 * m') → ℂ), w) ∈ Metric.ball (0 : Fin (5 + 6 * m') → ℂ) ρ ×ˢ V :=
    ⟨Metric.mem_ball_self hρ, hw⟩
  have hcoord : ∀ t, AnalyticOnNhd ℂ (fun y : (Fin (5 + 6 * m') → ℂ) × ComplexSpace n => y.1 t)
      (Metric.ball 0 ρ ×ˢ V) := fun t y _ => analyticAt_pi_iff.mp analyticAt_fst t
  have hterm : ∀ u : Fin m', AnalyticAt ℂ (fun y : (Fin (5 + 6 * m') → ℂ) × ComplexSpace n =>
      if c u ≠ 0 then ((c u : ℝ) : ℂ) * y.1 (slotBlock blk u) else 0) (0, w) := by
    intro u
    by_cases h : c u ≠ 0
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      exact analyticAt_const.mul (hcoord _ _ hmem)
    · simp only [h, ↓reduceIte]
      exact analyticAt_const
  have h1 : SlotOrder T (1 + 0) (fun y : (Fin (5 + 6 * m') → ℂ) × ComplexSpace n => y.1 s * U y) w :=
    SlotOrder.mul hρ hV (hcoord s) hU hw (slotOrder_coord hs w) (slotOrder_zero T U w)
  have h2 : SlotOrder T 1 (fun y : (Fin (5 + 6 * m') → ℂ) × ComplexSpace n =>
      ∑ u : Fin m', if c u ≠ 0 then ((c u : ℝ) : ℂ) * y.1 (slotBlock blk u) else 0) w := by
    refine slotOrder_sum _ (fun u _ => hterm u) fun u _ => ?_
    by_cases h : c u ≠ 0
    · have hf : (fun y : (Fin (5 + 6 * m') → ℂ) × ComplexSpace n =>
          if c u ≠ 0 then ((c u : ℝ) : ℂ) * y.1 (slotBlock blk u) else 0) =
          fun y => ((c u : ℝ) : ℂ) * y.1 (slotBlock blk u) := funext fun y => if_pos h
      rw [hf]
      have := SlotOrder.mul hρ hV (fun _ _ => analyticAt_const) (hcoord _) hw
        (slotOrder_zero T (fun _ => ((c u : ℝ) : ℂ)) w) (slotOrder_coord (hT u h) w)
      simpa using this
    · have hf : (fun y : (Fin (5 + 6 * m') → ℂ) × ComplexSpace n =>
          if c u ≠ 0 then ((c u : ℝ) : ℂ) * y.1 (slotBlock blk u) else 0) = fun _ => 0 :=
        funext fun y => if_neg h
      rw [hf]
      exact slotOrder_zero_fun T 1 w
  exact SlotOrder.add ((hcoord s _ hmem).mul (hU _ hmem))
    (Finset.analyticAt_fun_sum _ fun u _ => hterm u) (by simpa using h1) h2

section Key

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
  (G : PrimitiveFlagMap model D)

/-- The function extracted at the last band of the prefix values of a bounded inner clock. -/
def additiveBoundedLastFun (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℕ)
    (δ : Fin π.2 → Option (Fin m)) (B : ℕ) : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ :=
  fun y => boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ) y *
    ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
      X.boundedFormal word sign n' π ![κ0, κ1] (chartClock0Ord G y.2) (chartBoundedOrd G y.2) *
        (y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y)) ^ κ0 *
        (additiveSmallArgs hmodel X G y 2) ^ κ1

/-- The slots of `Q^{-1/d}` and of the logarithmic blocks of the outer clock. -/
def outerLogSlots : Finset (Fin (5 + 6 * m)) := by
  classical
  exact insert (slotHQ m) ((Finset.univ.filter fun u =>
    F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0).image (slotBlock 1))

theorem matchesBoundAux_monotone {E : FlagChartExtension D} (P : FlagPresentation E) (hp : 0 < P.count)
    (α : Space m) : Monotone (matchesBoundAux P m le_rfl α) :=
  monotone_nat_of_le_succ fun u => matchesBoundAux_mono P m le_rfl α hp u

/-- On the fibre of a prefix, the slots of `Q^{-1/d}` and of the logarithmic blocks of the outer
clock have total degree below the matching bound. -/
theorem outerLogSlots_sum_lt {α : Space m} {β : Fin (5 + 6 * m) → ℕ}
    (hβ : (additiveGeomPresentation hmodel X G).productExponent β = exponentOfCoordinates m α) :
    ∑ t ∈ outerLogSlots hmodel G, β t <
      matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl α m + 1 := by
  classical
  set P := additiveGeomPresentation hmodel X G
  set i := additiveOuterLeadNode hmodel G
  set s := flagFirstIndex (F.coefficient i)
  have hp : 0 < P.count := by show 0 < 5 + 6 * m; omega
  have hd : 0 < (1 / (X.denominator : ℝ)) := one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  have hi_pos := (outerLead_coeff_pos_local hmodel G).1
  have hsm : s < m := flagFirstIndex_lt_of_pos_local hi_pos
  have hM := (teMatches_last_iff P α β).mpr hβ
  have hexpHQ : P.exponent (slotHQ m) = (1 / (X.denominator : ℝ)) • F.coefficient i := by
    show additiveGeomExponent hmodel X G ⟨0, by omega⟩ = _
    rw [geomExp_scalar hmodel X G 0 (by norm_num)]
    rfl
  have hfiHQ : flagFirstIndex (P.exponent (slotHQ m)) = s := by
    rw [hexpHQ]
    exact (smul_pos_of_pos_local hd hi_pos).2
  have hblk : ∀ u, F.coefficient i u ≠ 0 → P.exponent (slotBlock 1 u) =
      (1 / (X.denominator : ℝ)) • F.coefficient i - F.coefficient u := by
    intro u hu
    show additiveGeomExponent hmodel X G (slotBlock 1 u) = _
    rw [geomExp_block]
    simp only [additiveGeomBlockExp, Fin.isValue, one_ne_zero, ↓reduceIte]
    exact if_pos hu
  have hsu : ∀ u : Fin m, F.coefficient i u ≠ 0 → s ≤ u.val := by
    intro u hu
    by_contra hlt
    exact hu (flagFirstIndex_zero_of_lt_local u.isLt (Nat.lt_of_not_ge hlt))
  have hT : ∀ t ∈ outerLogSlots hmodel G, flagFirstIndex (P.exponent t) = s ∧
      P.exponent t ⟨s, lt_of_lt_of_le hsm le_rfl⟩ = P.exponent (slotHQ m) ⟨s, lt_of_lt_of_le hsm le_rfl⟩ := by
    intro t ht
    unfold outerLogSlots at ht
    rcases Finset.mem_insert.mp ht with h | h
    · subst h
      exact ⟨hfiHQ, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      have hu' : F.coefficient i u ≠ 0 := (Finset.mem_filter.mp hu).2
      have hu_nf : u ∉ Set.range F.freeNode :=
        (G.primary (additiveOuterPrimaryIndex hmodel G)).polynomial_logs i
          (additiveOuterLeadCoeff_pos hmodel G).ne' u hu'
      refine ⟨?_, ?_⟩
      · rw [hblk u hu']
        exact (shifted_log_pos_local hd hi_pos hu_nf (hsu u hu')).2
      · rw [hblk u hu', hexpHQ]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [F.triangular u ⟨s, _⟩ (hsu u hu'), sub_zero]
  have h1 := matches_sum_lt_boundAux P m le_rfl α hp hM hsm (outerLogSlots hmodel G) (slotHQ m)
    hfiHQ hT
  have h2 : matchesBoundAux P m le_rfl α (s + 1) ≤ matchesBoundAux P m le_rfl α m :=
    matchesBoundAux_monotone P hp α (Nat.succ_le_of_lt hsm)
  exact lt_of_lt_of_le h1 (h2.trans (Nat.le_succ _))

theorem geom_an_boundedFormal (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℕ)
    (κ : Fin 2 → ℕ) {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v) :
    AnalyticOnNhd ℂ (fun w => X.boundedFormal word sign n' π κ (chartClock0Ord G w) (chartBoundedOrd G w))
      (additiveGeomOrdDomain X G) := by
  intro w hw
  obtain ⟨hq_in, _⟩ := ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hw
  have hbf := X.boundedFormal_analytic word sign n' π κ
    (chartClock0Ord G w, chartBoundedOrd G w) ⟨hq_in, chartBoundedOrd_mem_room X G hw⟩
  exact analyticAt_comp_of ((analyticAt_chartClock0Ord G (geomOrd_mem_domains X G hw).2.1).prod
    (analyticAt_chartBoundedOrd_geom X G hw)) hbf

/-- The bounded terminal coefficient germ at a prefactor of the record. -/
theorem boundedGerm_eq {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (word : List (Fin a)) (sign : Bool) {N : ℕ} {π : ℤ × ℕ}
    (hπ : π ∈ X.boundedPrefactors word sign N) (κ : Fin 2 → ℕ) :
    X.terminal.boundedGerm G v word sign (N, π, κ) =
      ordinaryGermAt b (fun t => X.boundedFormal word sign N π κ (chartClock0Ord G (complexify t))
        (chartBoundedOrd G (complexify t))) := by
  unfold AdditiveATerminalData.boundedGerm
  apply teGerm_congr
  filter_upwards [eventually_chartBall G] with t ht
  rw [chartBoundedOrd_agrees_real G ht, chartClock0Ord_real_agreement G t ht, hc]
  simp only [AdditiveChargeData.terminal]
  rw [if_pos hπ]
  rfl

theorem boundedGerm_eq_zero_of_not_mem {v : BoundedOrdinaryInput D.ordinaryDomain}
    (word : List (Fin a)) (sign : Bool) (N : ℕ) (π : ℤ × ℕ) (κ : Fin 2 → ℕ)
    (hπ : π ∉ X.boundedPrefactors word sign N) :
    X.terminal.boundedGerm G v word sign (N, π, κ) = 0 := by
  unfold AdditiveATerminalData.boundedGerm
  have hz : (fun t : Space n => X.terminal.bounded word sign N π κ (v.value t) (G.boundedArguments t)) =
      fun _ => 0 := by
    funext t
    simp only [AdditiveChargeData.terminal]
    rw [if_neg hπ]
  rw [hz]
  exact teGerm_zero

/-- The coefficient of a term of the bounded double sum. -/
def boundedTermCoeff (bpow : ℤ) (vE : ℕ) (α : Space m) (κ0 κ1 : ℕ) : ComplexOrdinaryGerm b :=
  ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
    boundedPrefactorUnit hmodel X G bpow vE y *
      (y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y)) ^ κ0 *
      (additiveSmallArgs hmodel X G y 2) ^ κ1)).coeff (exponentOfCoordinates m α)

theorem boundedGenCoeff_eq (bpow : ℤ) (vE : ℕ) (α : Space m) (κ : Fin 2 → ℕ) :
    ((additiveGeomPresentation hmodel X G).flagEvaluation (fun y =>
      boundedPrefactorUnit hmodel X G bpow vE y * ∏ g, additiveBoundedGenFun hmodel X G g y ^ κ g)).coeff
        (exponentOfCoordinates m α) = boundedTermCoeff hmodel X G bpow vE α (κ 0) (κ 1) := by
  unfold boundedTermCoeff
  congr 2
  funext y
  rw [Fin.prod_univ_two]
  simp only [additiveBoundedGenFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

/-- Terms beyond the matching bound have zero coefficient. -/
theorem boundedTermCoeff_eq_zero {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v) (bpow : ℤ) (vE : ℕ) (α : Space m) (κ0 κ1 : ℕ)
    (hj : matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl α m + 1 ≤ κ0 ∨
      matchesBoundAux (additiveGeomPresentation hmodel X G) m le_rfl α m + 1 ≤ κ1) :
    boundedTermCoeff hmodel X G bpow vE α κ0 κ1 = 0 := by
  classical
  set P := additiveGeomPresentation hmodel X G
  set B := matchesBoundAux P m le_rfl α m + 1
  obtain ⟨ρ0, hρ0, hsub⟩ := exists_ball_prod_subset (isOpen_geomRoom hmodel X G)
    (geomRoom_zero_mem hmodel X G)
  have hV : IsOpen (Metric.ball (complexify b) ρ0) := Metric.isOpen_ball
  have hbV : complexify b ∈ Metric.ball (complexify b) ρ0 := Metric.mem_ball_self hρ0
  have an : ∀ {f : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n → ℂ},
      (∀ y ∈ additiveGeomRoom hmodel X G, AnalyticAt ℂ f y) →
      AnalyticOnNhd ℂ f (Metric.ball 0 ρ0 ×ˢ Metric.ball (complexify b) ρ0) :=
    fun h y hy => h y (hsub hy)
  have hu := an fun y hy => geom_an_boundedPrefactorUnit hmodel X G bpow vE hy
  have hg0 := an fun y hy => geom_an_boundedGenFun hmodel X G 0 hy
  have hg1 := an fun y hy => geom_an_boundedGenFun hmodel X G 1 hy
  have huQ := an fun y hy => geom_an_unitQ hmodel X G hy (-1 / (X.denominator : ℝ))
  have huL := an fun y hy => geom_an_unitLogQ hmodel X G hy
  have hcoord : ∀ s, AnalyticOnNhd ℂ (fun y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n => y.1 s)
      (Metric.ball 0 ρ0 ×ˢ Metric.ball (complexify b) ρ0) := fun s y _ => geom_an_coord s y
  -- the order of the term in a set of slots, from the orders of the two generators
  have hterm : ∀ (T : Finset (Fin (5 + 6 * m))) {N₀ N₁ : ℕ} (w : ComplexSpace n),
      w ∈ Metric.ball (complexify b) ρ0 →
      SlotOrder T N₀ (additiveBoundedGenFun hmodel X G 0) w →
      SlotOrder T N₁ (additiveBoundedGenFun hmodel X G 1) w →
      SlotOrder T (0 + κ0 * N₀ + κ1 * N₁) (fun y =>
        boundedPrefactorUnit hmodel X G bpow vE y *
          (y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y)) ^ κ0 *
          (additiveSmallArgs hmodel X G y 2) ^ κ1) w := by
    intro T N₀ N₁ w hw h0 h1
    have e0 := SlotOrder.pow hρ0 hV hg0 hw h0 κ0
    have e1 := SlotOrder.pow hρ0 hV hg1 hw h1 κ1
    have e2 := SlotOrder.mul hρ0 hV hu (fun y hy => (hg0 y hy).pow κ0) hw (slotOrder_zero _ _ w) e0
    exact SlotOrder.mul hρ0 hV (fun y hy => (hu y hy).mul ((hg0 y hy).pow κ0))
      (fun y hy => (hg1 y hy).pow κ1) hw e2 e1
  rcases hj with h0 | h1
  · apply teEval_coeff_eq_zero_of_slotOrder P (T := {slotHQ m}) (N := B)
    · filter_upwards [teComplexify_eventually hV hbV] with t ht
      have hg0o : SlotOrder {slotHQ m} (1 + 0) (additiveBoundedGenFun hmodel X G 0) (complexify t) :=
        SlotOrder.mul hρ0 hV (hcoord _) huQ ht (slotOrder_coord (Finset.mem_singleton_self _) _)
          (slotOrder_zero _ _ _)
      have h := hterm {slotHQ m} (complexify t) ht hg0o (slotOrder_zero _ _ _)
      refine h.mono ?_
      simp only [add_zero, zero_add, mul_one, mul_zero]
      exact h0
    · intro β hβ
      rw [Finset.sum_singleton]
      exact geom_fibre_lt hmodel X G hβ _
  · apply teEval_coeff_eq_zero_of_slotOrder P (T := outerLogSlots hmodel G) (N := B)
    · filter_upwards [teComplexify_eventually hV hbV] with t ht
      have hf : additiveBoundedGenFun hmodel X G 1 = fun y =>
          unitPower (-1 / (X.denominator : ℝ)) (additiveThetaQ hmodel G y) *
          (y.1 (slotHQ m) * unitLogFactorQ hmodel G y +
            ∑ u : Fin m, if F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 then
              ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) * y.1 (slotBlock 1 u)
            else 0) := by
        funext y
        show additiveSmallArgs hmodel X G y 2 = _
        simp only [additiveSmallArgs, hc]
        rfl
      have hlin := slotOrder_logLinear hρ0 hV (slotHQ m) 1 (F.coefficient (additiveOuterLeadNode hmodel G))
        (T := outerLogSlots hmodel G) (by unfold outerLogSlots; exact Finset.mem_insert_self _ _)
        (fun u hu => by
          unfold outerLogSlots
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩)) huL ht
      have hg1o : SlotOrder (outerLogSlots hmodel G) (0 + 1) (additiveBoundedGenFun hmodel X G 1)
          (complexify t) := by
        have hlinA : AnalyticOnNhd ℂ (fun y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n =>
            y.1 (slotHQ m) * unitLogFactorQ hmodel G y +
              ∑ u : Fin m, if F.coefficient (additiveOuterLeadNode hmodel G) u ≠ 0 then
                ((F.coefficient (additiveOuterLeadNode hmodel G) u : ℝ) : ℂ) * y.1 (slotBlock 1 u)
              else 0) (Metric.ball 0 ρ0 ×ˢ Metric.ball (complexify b) ρ0) := by
          intro y hy
          refine ((hcoord _ y hy).mul (huL y hy)).add (Finset.analyticAt_fun_sum _ fun u _ => ?_)
          split_ifs
          · exact analyticAt_const.mul (hcoord _ y hy)
          · exact analyticAt_const
        rw [hf]
        exact SlotOrder.mul hρ0 hV huQ hlinA ht (slotOrder_zero _ _ _) hlin
      have h := hterm (outerLogSlots hmodel G) (complexify t) ht (slotOrder_zero _ _ _) hg1o
      refine h.mono ?_
      simp only [add_zero, zero_add, mul_one, mul_zero]
      exact h1
    · intro β hβ
      exact outerLogSlots_sum_lt hmodel X G hβ

end Key

end Hilbert16.AdditiveA

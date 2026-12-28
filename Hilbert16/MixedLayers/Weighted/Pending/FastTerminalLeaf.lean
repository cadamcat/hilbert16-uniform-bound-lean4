import Hilbert16.AdditivePrimitives.ResonanceInverse
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.SelectedJetWord
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastAdmissibility
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Pending.FastFormalFamily
import Hilbert16.MixedLayers.Pending.FastRecipeIndexSupport
import Hilbert16.MixedLayers.Pending.FastRecipeJetEnvelope
import Hilbert16.MixedLayers.Pending.FastRecipeJetSummable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.FastSlotForm
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFlagEvaluation
import Hilbert16.MixedLayers.Weighted.Pending.FastRecipeSeries
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLower
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.FastChargeMultiple
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.FastCoefficientAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.FastSlotTermAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoeff
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# The terminal coefficients are the terminal extractions of the label's bin
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fastTerminal_flagFirstIndex_lt {r : ℕ} {ν : Space r}
    (hν : 0 < exponentOfCoordinates r ν) : flagFirstIndex ν < r := by
  classical
  unfold flagFirstIndex
  split_ifs with h
  · obtain ⟨hl, _⟩ := Nat.find_spec h
    exact hl
  · have hzero : ν = 0 := by
      funext i
      by_contra hi
      exact h ⟨i.val, i.isLt, hi⟩
    subst ν
    simp [exponentOfCoordinates_zero] at hν

private theorem fastTerminal_allEarly {E : FlagChartExtension D} (P : FlagPresentation E) :
    ∀ s, P.Early m s := by
  intro s
  change flagFirstIndex (P.exponent s) < m
  exact fastTerminal_flagFirstIndex_lt (P.exponent_positive s)

private theorem fastTerminal_pointAt {E : FlagChartExtension D} (P : FlagPresentation E)
    (hP : ∀ s, P.Early m s) (t : ComplexSpace n) :
    P.pointAt m (Fin.append t (0 : ComplexSpace k)) = (0, t) := by
  have hOrd : complexOrdinaryPart (Fin.append t (0 : ComplexSpace k)) = t := by
    funext i
    simp [complexOrdinaryPart, Fin.append_left]
  apply Prod.ext
  · funext s
    simp [FlagPresentation.pointAt, hP s]
  · change complexOrdinaryPart (Fin.append t (0 : ComplexSpace k)) = t
    exact hOrd

private theorem fastTerminal_shifted {E : FlagChartExtension D} (P : FlagPresentation E)
    (s : Fin P.count) (t : ComplexSpace n) :
    P.shifted m s (Fin.append t (0 : ComplexSpace k)) = P.factor s t := by
  have hOrd : complexOrdinaryPart (Fin.append t (0 : ComplexSpace k)) = t := by
    funext i
    simp [complexOrdinaryPart, Fin.append_left]
  have hsum : (∑ l : Fin m, if m ≤ l.val then
      ((P.exponent s l : ℝ) : ℂ) * flagScales E (Fin.append t (0 : ComplexSpace k)) l else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have hnot : ¬ m ≤ l.val := Nat.not_le_of_gt l.isLt
    simp [hnot]
  simp [FlagPresentation.shifted, flagShiftFrom, hOrd, hsum]

open Classical in
private theorem fastTerminal_extract_at_freeZero {E : FlagChartExtension D} (P : FlagPresentation E)
    (hP : ∀ s, P.Early m s) (α : Space m) (t : ComplexSpace n) :
    P.extract m le_rfl α (Fin.append t (0 : ComplexSpace k)) =
      ∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl α β then
        smallTaylorCoeff P.value (0, t) β * ∏ s, P.factor s t ^ β s else 0 := by
  simp [FlagPresentation.extract, fastTerminal_pointAt P hP t,
    fastTerminal_shifted P (t := t)]

private theorem fastRecipe_coefficient_at_number (t : MixedFastRecipeIndex) (p : ℕ)
    (hp : mixedFastRecipeNumbering t = p) (sign : Bool) (xb : Space a) (oL oW : ℝ) :
    (mixedFastRecipe C).coefficient sign p xb oL oW =
      fastTerminalCoefficient S t.1 t.2.1 t.2.2.1 t.2.2.2 (mixedKernelPoint C xb) := by
  classical
  have hnum : Function.Injective mixedFastRecipeNumbering :=
    (Countable.exists_injective_nat MixedFastRecipeIndex).choose_spec
  unfold mixedFastRecipe
  dsimp
  split_ifs with h
  · have ht : h.choose = t := hnum (h.choose_spec.trans hp.symm)
    rw [ht]
  · exact False.elim (h ⟨t, hp⟩)

private theorem fastRecipe_monomial_at_number (t : MixedFastRecipeIndex) (p : ℕ)
    (hp : mixedFastRecipeNumbering t = p) (sign : Bool) :
    (mixedFastRecipe C).monomial sign p = mixedFastRecipeMonomial t := by
  classical
  have hnum : Function.Injective mixedFastRecipeNumbering :=
    (Countable.exists_injective_nat MixedFastRecipeIndex).choose_spec
  unfold mixedFastRecipe
  dsimp
  split_ifs with h
  · have ht : h.choose = t := hnum (h.choose_spec.trans hp.symm)
    rw [ht]
  · exact False.elim (h ⟨t, hp⟩)

private theorem fastTerminal_inverseDegree_lt_finalBin
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (e : Space m)
    (β : Fin (Fintype.card (FastSlotIndex g)) → ℕ)
    (hβ : (β (fastPoleRatio g (fastExtension D)).inverseSlot : ℝ) + 1 ≤
      κ.finalConstant * (1 + ∑ l : Fin m,
        if l.val < g.retirementNode.val + 1 then |e l| else 0)) :
    β (fastPoleRatio g (fastExtension D)).inverseSlot <
      fastGevreyDegree κ.gevrey
        (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e) := by
  let N : ℝ := 1 + ∑ l : Fin m,
    if l.val < g.retirementNode.val + 1 then |e l| else 0
  let x : ℝ := κ.finalConstant * N / κ.gevrey
  let p : ℤ := fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e
  have hN : 0 < N := by
    dsimp [N]
    positivity
  have hx : 0 < x := by
    dsimp [x]
    exact div_pos (mul_pos κ.finalConstant_pos hN) κ.gevrey_pos
  have hlog : Real.logb 2 (2 * x) ≤ (p : ℝ) := by
    have hlog_mul : Real.logb 2 (2 * x) = 1 + Real.logb 2 x := by
      rw [Real.logb_mul (by norm_num) (ne_of_gt hx), Real.logb_self_eq_one (by norm_num)]
    rw [hlog_mul]
    dsimp [p, fastFinalBin]
    push_cast
    have hceil : Real.logb 2 x ≤ ↑(Int.ceil (Real.logb 2 x)) := Int.le_ceil _
    linarith
  have hpowR : 2 * x ≤ (2 : ℝ) ^ (p : ℝ) :=
    (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp hlog
  have hpow : 2 * x ≤ (2 : ℝ) ^ p := by
    simpa only [← Real.rpow_intCast] using hpowR
  have hscaled : 2 * κ.finalConstant * N ≤
      κ.gevrey * (2 : ℝ) ^ p := by
    dsimp [x] at hpow
    have := mul_le_mul_of_nonneg_left hpow κ.gevrey_pos.le
    have hx' : κ.gevrey * (2 * (κ.finalConstant * N / κ.gevrey)) =
        2 * κ.finalConstant * N := by
      field_simp [ne_of_gt κ.gevrey_pos]
    rw [hx'] at this
    simpa [mul_comm] using this
  have hnonneg : 0 ≤ κ.finalConstant * N :=
    mul_nonneg κ.finalConstant_pos.le hN.le
  have hβ' : (β (fastPoleRatio g (fastExtension D)).inverseSlot : ℝ) + 1 ≤
      κ.gevrey * (2 : ℝ) ^ p := by
    calc
      (β (fastPoleRatio g (fastExtension D)).inverseSlot : ℝ) + 1 ≤
          κ.finalConstant * N := by simpa [N] using hβ
      _ ≤ 2 * κ.finalConstant * N := by nlinarith
      _ ≤ κ.gevrey * (2 : ℝ) ^ p := hscaled
  have hnat : β (fastPoleRatio g (fastExtension D)).inverseSlot + 1 ≤
      ⌊κ.gevrey * (2 : ℝ) ^ p⌋₊ := by
    apply Nat.le_floor
    exact_mod_cast hβ'
  have hp : p = fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e := rfl
  simpa [fastGevreyDegree, hp] using Nat.lt_of_lt_of_le
    (Nat.lt_succ_self (β (fastPoleRatio g (fastExtension D)).inverseSlot)) hnat

private theorem fastTerminal_matchedDegree_lt_finalBin
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (ν : ℝ) (hν : 0 ≤ ν) (e : Space m)
    (β : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → ℕ)
    (hβ : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Matches m le_rfl e β) :
    β (fastPoleRatio g (fastExtension D)).inverseSlot <
      fastGevreyDegree κ.gevrey
        (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e) := by
  apply fastTerminal_inverseDegree_lt_finalBin g Φ κ e β
  apply κ.final_dominates ν hν m le_rfl e β
  · exact Nat.succ_le_of_lt g.retirementNode.isLt
  · exact hβ

/-- The leading index of a coefficient vector whose first nonzero entry sits at `l`. -/
private theorem fastTerminal_leadIndex_of_first {m : ℕ} (c : Space m) (l : Fin m) (hpos : c l ≠ 0)
    (hbefore : ∀ i : Fin m, i < l → c i = 0) : leadIndex c = (l : WithTop (Fin m)) := by
  classical
  unfold leadIndex
  apply le_antisymm
  · apply Finset.min_le
    simp [hpos]
  · apply Finset.le_min
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact WithTop.coe_le_coe.mpr (not_lt.mp fun hlt => hb (hbefore b hlt))

/-- The regime of a mixed passage whose dominant clock `1` has the earlier leading node is `gt`. -/
private theorem fastTerminal_regime_order_gt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) : (mixedRegime A).order = .gt := by
  have hlead : ∀ j : Fin 2, leadIndex (clockCoefficient (A.clockExpression j)) =
      ((g.leadingNode j : Fin m) : WithTop (Fin m)) := by
    intro j
    rw [g.primary_eq j]
    exact fastTerminal_leadIndex_of_first _ _ (g.leading_pos j).ne' (g.leading_before j)
  have hother : otherMixedClock 1 = 0 := by decide
  have hdom := g.dominant_earlier
  rw [hother] at hdom
  unfold mixedRegime
  show compare (leadIndex (clockCoefficient (A.clockExpression 0)))
    (leadIndex (clockCoefficient (A.clockExpression 1))) = Ordering.gt
  rw [hlead 0, hlead 1]
  exact compare_gt_iff_gt.mpr (WithTop.coe_lt_coe.mpr hdom)

/-- For a summable family of formal arrays, the coefficient of the coefficientwise sum at an
exponent is the finite sum of the coefficients of the members. -/
private theorem fastTerminal_flagSum_coeff {R : Type*} [Ring R] {m : ℕ}
    (t : ℕ → Hilbert16.Retest.CoefficientArray m R) (hsum : FlagFamilySummable t)
    (ν : Hilbert16.Retest.FlagExponent m) :
    (flagSum t).coeff ν = ∑ᶠ p, (t p).coeff ν := by
  classical
  have hsupp : Hilbert16.Retest.PrefixLeftFinite
      (Function.support fun μ : Hilbert16.Retest.FlagExponent m => ∑ᶠ p, (t p).coeff μ) := by
    refine hsum.1.mono ?_
    intro μ hμ
    simp only [Function.mem_support] at hμ
    simp only [Set.mem_iUnion, Function.mem_support]
    by_contra hc
    push_neg at hc
    exact hμ (finsum_eq_zero_of_forall_eq_zero fun p => hc p)
  unfold flagSum arrayOfCoeff
  rw [dif_pos hsupp]

/-! ### Grading by the lead-node coordinate

The lead-node coordinate of a flag exponent is additive. The coefficients of a product of arrays whose supports lie on
two levels of this coordinate lie on the sum of the levels. -/

private theorem fastLeaf_exponentCoordinates_add (x y : Hilbert16.Retest.FlagExponent m) :
    exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
      have h1 : ofLex (x + y) = ofLex x + ofLex y := ofLex_add _ _
      have hfst : (ofLex (x + y)).1 = (ofLex x).1 + (ofLex y).1 := by
        rw [h1]
        rfl
      have hsnd : (ofLex (x + y)).2 = (ofLex x).2 + (ofLex y).2 := by
        rw [h1]
        rfl
      simp only [exponentCoordinates, hfst, hsnd, ih]
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j
        simp [Pi.add_apply]

private theorem fastLeaf_exponentCoordinates_zero :
    exponentCoordinates m (0 : Hilbert16.Retest.FlagExponent m) = 0 := by
  simpa only [exponentOfCoordinates_zero] using
    (exponentCoordinates_ofCoordinates m (0 : Space m))

private theorem fastLeaf_exponentCoordinates_neg (x : Hilbert16.Retest.FlagExponent m) :
    exponentCoordinates m (-x) = -exponentCoordinates m x := by
  have hsum : exponentCoordinates m x + exponentCoordinates m (-x) = 0 := by
    rw [← fastLeaf_exponentCoordinates_add]
    simp [fastLeaf_exponentCoordinates_zero]
  exact (eq_neg_iff_add_eq_zero).2 (by simpa [add_comm] using hsum)

/-- The lead-node coordinate of a flag exponent. -/
private def fastLeafCoord (lead : Fin m) (e : Hilbert16.Retest.FlagExponent m) : ℝ :=
  exponentCoordinates m e lead

private theorem fastLeafCoord_add (lead : Fin m) (x y : Hilbert16.Retest.FlagExponent m) :
    fastLeafCoord lead (x + y) = fastLeafCoord lead x + fastLeafCoord lead y := by
  unfold fastLeafCoord
  rw [fastLeaf_exponentCoordinates_add]
  rfl

private theorem fastLeafCoord_zero (lead : Fin m) :
    fastLeafCoord lead (0 : Hilbert16.Retest.FlagExponent m) = 0 := by
  unfold fastLeafCoord
  rw [fastLeaf_exponentCoordinates_zero]
  rfl

private theorem fastLeafCoord_ofCoordinates (lead : Fin m) (x : Space m) :
    fastLeafCoord lead (exponentOfCoordinates m x) = x lead := by
  unfold fastLeafCoord
  rw [exponentCoordinates_ofCoordinates]

private theorem fastLeaf_support_mul {R : Type*} [Ring R] (lead : Fin m) {c d : ℝ}
    (x y : Hilbert16.Retest.CoefficientArray m R)
    (hx : Function.support x.coeff ⊆ {e | fastLeafCoord lead e = c})
    (hy : Function.support y.coeff ⊆ {e | fastLeafCoord lead e = d}) :
    Function.support (x * y).coeff ⊆ {e | fastLeafCoord lead e = c + d} := by
  intro e he
  rcases Hilbert16.Retest.CoefficientArray.support_mul_subset x y he with ⟨u, hu, v, hv, rfl⟩
  have hu' : fastLeafCoord lead u = c := hx hu
  have hv' : fastLeafCoord lead v = d := hy hv
  show fastLeafCoord lead (u + v) = c + d
  rw [fastLeafCoord_add, hu', hv']

private theorem fastLeaf_support_one {R : Type*} [Ring R] (lead : Fin m) :
    Function.support (1 : Hilbert16.Retest.CoefficientArray m R).coeff ⊆
      {e | fastLeafCoord lead e = 0} := by
  intro e he
  rw [Function.mem_support] at he
  have hz : e = 0 := by
    by_contra hne
    exact he (by simp [Hilbert16.Retest.CoefficientArray.coeff_one, hne])
  subst hz
  exact fastLeafCoord_zero lead

private theorem fastLeaf_support_pow {R : Type*} [CommRing R] (lead : Fin m) {c : ℝ}
    (x : Hilbert16.Retest.CoefficientArray m R)
    (hx : Function.support x.coeff ⊆ {e | fastLeafCoord lead e = c}) (k : ℕ) :
    Function.support (x ^ k).coeff ⊆ {e | fastLeafCoord lead e = (k : ℝ) * c} := by
  induction k with
  | zero =>
      rw [pow_zero]
      intro e he
      have h0 := fastLeaf_support_one lead he
      simp only [Set.mem_setOf_eq] at h0 ⊢
      rw [h0]
      simp
  | succ k ih =>
      rw [pow_succ]
      intro e he
      have h2 := fastLeaf_support_mul lead (x ^ k) x ih hx he
      simp only [Set.mem_setOf_eq] at h2 ⊢
      rw [h2]
      push_cast
      ring

/-- The support of a constant array (a germ placed at exponent zero). -/
private theorem fastLeaf_support_const {R : Type*} [Ring R] (lead : Fin m) (r : R) :
    Function.support (Hilbert16.Retest.CoefficientArray.constantHom m R r).coeff ⊆
      {e | fastLeafCoord lead e = 0} := by
  intro e he
  have hz : e = 0 := Set.mem_singleton_iff.mp (Hilbert16.Retest.CoefficientArray.support_constantHom_subset r he)
  subst hz
  exact fastLeafCoord_zero lead

/-- The projection of an array onto the exponents of lead-node coordinate zero. -/
private noncomputable def fastLeafProjection {R : Type*} [Zero R] (lead : Fin m)
    (a : Hilbert16.Retest.CoefficientArray m R) : Hilbert16.Retest.CoefficientArray m R := by
  classical
  exact ⟨fun e => if fastLeafCoord lead e = 0 then a.coeff e else 0, a.prefixLeftFinite.mono (by
    intro e he
    change (if fastLeafCoord lead e = 0 then a.coeff e else 0) ≠ 0 at he
    by_contra hnot
    have hzero : a.coeff e = 0 := by
      by_contra hne
      exact hnot (by change a.coeff e ≠ 0; exact hne)
    by_cases hEarly : fastLeafCoord lead e = 0
    · exact he (by simp [hEarly, hzero])
    · exact he (by simp [hEarly]))⟩

private theorem fastLeafProjection_support_subset {R : Type*} [Zero R] (lead : Fin m)
    (a : Hilbert16.Retest.CoefficientArray m R) :
    Function.support (fastLeafProjection lead a).coeff ⊆ Function.support a.coeff := by
  classical
  intro e he
  change (if fastLeafCoord lead e = 0 then a.coeff e else 0) ≠ 0 at he
  by_cases h : fastLeafCoord lead e = 0
  · simpa [h] using he
  · simp [h] at he

private theorem fastLeafProjection_support_zero {R : Type*} [Zero R] (lead : Fin m)
    (a : Hilbert16.Retest.CoefficientArray m R) :
    Function.support (fastLeafProjection lead a).coeff ⊆ {e | fastLeafCoord lead e = 0} := by
  classical
  intro e he
  change (if fastLeafCoord lead e = 0 then a.coeff e else 0) ≠ 0 at he
  by_cases h : fastLeafCoord lead e = 0
  · exact h
  · simp [h] at he

private theorem fastLeaf_coeff_mul_eq {R : Type*} [Ring R]
    (a b : Hilbert16.Retest.CoefficientArray m R) {A B : Set (Hilbert16.Retest.FlagExponent m)}
    (hA : Hilbert16.Retest.PrefixLeftFinite A) (hB : Hilbert16.Retest.PrefixLeftFinite B)
    (ha : Function.support a.coeff ⊆ A) (hb : Function.support b.coeff ⊆ B)
    (e : Hilbert16.Retest.FlagExponent m) :
    (a * b).coeff e =
      ∑ p ∈ Finset.antidiagonal hA.isPWO hB.isPWO e, a.coeff p.1 * b.coeff p.2 := by
  classical
  rw [Hilbert16.Retest.CoefficientArray.coeff_mul]
  apply Finset.sum_subset
  · intro p hp
    rcases Finset.mem_antidiagonal.mp hp with ⟨hpa, hpb, hsum⟩
    exact Finset.mem_antidiagonal.mpr ⟨ha hpa, hb hpb, hsum⟩
  · intro p hp hnot
    by_cases hzero : a.coeff p.1 = 0
    · simp [hzero]
    · have hzero' : b.coeff p.2 = 0 := by
        by_contra hne
        apply hnot
        rcases Finset.mem_antidiagonal.mp hp with ⟨_, _, hsum⟩
        have hpa : p.1 ∈ Function.support a.coeff := by
          change a.coeff p.1 ≠ 0
          exact hzero
        have hpb : p.2 ∈ Function.support b.coeff := by
          change b.coeff p.2 ≠ 0
          exact hne
        exact Finset.mem_antidiagonal.mpr ⟨hpa, hpb, hsum⟩
      simp [hzero']

private theorem fastLeafProjection_mul {R : Type*} [CommRing R] (lead : Fin m)
    (a b : Hilbert16.Retest.CoefficientArray m R)
    (ha : Function.support a.coeff ⊆ {e | fastLeafCoord lead e = 0}) :
    fastLeafProjection lead (a * b) = a * fastLeafProjection lead b := by
  classical
  apply Hilbert16.Retest.CoefficientArray.ext
  funext e
  by_cases he : fastLeafCoord lead e = 0
  · have hA : Hilbert16.Retest.PrefixLeftFinite (Function.support a.coeff) := a.prefixLeftFinite
    have hB : Hilbert16.Retest.PrefixLeftFinite (Function.support b.coeff) := b.prefixLeftFinite
    have hprojB := fastLeafProjection_support_subset lead b
    have hprojected : (fastLeafProjection lead (a * b)).coeff e = (a * b).coeff e := by
      simp [fastLeafProjection, he]
    rw [hprojected, fastLeaf_coeff_mul_eq a b hA hB Set.Subset.rfl Set.Subset.rfl e,
      fastLeaf_coeff_mul_eq a (fastLeafProjection lead b) hA hB Set.Subset.rfl hprojB e]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hzero : a.coeff p.1 = 0
    · simp [hzero]
    · have hpa : p.1 ∈ Function.support a.coeff := by
        change a.coeff p.1 ≠ 0
        exact hzero
      have hpaZ : fastLeafCoord lead p.1 = 0 := ha hpa
      rcases Finset.mem_antidiagonal.mp hp with ⟨_, _, hsum⟩
      have hpbZ : fastLeafCoord lead p.2 = 0 := by
        have hc := congrArg (fastLeafCoord lead) hsum
        rw [fastLeafCoord_add, hpaZ, he] at hc
        linarith
      simp [fastLeafProjection, hpbZ]
  · have hprod : Function.support (a * fastLeafProjection lead b).coeff ⊆
        {e | fastLeafCoord lead e = 0} := by
      intro x hx
      rcases Hilbert16.Retest.CoefficientArray.support_mul_subset _ _ hx with
        ⟨u, hu, v, hv, rfl⟩
      have hu' : fastLeafCoord lead u = 0 := ha hu
      have hv' : fastLeafCoord lead v = 0 := fastLeafProjection_support_zero lead b hv
      show fastLeafCoord lead (u + v) = 0
      rw [fastLeafCoord_add, hu', hv', add_zero]
    have hz : (a * fastLeafProjection lead b).coeff e = 0 := by
      by_contra hne
      exact he (hprod (by change (a * fastLeafProjection lead b).coeff e ≠ 0; exact hne))
    have hprojected : (fastLeafProjection lead (a * b)).coeff e = 0 := by
      simp [fastLeafProjection, he]
    rw [hprojected, hz]

private theorem fastLeafProjection_one {R : Type*} [Ring R] (lead : Fin m) :
    fastLeafProjection lead (1 : Hilbert16.Retest.CoefficientArray m R) = 1 := by
  apply Hilbert16.Retest.CoefficientArray.ext
  funext e
  by_cases he : e = 0
  · subst he
    simp [fastLeafProjection, fastLeafCoord_zero]
  · simp [fastLeafProjection, Hilbert16.Retest.CoefficientArray.coeff_one, he]

private theorem fastLeaf_inverse_support_of_unit {R : Type*} [CommRing R] (lead : Fin m)
    (a : Hilbert16.Retest.CoefficientArray m R) (haUnit : IsUnit a)
    (ha : Function.support a.coeff ⊆ {e | fastLeafCoord lead e = 0}) :
    Function.support (Ring.inverse a).coeff ⊆ {e | fastLeafCoord lead e = 0} := by
  classical
  have hmulProjection := fastLeafProjection_mul lead a (Ring.inverse a) ha
  have hmul : a * Ring.inverse a = 1 := Ring.mul_inverse_cancel a haUnit
  have hprojectedMul : a * fastLeafProjection lead (Ring.inverse a) = 1 := by
    calc
      a * fastLeafProjection lead (Ring.inverse a) =
          fastLeafProjection lead (a * Ring.inverse a) := hmulProjection.symm
      _ = 1 := by rw [hmul, fastLeafProjection_one]
  have hsame : fastLeafProjection lead (Ring.inverse a) = Ring.inverse a := by
    calc
      fastLeafProjection lead (Ring.inverse a) =
          Ring.inverse a * (a * fastLeafProjection lead (Ring.inverse a)) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel a haUnit, one_mul]
      _ = Ring.inverse a * 1 := by rw [hprojectedMul]
      _ = Ring.inverse a := mul_one _
  rw [← hsame]
  exact fastLeafProjection_support_zero lead (Ring.inverse a)

private theorem fastLeaf_inverse_support {R : Type*} [CommRing R] (lead : Fin m)
    (a : Hilbert16.Retest.CoefficientArray m R)
    (ha : Function.support a.coeff ⊆ {e | fastLeafCoord lead e = 0}) :
    Function.support (Ring.inverse a).coeff ⊆ {e | fastLeafCoord lead e = 0} := by
  by_cases haUnit : IsUnit a
  · exact fastLeaf_inverse_support_of_unit lead a haUnit ha
  · rw [Ring.inverse_non_unit a haUnit]
    intro e he
    simp at he

private theorem fastLeaf_support_mul0 {R : Type*} [Ring R] (lead : Fin m)
    (x y : Hilbert16.Retest.CoefficientArray m R)
    (hx : Function.support x.coeff ⊆ {e | fastLeafCoord lead e = 0})
    (hy : Function.support y.coeff ⊆ {e | fastLeafCoord lead e = 0}) :
    Function.support (x * y).coeff ⊆ {e | fastLeafCoord lead e = 0} := by
  intro e he
  have h := fastLeaf_support_mul lead x y hx hy he
  simpa using h

private theorem fastLeaf_support_add {R : Type*} [Ring R] (lead : Fin m)
    (x y : Hilbert16.Retest.CoefficientArray m R)
    (hx : Function.support x.coeff ⊆ {e | fastLeafCoord lead e = 0})
    (hy : Function.support y.coeff ⊆ {e | fastLeafCoord lead e = 0}) :
    Function.support (x + y).coeff ⊆ {e | fastLeafCoord lead e = 0} := by
  intro e he
  rw [Function.mem_support, Hilbert16.Retest.CoefficientArray.coeff_add, Pi.add_apply] at he
  by_contra hne
  apply he
  have hx0 : x.coeff e = 0 := by
    by_contra h
    exact hne (hx (Function.mem_support.mpr h))
  have hy0 : y.coeff e = 0 := by
    by_contra h
    exact hne (hy (Function.mem_support.mpr h))
  rw [hx0, hy0, add_zero]

private theorem fastLeaf_sum_support {ι : Type*} [Fintype ι] {R : Type*} [Ring R] (lead : Fin m)
    (f : ι → Hilbert16.Retest.CoefficientArray m R)
    (hf : ∀ i, Function.support (f i).coeff ⊆ {e | fastLeafCoord lead e = 0}) :
    Function.support (∑ i, f i).coeff ⊆ {e | fastLeafCoord lead e = 0} := by
  classical
  have hcoeff (e : Hilbert16.Retest.FlagExponent m) :
      (∑ i, f i).coeff e = ∑ i, (f i).coeff e := by
    have hsum (s : Finset ι) : (∑ i ∈ s, f i).coeff e = ∑ i ∈ s, (f i).coeff e := by
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert i s hi ih =>
          simp only [Finset.sum_insert hi, Hilbert16.Retest.CoefficientArray.coeff_add,
            Pi.add_apply, ih]
    simpa using hsum (Finset.univ : Finset ι)
  intro e he
  rw [Function.mem_support, hcoeff e] at he
  obtain ⟨i, hi⟩ : ∃ i, (f i).coeff e ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact he (Finset.sum_eq_zero fun i _ => hall i)
  exact hf i (Function.mem_support.mpr hi)

private theorem fastLeaf_ordinaryGermAt_zero (b : Space n) :
    ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  classical
  dsimp [ordinaryGermAt]
  split_ifs with h
  · apply Subtype.ext
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
  · rfl

private theorem fastLeaf_flagConstant_zero :
    flagConstant m (b := b) (fun _ : Space n => (0 : ℂ)) = 0 := by
  unfold flagConstant
  rw [fastLeaf_ordinaryGermAt_zero, map_zero]

private theorem fastLeaf_flagConstant_support (lead : Fin m) (f : Space n → ℂ) :
    Function.support (flagConstant m (b := b) f).coeff ⊆ {e | fastLeafCoord lead e = 0} :=
  fastLeaf_support_const lead _

/-- A single exponent: the support of a monomial array lies at the exponent of its shift. -/
private theorem fastLeaf_flagMonomial_support (lead : Fin m) (x : Space m) (ψ : ℝ) (hx : x lead = ψ) :
    Function.support (flagMonomial m (b := b) x).coeff ⊆ {e | fastLeafCoord lead e = ψ} := by
  intro e he
  have he' : e = exponentOfCoordinates m x :=
    Set.mem_singleton_iff.mp
      (Hilbert16.Retest.CoefficientArray.support_single_subset
        (g := exponentOfCoordinates m x) (r := (1 : ComplexOrdinaryGerm b)) he)
  show fastLeafCoord lead e = ψ
  rw [he', fastLeafCoord_ofCoordinates, hx]

private theorem fastLeaf_formalScale_support (lead j : Fin m) (hle : lead ≤ j) :
    Function.support (formalScale D j).coeff ⊆ {e | fastLeafCoord lead e = 0} := by
  unfold formalScale
  have hmono := fastLeaf_flagMonomial_support (b := b) lead (-(F.coefficient j)) 0 (by
    have htri : F.coefficient j lead = 0 := F.triangular j lead hle
    simp [htri])
  exact fastLeaf_support_mul0 lead _ _ hmono (fastLeaf_flagConstant_support lead _)

private theorem fastLeaf_formalDetuning_zero {A : PrimitiveFlagMap (.mixed S C) D} :
    formalDetuning A 0 = formalClock D (A.clockExpression 1) := by
  unfold formalDetuning
  simp [fastLeaf_flagConstant_zero]

private theorem fastLeaf_formalClock_support {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (c : Fin 2) :
    Function.support (formalClock D (A.clockExpression c)).coeff ⊆
      {e | fastLeafCoord (g.leadingNode 1) e = 0} := by
  have hdom : g.leadingNode 1 < g.leadingNode 0 := by
    simpa [otherMixedClock] using g.dominant_earlier
  have hle : g.leadingNode 1 ≤ g.leadingNode c := by
    fin_cases c
    · exact hdom.le
    · exact le_rfl
  rw [g.primary_eq c]
  unfold formalClock
  apply fastLeaf_support_add
  · apply fastLeaf_sum_support
    intro j
    by_cases hj : g.leadingNode 1 ≤ j
    · exact fastLeaf_support_mul0 _ _ _ (fastLeaf_flagConstant_support _ _)
        (fastLeaf_formalScale_support _ _ hj)
    · have hcoef : (A.primary (g.primaryIndex c)).coefficient j = 0 :=
        g.leading_before c j (lt_of_lt_of_le (not_le.mp hj) hle)
      have hz : flagConstant m (b := b)
          (fun _ => (((A.primary (g.primaryIndex c)).coefficient j : ℝ) : ℂ)) = 0 := by
        rw [hcoef]
        simpa using (fastLeaf_flagConstant_zero (b := b))
      rw [hz, zero_mul]
      intro e he
      simp at he
  · exact fastLeaf_flagConstant_support _ _

/-- The decay array of a clock at a real rate: its exponents have lead-node coordinate `ρ` times the coefficient
of that clock at the lead node. -/
private theorem fastLeaf_decay_support {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (c : Fin 2) (ρ : ℝ) :
    Function.support (formalDecayRate D (A.clockExpression c) ρ).coeff ⊆
      {e | fastLeafCoord (g.leadingNode 1) e =
        ρ * (A.primary (g.primaryIndex c)).coefficient (g.leadingNode 1)} := by
  rw [g.primary_eq c]
  have hmono := fastLeaf_flagMonomial_support (b := b) (g.leadingNode 1)
    (ρ • (A.primary (g.primaryIndex c)).coefficient)
    (ρ * (A.primary (g.primaryIndex c)).coefficient (g.leadingNode 1)) (by simp)
  intro e he
  have h := fastLeaf_support_mul (g.leadingNode 1) _ _ hmono
    (fastLeaf_flagConstant_support (g.leadingNode 1) _) he
  simpa using h

/-- The formal monomial of a slope-zero mixed monomial: its exponents have lead-node coordinate `rate 1` times the
leading coefficient of the dominant clock. -/
private theorem fastLeaf_monomial_support {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (μ : MixedMonomial) (hμ : μ.slope = 0) :
    Function.support (mixedMonomialArray A μ).coeff ⊆
      {e | fastLeafCoord (g.leadingNode 1) e = μ.rate 1 * g.leadingCoeff 1} := by
  have hdom : g.leadingNode 1 < g.leadingNode 0 := by
    simpa [otherMixedClock] using g.dominant_earlier
  have hc0 : (A.primary (g.primaryIndex 0)).coefficient (g.leadingNode 1) = 0 :=
    g.leading_before 0 _ hdom
  have hL0 := fastLeaf_formalClock_support (A := A) g 0
  have hL1 := fastLeaf_formalClock_support (A := A) g 1
  have hD0 := fastLeaf_decay_support (A := A) g 0 (μ.rate 0)
  have hD1 := fastLeaf_decay_support (A := A) g 1 (μ.rate 1)
  have hdet : formalDetuning A μ.slope = formalClock D (A.clockExpression 1) := by
    rw [hμ]
    exact fastLeaf_formalDetuning_zero
  have hI0 := fastLeaf_inverse_support (g.leadingNode 1) _ hL0
  have hI1 := fastLeaf_inverse_support (g.leadingNode 1) _ hL1
  unfold mixedMonomialArray
  rw [hdet]
  have G1 := fastLeaf_support_mul (g.leadingNode 1) _ _ hD0 hD1
  have G2 := fastLeaf_support_mul (g.leadingNode 1) _ _
    (fastLeaf_support_pow (g.leadingNode 1) _ hL0 (μ.clockPower 0))
    (fastLeaf_support_pow (g.leadingNode 1) _ hL1 (μ.clockPower 1))
  have G3 := fastLeaf_support_mul (g.leadingNode 1) _ _
    (fastLeaf_support_pow (g.leadingNode 1) _ hI0 (μ.inversePower 0))
    (fastLeaf_support_pow (g.leadingNode 1) _ hI1 (μ.inversePower 1))
  have G4 := fastLeaf_support_mul (g.leadingNode 1) _ _
    (fastLeaf_support_pow (g.leadingNode 1) _ hL1 μ.detuningPower)
    (fastLeaf_support_pow (g.leadingNode 1) _ hI1 μ.inverseDetuningPower)
  have G12 := fastLeaf_support_mul (g.leadingNode 1) _ _ G1 G2
  have G123 := fastLeaf_support_mul (g.leadingNode 1) _ _ G12 G3
  have G1234 := fastLeaf_support_mul (g.leadingNode 1) _ _ G123 G4
  intro e he
  have h := G1234 he
  simp only [Set.mem_setOf_eq] at h ⊢
  rw [h, hc0]
  simp only [MixedUnbalancedGeometry.leadingCoeff]
  ring

/-- A term of the recipe: its coefficient is supported where the lead-node coordinate is `rate 1` times the leading
coefficient of the dominant clock. -/
private theorem fastLeaf_mixedTerm_support {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (R : MixedTerminalRecipe a) (sign : Bool) (q : ℕ)
    (hslope : (R.monomial sign q).slope = 0) :
    Function.support (mixedTerm R A sign q).coeff ⊆
      {e | fastLeafCoord (g.leadingNode 1) e = (R.monomial sign q).rate 1 * g.leadingCoeff 1} := by
  unfold mixedTerm
  intro e he
  have h := fastLeaf_support_mul (g.leadingNode 1) _ _
    (fastLeaf_flagConstant_support (g.leadingNode 1) _) (fastLeaf_monomial_support g _ hslope) he
  simpa using h

private theorem fastLeaf_shift_fields (μ : MixedMonomial) (k : ℕ) :
    (mixedMonomialShift μ k).rate = μ.rate ∧ (mixedMonomialShift μ k).slope = μ.slope := by
  unfold mixedMonomialShift
  split <;> exact ⟨rfl, rfl⟩

/-- The jet of a recipe whose monomials have natural clock-one rates and zero slope keeps both properties. -/
private theorem fastLeaf_jet_fields (R : MixedTerminalRecipe a)
    (hR : ∀ (sign : Bool) (q : ℕ), (∃ n : ℕ, (R.monomial sign q).rate 1 = n) ∧ (R.monomial sign q).slope = 0)
    (word : List (Fin a)) :
    ∀ (sign : Bool) (q : ℕ), (∃ n : ℕ, ((mixedRecipeJet C.layout word R).monomial sign q).rate 1 = n) ∧
      ((mixedRecipeJet C.layout word R).monomial sign q).slope = 0 := by
  induction word with
  | nil => exact hR
  | cons j rest ih =>
      intro sign q
      have hstep : mixedRecipeJet C.layout (j :: rest) R =
          mixedRecipeDerivative _ _ _ (mixedRecipeJet C.layout rest R) := rfl
      rw [hstep]
      obtain ⟨⟨n, hn⟩, hs⟩ := ih sign (q / 11)
      have hshift := fastLeaf_shift_fields ((mixedRecipeJet C.layout rest R).monomial sign (q / 11)) (q % 11)
      exact ⟨⟨n, by show (mixedMonomialShift _ _).rate 1 = n; rw [hshift.1, hn]⟩,
        by show (mixedMonomialShift _ _).slope = 0; rw [hshift.2, hs]⟩

private theorem fastLeaf_fastRecipe_fields (sign : Bool) (p : ℕ) :
    (∃ n : ℕ, ((mixedFastRecipe C).monomial sign p).rate 1 = n) ∧
      ((mixedFastRecipe C).monomial sign p).slope = 0 := by
  classical
  unfold mixedFastRecipe
  dsimp
  split_ifs with ht
  · exact ⟨⟨ht.choose.1, rfl⟩, rfl⟩
  · exact ⟨⟨0, rfl⟩, rfl⟩

/-- Every nonzero coefficient of a term of the terminal jet sits at an exponent whose lead-node coordinate is a natural
multiple of the leading coefficient of the dominant clock. -/
private theorem fastLeaf_term_natural {A : PrimitiveFlagMap (.mixed S C) D} (word : List (Fin a))
    (g : MixedUnbalancedGeometry A 1) (sign : Bool) (q : ℕ) (e : Space m)
    (hne : (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign q).coeff
      (exponentOfCoordinates m e) ≠ 0) :
    ∃ n : ℕ, e (g.leadingNode 1) = n * g.leadingCoeff 1 := by
  obtain ⟨⟨n, hn⟩, hs⟩ := fastLeaf_jet_fields (mixedFastRecipe C) fastLeaf_fastRecipe_fields word sign q
  refine ⟨n, ?_⟩
  have h : fastLeafCoord (g.leadingNode 1) (exponentOfCoordinates m e) =
      ((mixedRecipeJet C.layout word (mixedFastRecipe C)).monomial sign q).rate 1 * g.leadingCoeff 1 :=
    fastLeaf_mixedTerm_support g _ sign q hs (Function.mem_support.mpr hne)
  rw [fastLeafCoord_ofCoordinates, hn] at h
  exact h

/-- The weighted charge is the lead-node coordinate over the leading coefficient. -/
private theorem fastLeaf_weightedCharge {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (e : Space m) :
    weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) e = e (g.leadingNode 1) / g.leadingCoeff 1 := by
  unfold weightedCharge
  rw [dif_pos (g.leadingNode 1).isLt]

private theorem fastLeaf_value_zero {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ)
    (hν : ¬ ∃ j : ℕ, (j : ℝ) = ν) (p : ℤ) :
    fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p = fun _ => 0 := by
  funext y
  have hs : fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p y = fun _ => 0 := by
    funext v
    unfold fastValueShift fastBaseValueAt
    rw [dif_neg hν]
  unfold fastValue
  rw [hs, mixedOutputJet_zero_fun]

/-- The presentation value of a natural charge is analytic on a product of a small ball about zero with an open
neighbourhood of the complexified base point. The wide room of the value is open and contains `(0, complexify b)`:
the box point satisfies the coefficient-point bounds, and the ratio unit is bounded below on the box. -/
private theorem fastLeaf_smallAnalytic {A : PrimitiveFlagMap (.mixed S C) D} (word : List (Fin a))
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (r : ℕ) (p : ℤ) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)).SmallAnalytic
      (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey (r : ℝ) true p) := by
  classical
  obtain ⟨-, hbbox, hboxdom, hboxO⟩ := fastBox_props (b := b) g κ
  have hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (complexify b)‖ :=
    fastRatioUnit_room_floor κ (fastRatioUnit_lower g Φ κ _ hbbox)
  have hu0 : g.ratioUnit (fastExtension D) (complexify b) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfloor
    linarith [κ.cutoff_pos]
  have hmem : ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), complexify b) ∈
      fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter (r : ℝ) true p := by
    obtain ⟨h1, h2, h3⟩ := hboxO _ hbbox
    have hslot : ∀ t : Fin (Fintype.card (FastSlotIndex g)),
        ‖((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), complexify b).1 t‖ < 2 * κ.slot := by
      intro t
      show ‖(0 : ℂ)‖ < 2 * κ.slot
      rw [norm_zero]
      linarith [κ.slot_pos]
    exact ⟨hboxdom hbbox, h1, h2, h3, hslot, (by simpa using hu0), (fun h => by cases h), hfloor⟩
  obtain ⟨u, v, hu, hv, h0, hbv, huv⟩ := isOpen_prod_iff.mp
    (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
      (r : ℝ) true p) _ _ hmem
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hu _ h0
  refine ⟨ρ, v, hρ, hv, hbv, ?_⟩
  exact AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word (r : ℝ) true p)
    (fun y hy => huv (Set.mk_mem_prod (hball hy.1) hy.2))

open scoped Topology BigOperators

private theorem fastFinal_finset_univ_succ (n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 ((Finset.univ : Finset (Fin n)).map (Fin.succEmb n)) := by
  ext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp
  · simp [Finset.mem_map]

private theorem fastFinal_finset_univ_diff_map_succ {n : ℕ} (s : Finset (Fin n)) :
    (Finset.univ : Finset (Fin (n + 1))) \ s.map (Fin.succEmb n) =
      insert 0 (((Finset.univ : Finset (Fin n)) \ s).map (Fin.succEmb n)) := by
  ext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp
  · simp [Finset.mem_map]

private theorem fastFinal_finset_univ_diff_insert_map_succ {n : ℕ} (s : Finset (Fin n)) :
    (Finset.univ : Finset (Fin (n + 1))) \ insert 0 (s.map (Fin.succEmb n)) =
      ((Finset.univ : Finset (Fin n)) \ s).map (Fin.succEmb n) := by
  ext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp
  · simp [Finset.mem_map]

private theorem fastFinal_filter_fin_succ {n : ℕ} (s : Finset (Fin n)) :
    List.filter (fun j : Fin (n + 1) => j ∈ s.map (Fin.succEmb n))
      (List.map Fin.succ (List.finRange n)) =
    List.map Fin.succ (List.filter (fun j : Fin n => j ∈ s) (List.finRange n)) := by
  rw [List.filter_map]
  apply congrArg (List.map Fin.succ)
  apply List.filter_congr
  intro j _
  simp [Finset.mem_map]

private theorem fastFinal_filter_fin_insert_succ {n : ℕ} (s : Finset (Fin n)) :
    List.filter (fun j : Fin (n + 1) => j ∈ insert 0 (s.map (Fin.succEmb n)))
      (List.map Fin.succ (List.finRange n)) =
    List.map Fin.succ (List.filter (fun j : Fin n => j ∈ s) (List.finRange n)) := by
  rw [List.filter_map]
  apply congrArg (List.map Fin.succ)
  apply List.filter_congr
  intro j _
  simp [Finset.mem_map]

private theorem fastFinal_selectedJetWord_succ {m : ℕ} {word : List (Fin m)}
    (i : Fin m) (s : Finset (Fin word.length)) :
    Hilbert16.Blueprint.Elimination.selectedJetWord (i :: word)
        (s.map (Fin.succEmb word.length)) =
      Hilbert16.Blueprint.Elimination.selectedJetWord word s := by
  unfold Hilbert16.Blueprint.Elimination.selectedJetWord
  simp only [List.length_cons]
  rw [List.finRange_succ, List.filter_cons]
  have hz : decide ((0 : Fin (word.length + 1)) ∈ s.map (Fin.succEmb word.length)) = false := by
    simp
  simp only [hz, Bool.false_eq_true, ite_false]
  rw [fastFinal_filter_fin_succ, List.map_map]
  apply List.map_congr_left
  intro j _
  simp

private theorem fastFinal_selectedJetWord_insert_zero {m : ℕ} {word : List (Fin m)}
    (i : Fin m) (s : Finset (Fin word.length)) :
    Hilbert16.Blueprint.Elimination.selectedJetWord (i :: word)
        (insert 0 (s.map (Fin.succEmb word.length))) =
      i :: Hilbert16.Blueprint.Elimination.selectedJetWord word s := by
  unfold Hilbert16.Blueprint.Elimination.selectedJetWord
  simp only [List.length_cons]
  rw [List.finRange_succ, List.filter_cons]
  have hz : decide ((0 : Fin (word.length + 1)) ∈ insert 0 (s.map (Fin.succEmb word.length))) = true := by
    simp
  simp only [hz, ite_true]
  rw [fastFinal_filter_fin_insert_succ]
  simp only [List.map_cons, List.get_cons_zero]
  rw [List.map_map]
  congr 1

private theorem fastFinal_sum_powerset_map {α β M : Type*} [DecidableEq α] [DecidableEq β]
    [AddCommMonoid M] (e : α ↪ β) (s : Finset α) (G : Finset β → M) :
    ∑ t ∈ s.powerset, G (t.map e) = ∑ t ∈ (s.map e).powerset, G t := by
  classical
  refine Finset.sum_bij (fun t _ => t.map e) ?_ ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_powerset.mpr ((Finset.map_subset_map).2 (Finset.mem_powerset.mp ht))
  · intro t₁ _ t₂ _ h
    exact Finset.map_injective e h
  · intro u hu
    refine ⟨s.filter (fun a => e a ∈ u), Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext b
    simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨_, hau⟩, hab⟩
      rw [← hab]
      exact hau
    · intro hb
      have hsub : u ⊆ s.map e := Finset.mem_powerset.mp hu
      rcases Finset.mem_map.mp (hsub hb) with ⟨a, haS, rfl⟩
      exact ⟨a, ⟨haS, hb⟩, rfl⟩
  · intro t _
    rfl

private theorem fastFinal_coordDeriv_mul {m : ℕ} {f g : ComplexSpace m → ℂ} {z : ComplexSpace m}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (i : Fin m) :
    Hilbert16.AdditivePrimitives.coordDeriv i (fun y => f y * g y) z =
      f z * Hilbert16.AdditivePrimitives.coordDeriv i g z +
        g z * Hilbert16.AdditivePrimitives.coordDeriv i f z := by
  unfold Hilbert16.AdditivePrimitives.coordDeriv
  change (fderiv ℂ (f * g) z) (Pi.single i 1) =
    f z * (fderiv ℂ g z) (Pi.single i 1) + g z * (fderiv ℂ f z) (Pi.single i 1)
  rw [fderiv_mul hf hg]
  simp [smul_eq_mul]

private theorem fastFinal_complexProfileJet_mul {m : ℕ} {U : Set (ComplexSpace m)}
    (hU : IsOpen U) {f g : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (word : List (Fin m))
    {z : ComplexSpace m} (hz : z ∈ U) :
    Hilbert16.Blueprint.Elimination.complexProfileJet word (fun y => f y * g y) z =
      ∑ s ∈ (Finset.univ : Finset (Fin word.length)).powerset,
        Hilbert16.Blueprint.Elimination.complexProfileJet
            (Hilbert16.Blueprint.Elimination.selectedJetWord word s) f z *
          Hilbert16.Blueprint.Elimination.complexProfileJet
            (Hilbert16.Blueprint.Elimination.selectedJetWord word (Finset.univ \ s)) g z := by
  induction word generalizing z with
  | nil => simp [Hilbert16.Blueprint.Elimination.complexProfileJet,
      Hilbert16.Blueprint.Elimination.selectedJetWord]
  | cons i rest ih =>
      let positions : Finset (Finset (Fin rest.length)) :=
        (Finset.univ : Finset (Fin rest.length)).powerset
      let jetF : Finset (Fin rest.length) → ComplexSpace m → ℂ := fun s y =>
        Hilbert16.Blueprint.Elimination.complexProfileJet
          (Hilbert16.Blueprint.Elimination.selectedJetWord rest s) f y
      let jetG : Finset (Fin rest.length) → ComplexSpace m → ℂ := fun s y =>
        Hilbert16.Blueprint.Elimination.complexProfileJet
          (Hilbert16.Blueprint.Elimination.selectedJetWord rest
            ((Finset.univ : Finset (Fin rest.length)) \ s)) g y
      let jetProduct : Finset (Fin rest.length) → ComplexSpace m → ℂ := fun s y =>
        jetF s y * jetG s y
      let rhsTerm : Finset (Fin (rest.length + 1)) → ℂ := fun s =>
        Hilbert16.Blueprint.Elimination.complexProfileJet
            (Hilbert16.Blueprint.Elimination.selectedJetWord (i :: rest) s) f z *
          Hilbert16.Blueprint.Elimination.complexProfileJet
            (Hilbert16.Blueprint.Elimination.selectedJetWord (i :: rest)
              ((Finset.univ : Finset (Fin (rest.length + 1))) \ s)) g z
      have heq :
          Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun y => f y * g y) =ᶠ[𝓝 z]
            fun y => ∑ s ∈ positions, jetProduct s y := by
        filter_upwards [hU.mem_nhds hz] with y hy
        simpa [positions, jetF, jetG, jetProduct] using ih hy
      have hjetF : ∀ s, DifferentiableAt ℂ (jetF s) z := by
        intro s
        exact (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf
          (Hilbert16.Blueprint.Elimination.selectedJetWord rest s) z hz).differentiableAt
      have hjetG : ∀ s, DifferentiableAt ℂ (jetG s) z := by
        intro s
        exact (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hg
          (Hilbert16.Blueprint.Elimination.selectedJetWord rest
            ((Finset.univ : Finset (Fin rest.length)) \ s)) z hz).differentiableAt
      have hcoord :
          Hilbert16.AdditivePrimitives.coordDeriv i
              (fun y => ∑ s ∈ positions, jetProduct s y) z =
            ∑ s ∈ positions,
              (jetF s z * Hilbert16.AdditivePrimitives.coordDeriv i (jetG s) z +
                jetG s z * Hilbert16.AdditivePrimitives.coordDeriv i (jetF s) z) := by
        change Hilbert16.AdditivePrimitives.coordDeriv i
            (fun y => ∑ s ∈ positions, (jetF s * jetG s) y) z = _
        rw [Hilbert16.AdditivePrimitives.coordDeriv_sum positions
          (fun s _ => (hjetF s).mul (hjetG s)) i]
        refine Finset.sum_congr rfl ?_
        intro s _
        exact fastFinal_coordDeriv_mul (hjetF s) (hjetG s) i
      have hsplit :
          (∑ s ∈ (Finset.univ : Finset (Fin (rest.length + 1))).powerset, rhsTerm s) =
            ∑ s ∈ positions,
              (jetF s z * Hilbert16.AdditivePrimitives.coordDeriv i (jetG s) z +
                jetG s z * Hilbert16.AdditivePrimitives.coordDeriv i (jetF s) z) := by
        rw [fastFinal_finset_univ_succ, Finset.sum_powerset_insert (by simp)]
        rw [← fastFinal_sum_powerset_map (Fin.succEmb rest.length)
          (Finset.univ : Finset (Fin rest.length)) rhsTerm]
        rw [← fastFinal_sum_powerset_map (Fin.succEmb rest.length)
          (Finset.univ : Finset (Fin rest.length)) (fun s => rhsTerm (insert 0 s))]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro s _
        simp only [rhsTerm]
        rw [fastFinal_finset_univ_diff_map_succ, fastFinal_finset_univ_diff_insert_map_succ]
        rw [fastFinal_selectedJetWord_succ (word := rest) i s,
          fastFinal_selectedJetWord_insert_zero (word := rest) i
            ((Finset.univ : Finset (Fin rest.length)) \ s),
          fastFinal_selectedJetWord_insert_zero (word := rest) i s,
          fastFinal_selectedJetWord_succ (word := rest) i (Finset.univ \ s)]
        simp only [Hilbert16.AdditivePrimitives.complexProfileJet_cons]
        ring
      calc
        Hilbert16.Blueprint.Elimination.complexProfileJet (i :: rest) (fun y => f y * g y) z =
            Hilbert16.AdditivePrimitives.coordDeriv i
              (Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun y => f y * g y)) z := by
          rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons]
        _ = Hilbert16.AdditivePrimitives.coordDeriv i
              (fun y => ∑ s ∈ positions, jetF s y * jetG s y) z := by
          change Hilbert16.AdditivePrimitives.coordDeriv i
              (Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun y => f y * g y)) z =
            Hilbert16.AdditivePrimitives.coordDeriv i (fun y => ∑ s ∈ positions, jetProduct s y) z
          unfold Hilbert16.AdditivePrimitives.coordDeriv
          rw [heq.fderiv_eq]
        _ = _ := hcoord
        _ = _ := hsplit.symm

private theorem fastFinal_selectedJetWord_count_le {p : ℕ} (word : List (Fin p))
    (s : Finset (Fin word.length)) (t : Fin p) :
    (Hilbert16.Blueprint.Elimination.selectedJetWord word s).count t ≤ word.count t := by
  have hsub : List.Sublist (Hilbert16.Blueprint.Elimination.selectedJetWord word s) word := by
    unfold Hilbert16.Blueprint.Elimination.selectedJetWord
    have hfilter :
        List.Sublist
          (List.filter (fun i : Fin word.length => i ∈ s) (List.finRange word.length))
          (List.finRange word.length) := List.filter_sublist
    have h := hfilter.map (fun i => word.get i)
    simpa only [List.map_get_finRange] using h
  exact hsub.count_le t

private theorem fastFinal_coordDeriv_comp_projection {p : ℕ} {t i : Fin p}
    {g : ℂ → ℂ} {x : ComplexSpace p} (hg : DifferentiableAt ℂ g (x t)) :
    Hilbert16.AdditivePrimitives.coordDeriv i (fun y => g (y t)) x =
      if i = t then deriv g (x t) else 0 := by
  let L : ComplexSpace p →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) t
  have hL : HasFDerivAt (fun y : ComplexSpace p => y t) L x := by
    have hfun : (fun y : ComplexSpace p => L y) = fun y => y t := by
      funext y
      simp [L, ContinuousLinearMap.proj_apply]
    rw [← hfun]
    exact L.hasFDerivAt
  have hG : HasFDerivAt g
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv g (x t))) (x t) :=
    hg.hasDerivAt.hasFDerivAt
  have hcomp := hG.comp x hL
  unfold Hilbert16.AdditivePrimitives.coordDeriv
  change (fderiv ℂ (g ∘ fun y : ComplexSpace p => y t) x) (Pi.single i 1) = _
  rw [hcomp.fderiv]
  by_cases hit : i = t
  · subst i
    simp [L, ContinuousLinearMap.comp_apply]
  · simp [L, hit, ContinuousLinearMap.comp_apply]

private theorem fastFinal_coordPower_profileJet {p : ℕ} (t : Fin p) (Q : ℕ)
    (word : List (Fin p)) (x : ComplexSpace p) :
    Hilbert16.Blueprint.Elimination.complexProfileJet word (fun y => y t ^ Q) x =
      if ∀ i ∈ word, i = t then
        iteratedDeriv word.length (fun z : ℂ => z ^ Q) (x t) else 0 := by
  induction word generalizing x with
  | nil =>
      simp [Hilbert16.Blueprint.Elimination.complexProfileJet]
  | cons i rest ih =>
      by_cases hit : i = t
      · by_cases hrest : ∀ j ∈ rest, j = t
        · have hEq :
            Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun y => y t ^ Q) =
              fun y => iteratedDeriv rest.length (fun z : ℂ => z ^ Q) (y t) := by
            funext y
            simpa only [ite_eq_left_iff.mpr fun h => absurd hrest h] using ih y
          have hdiff : DifferentiableAt ℂ
              (fun z : ℂ => iteratedDeriv rest.length (fun z : ℂ => z ^ Q) z) (x t) := by
            have hfun :
                (fun z : ℂ => iteratedDeriv rest.length (fun z : ℂ => z ^ Q) z) =
                  fun z => (Q.descFactorial rest.length : ℂ) * z ^ (Q - rest.length) := by
              funext z
              simp [iteratedDeriv_pow]
            rw [hfun]
            fun_prop
          have hjet :
              Hilbert16.AdditivePrimitives.coordDeriv i
                (Hilbert16.Blueprint.Elimination.complexProfileJet rest
                  (fun y => y t ^ Q)) x =
              deriv (fun z : ℂ => iteratedDeriv rest.length
                (fun z : ℂ => z ^ Q) z) (x t) := by
            rw [hEq]
            simpa [hit] using
              (fastFinal_coordDeriv_comp_projection (t := t) (i := i) hdiff)
          rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons, hjet,
            ← iteratedDeriv_succ]
          have hallWord : ∀ j ∈ i :: rest, j = t := by
            intro j hj
            rcases List.mem_cons.mp hj with h | h
            · simpa [h] using hit
            · exact hrest j h
          rw [if_pos hallWord, List.length_cons]
        · have hEq :
            Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun y => y t ^ Q) =
              fun _ => 0 := by
            funext y
            have := ih y
            rw [if_neg hrest] at this
            exact this
          rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons, hEq]
          simp [hit, hrest, Hilbert16.AdditivePrimitives.coordDeriv]
      · by_cases hrest : ∀ j ∈ rest, j = t
        · have hEq :
            Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun y => y t ^ Q) =
              fun y => iteratedDeriv rest.length (fun z : ℂ => z ^ Q) (y t) := by
            funext y
            have := ih y
            rw [if_pos hrest] at this
            exact this
          have hdiff : DifferentiableAt ℂ
              (fun z : ℂ => iteratedDeriv rest.length
                (fun z : ℂ => z ^ Q) z) (x t) := by
            have hfun :
                (fun z : ℂ => iteratedDeriv rest.length (fun z : ℂ => z ^ Q) z) =
                  fun z => (Q.descFactorial rest.length : ℂ) * z ^ (Q - rest.length) := by
              funext z
              simp [iteratedDeriv_pow]
            rw [hfun]
            fun_prop
          rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons, hEq,
            fastFinal_coordDeriv_comp_projection (t := t) (i := i) hdiff]
          simp [hit]
        · have hEq :
            Hilbert16.Blueprint.Elimination.complexProfileJet rest (fun y => y t ^ Q) =
              fun _ => 0 := by
            funext y
            have := ih y
            rw [if_neg hrest] at this
            exact this
          rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons, hEq]
          simp [hit, hrest, Hilbert16.AdditivePrimitives.coordDeriv]

private theorem fastFinal_coordPower_profileJet_eq_zero {p : ℕ} {t : Fin p}
    {Q : ℕ} {word : List (Fin p)} {x : ComplexSpace p}
    (hx : x t = 0) (hcount : word.count t < Q) :
    Hilbert16.Blueprint.Elimination.complexProfileJet word (fun y => y t ^ Q) x = 0 := by
  rw [fastFinal_coordPower_profileJet]
  by_cases hall : ∀ i ∈ word, i = t
  · have hlen : word.length = word.count t := by
      have hlen_all : ∀ {w : List (Fin p)}, (∀ i ∈ w, i = t) → w.length = w.count t := by
        intro w hw
        induction w with
        | nil => simp
        | cons i rest ih =>
            have hi : i = t := hw i List.mem_cons_self
            have hrest : ∀ j ∈ rest, j = t := by
              intro j hj
              exact hw j (List.mem_cons_of_mem i hj)
            simp [hi, ih hrest]
      exact hlen_all hall
    rw [if_pos hall, hlen]
    have hne : word.count t ≠ Q := by omega
    rw [show x t = 0 from hx]
    rw [iteratedDeriv_fun_pow_zero]
    simp [hne]
  · simp [hall]

private def fastFinal_sliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

open scoped ContDiff in
private theorem fastFinal_profileJet_slice_eq_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {value : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hvalue : AnalyticOnNhd ℂ value room) (c : ComplexSpace n) (word : List (Fin p))
    {X : Fin p → ℂ} (hX : (X, c) ∈ room) :
    Hilbert16.Blueprint.Elimination.complexProfileJet word (fun Z => value (Z, c)) X =
      iteratedFDeriv ℂ word.length value (X, c) (fastFinal_sliceDirs word) := by
  induction word generalizing X with
  | nil =>
      simp [Hilbert16.Blueprint.Elimination.complexProfileJet,
        iteratedFDeriv_zero_apply]
  | cons i rest ih =>
      have hopen : IsOpen {Z : Fin p → ℂ | (Z, c) ∈ room} :=
        hroom.preimage (Continuous.prodMk continuous_id continuous_const)
      have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) value (X, c) :=
        (hvalue (X, c) hX).contDiffAt
      have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length value) (X, c) :=
        hAt.differentiableAt_iteratedFDeriv
          (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
      have hev : Hilbert16.Blueprint.Elimination.complexProfileJet rest
          (fun Z => value (Z, c)) =ᶠ[𝓝 X]
            fun Z => iteratedFDeriv ℂ rest.length value (Z, c)
              (fastFinal_sliceDirs rest) := by
        filter_upwards [hopen.mem_nhds hX] with Z hZ
        exact ih hZ
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.coordDeriv, hev.fderiv_eq]
      let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
        fun y => iteratedFDeriv ℂ rest.length value y (fastFinal_sliceDirs rest)
      have hg : DifferentiableAt ℂ g (X, c) :=
        hdiff.continuousMultilinear_apply_const (fastFinal_sliceDirs rest)
      have hincl : DifferentiableAt ℂ (fun Z : Fin p → ℂ => (Z, c)) X := by
        have heq : (fun Z : Fin p → ℂ => (Z, c)) =
            fun Z => ContinuousLinearMap.inl ℂ (Fin p → ℂ) (ComplexSpace n) Z +
              ((0 : Fin p → ℂ), c) := by
          funext Z
          ext <;> simp [ContinuousLinearMap.inl_apply]
        rw [heq]
        exact ((ContinuousLinearMap.inl ℂ (Fin p → ℂ) (ComplexSpace n)).differentiableAt).add
          (differentiableAt_const _)
      have hmap : fderiv ℂ (fun Z : Fin p → ℂ => (Z, c)) X =
          ContinuousLinearMap.inl ℂ (Fin p → ℂ) (ComplexSpace n) := by
        have heq : (fun Z : Fin p → ℂ => (Z, c)) =
            fun Z => ContinuousLinearMap.inl ℂ (Fin p → ℂ) (ComplexSpace n) Z +
              ((0 : Fin p → ℂ), c) := by
          funext Z
          ext <;> simp [ContinuousLinearMap.inl_apply]
        rw [heq, fderiv_add_const]
        exact (ContinuousLinearMap.inl ℂ (Fin p → ℂ) (ComplexSpace n)).hasFDerivAt.fderiv
      have hchain :
          fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
            fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
        have hcomp := fderiv_comp (x := X) hg hincl
        rw [show (fun Z => g (Z, c)) = g ∘ (fun Z => (Z, c)) by rfl, hcomp]
        simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
      have hsucc :=
        hdiff.iteratedFDeriv_succ_apply_left'
          (m := fastFinal_sliceDirs (i :: rest))
      have hdirs0 : fastFinal_sliceDirs (n := n) (i :: rest) 0 =
          ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
        simp [fastFinal_sliceDirs]
      have hdirsTail :
          Fin.tail (fastFinal_sliceDirs (n := n) (i :: rest)) =
            fastFinal_sliceDirs (n := n) rest := by
        funext r
        change fastFinal_sliceDirs (n := n) (i :: rest) r.succ =
          fastFinal_sliceDirs (n := n) rest r
        simp [fastFinal_sliceDirs]
      rw [hdirs0, hdirsTail] at hsucc
      change fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        iteratedFDeriv ℂ (rest.length + 1) value (X, c) (fastFinal_sliceDirs (i :: rest))
      rw [hchain]
      exact hsucc.symm

private theorem fastFinal_smallTaylorCoeff_eq_slice_jet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {value : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hvalue : AnalyticOnNhd ℂ value room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff value y β =
      Hilbert16.Blueprint.Elimination.complexProfileJet (multiIndexList β)
          (fun X => value (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  rw [smallTaylorCoeff, ← hyeta]
  have h := fastFinal_profileJet_slice_eq_iterated hroom hvalue y.2
    (multiIndexList β) (hyeta.symm ▸ hy)
  unfold fastFinal_sliceDirs at h
  rw [← h]

private theorem fastFinal_list_sum_finRange {p : ℕ} (f : Fin p → ℕ) :
    ((List.finRange p).map f).sum = ∑ i, f i := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (fun n => f 0 + n) (ih (fun i => f i.succ))

private theorem fastFinal_multiIndexList_count {p : ℕ} (β : Fin p → ℕ) (t : Fin p) :
    (multiIndexList β).count t = β t := by
  unfold multiIndexList
  rw [List.count_flatMap]
  simp only [Function.comp_def]
  rw [fastFinal_list_sum_finRange]
  rw [Finset.sum_eq_single t (fun s _ hs => ?_)
    (fun ht => absurd (Finset.mem_univ t) ht)]
  · simp [List.count_replicate_self]
  · rw [List.count_replicate]
    simp [beq_iff_eq, hs]

private theorem fastFinal_smallTaylorCoeff_factor_zero {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {value factor : (Fin p → ℂ) × ComplexSpace n → ℂ}
    (hvalue : AnalyticOnNhd ℂ value room) (hfactor_analytic : AnalyticOnNhd ℂ factor room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (t : Fin p) (Q : ℕ)
    (hfactor : ∀ z ∈ room, value z = z.1 t ^ Q * factor z)
    (hy0 : y.1 t = 0) (β : Fin p → ℕ) (hβ : β t < Q) :
    smallTaylorCoeff value y β = 0 := by
  let U : Set (ComplexSpace p) := {X | (X, y.2) ∈ room}
  let f : ComplexSpace p → ℂ := fun X => value (X, y.2)
  let H : ComplexSpace p → ℂ := fun X => factor (X, y.2)
  have hU : IsOpen U := hroom.preimage (Continuous.prodMk continuous_id continuous_const)
  have hyU : y.1 ∈ U := hy
  have hf : AnalyticOnNhd ℂ f U := by
    intro X hX
    exact (hvalue (X, y.2) hX).comp₂ analyticAt_id analyticAt_const
  have hH : AnalyticOnNhd ℂ H U := by
    intro X hX
    exact (hfactor_analytic (X, y.2) hX).comp₂ analyticAt_id analyticAt_const
  have hfactor_slice : ∀ X ∈ U, f X = X t ^ Q * H X := by
    intro X hX
    exact hfactor (X, y.2) hX
  have hpower : AnalyticOnNhd ℂ (fun X : ComplexSpace p => X t ^ Q) U := by
    intro X _
    have hcoordinate : AnalyticAt ℂ (fun Z : ComplexSpace p => Z t) X :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) t).analyticAt X).congr
        (Filter.Eventually.of_forall fun _ => rfl)
    exact hcoordinate.pow Q
  have hjetcongr :=
    Hilbert16.AdditivePrimitives.complexProfileJet_congr hU hfactor_slice
      (multiIndexList β) y.1 hyU
  have hjetmul := fastFinal_complexProfileJet_mul hU hpower hH (multiIndexList β) hyU
  have hsum :
      (∑ s ∈ (Finset.univ : Finset (Fin (multiIndexList β).length)).powerset,
        Hilbert16.Blueprint.Elimination.complexProfileJet
            (Hilbert16.Blueprint.Elimination.selectedJetWord (multiIndexList β) s)
            (fun X : ComplexSpace p => X t ^ Q) y.1 *
          Hilbert16.Blueprint.Elimination.complexProfileJet
            (Hilbert16.Blueprint.Elimination.selectedJetWord (multiIndexList β)
              (Finset.univ \ s)) H y.1) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    have hcount := fastFinal_selectedJetWord_count_le (multiIndexList β) s t
    rw [fastFinal_multiIndexList_count] at hcount
    have hsmall : (Hilbert16.Blueprint.Elimination.selectedJetWord
        (multiIndexList β) s).count t < Q := hcount.trans_lt hβ
    rw [fastFinal_coordPower_profileJet_eq_zero hy0 hsmall]
    simp
  rw [fastFinal_smallTaylorCoeff_eq_slice_jet hroom hvalue hy β, hjetcongr, hjetmul, hsum]
  simp

private def fastLeaf_invRatioUnit {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) : ℂ :=
  (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t) /
    (g.ratioUnit E z.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t))

private theorem fastLeaf_analyticAt_coord {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (t : Fin d) (x : (Fin d → ℂ) × X) :
    AnalyticAt ℂ (fun q : (Fin d → ℂ) × X => q.1 t) x := by
  have hev : AnalyticAt ℂ (fun u : Fin d → ℂ => u t) x.1 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) t).analyticAt x.1
  exact hev.comp analyticAt_fst

private theorem fastLeaf_analyticAt_affine {d : ℕ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (c : Fin d → ℂ) (x : (Fin d → ℂ) × X) :
    AnalyticAt ℂ (fun q : (Fin d → ℂ) × X => 1 + ∑ t, c t * q.1 t) x :=
  analyticAt_const.add (Finset.analyticAt_fun_sum _ fun t _ =>
    analyticAt_const.mul (fastLeaf_analyticAt_coord t x))

private theorem fastLeaf_ratioUnit_analyticOnNhd {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E) :
    AnalyticOnNhd ℂ (g.ratioUnit E) Y.ordinaryDomain := by
  have hE : Y.ordinaryDomain ⊆ E.domain := by
    intro w hw
    unfold MixedChartData.ordinaryDomain at hw
    exact hw.1.1.1
  have h0 := (E.background_analytic (g.leadingNode 1)).mono hE
  have h1 := (E.background_analytic (g.leadingNode (otherMixedClock 1))).mono hE
  have hr := (E.background_analytic g.ratioNode).mono hE
  have hexp : AnalyticOnNhd ℂ (fun w => Complex.exp
      (E.background w (g.leadingNode 1) - E.background w (g.leadingNode (otherMixedClock 1)) -
        E.background w g.ratioNode)) Y.ordinaryDomain :=
    (h0.sub h1 |>.sub hr).cexp
  have hconst : AnalyticOnNhd ℂ
      (fun _ : ComplexSpace n => ((g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ) : ℂ))
      Y.ordinaryDomain := analyticOnNhd_const
  exact hconst.mul hexp

private theorem fastLeaf_ratioUnit_ne_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D) (x : ComplexSpace n) :
    g.ratioUnit E x ≠ 0 := by
  unfold MixedUnbalancedGeometry.ratioUnit
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  exact Complex.ofReal_ne_zero.mpr
    (div_ne_zero (g.leading_pos 1).ne' (g.leading_pos (otherMixedClock 1)).ne')

private theorem fastLeaf_invRatioUnit_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E)
    {y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n}
    (hy : y.2 ∈ Y.ordinaryDomain)
    (hnum : 1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t ≠ 0) :
    AnalyticAt ℂ (fastLeaf_invRatioUnit g E) y := by
  have hunit : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => g.ratioUnit E z.2) y :=
    ((fastLeaf_ratioUnit_analyticOnNhd g Y) y.2 hy).comp analyticAt_snd
  have hnumA : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) y :=
    fastLeaf_analyticAt_affine (fun t => fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1) y
  have hdenA : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t) y :=
    fastLeaf_analyticAt_affine
      (fun t => fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1) y
  have htop : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        g.ratioUnit E z.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t)) y :=
    hunit.mul hnumA
  have hne : g.ratioUnit E y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0 :=
    mul_ne_zero (fastLeaf_ratioUnit_ne_zero g E y.2) hnum
  exact hdenA.div htop hne

private theorem fastLeaf_slotTerm_factor_eq {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (E : FlagChartExtension D) (charge : Bool)
    (s : (MixedCoefficientPoint S → ℂ) × FastSlotPowers) (x : FastActionPoint g) :
    fastSlotTerm g E charge s x =
      x.1.1 (fastPoleRatio g E).inverseSlot ^ s.2.ratio *
        (fastSlotTerm g E charge (s.1, { s.2 with ratio := 0 }) x *
          fastLeaf_invRatioUnit g E x.1 ^ s.2.ratio) := by
  have hratio : ((fastPoleRatio g E).value x.1)⁻¹ =
      x.1.1 (fastPoleRatio g E).inverseSlot * fastLeaf_invRatioUnit g E x.1 := by
    unfold RationalPoleRatio.value fastLeaf_invRatioUnit
    rw [inv_div, mul_div_assoc]
    rfl
  have hpow : ((fastPoleRatio g E).value x.1)⁻¹ ^ s.2.ratio =
      x.1.1 (fastPoleRatio g E).inverseSlot ^ s.2.ratio *
        fastLeaf_invRatioUnit g E x.1 ^ s.2.ratio := by
    rw [hratio, mul_pow]
  unfold fastSlotTerm
  rw [hpow]
  simp only [pow_zero, mul_one]
  ring

private theorem fastLeaf_ordinaryGermAt_zero_of_eventually (b : Space n) {G : Space n → ℂ}
    (hev : G =ᶠ[𝓝 b] fun _ => (0 : ℂ)) :
    ordinaryGermAt b G = 0 := by
  classical
  dsimp [ordinaryGermAt]
  split_ifs with h
  · apply Subtype.ext
    exact Germ.coe_eq.mpr hev
  · rfl

private theorem fastLeaf_slotTerm_tail_coeff_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (r Q : ℕ) (charge : Bool) {O : Set (MixedCoefficientPoint S)}
    (hO : ∀ w ∈ κ.box, fastCoefficientPoint (fastChartData A) w ∈ O)
    (s : (MixedCoefficientPoint S → ℂ) × FastSlotPowers) (hc : AnalyticOnNhd ℂ s.1 O)
    (hs : Q ≤ s.2.ratio) (e : Space m)
    (hβ : ∀ β : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)).count → ℕ,
      (fastBasePres g (fastChartData A) (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)).Matches m le_rfl e β →
        β (fastPoleRatio g (fastExtension D)).inverseSlot < Q) :
    ((fastBasePres g (fastChartData A) (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)).flagEvaluation
        (fun y => fastSlotTerm g (fastExtension D) charge s
          (y, fastCoefficientPoint (fastChartData A) y.2))).coeff
      (exponentOfCoordinates m e) = 0 := by
  classical
  set E := fastExtension D
  set Y := fastChartData A
  set P := fastBasePres g Y (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)
  obtain ⟨hboxo, hbbox, hboxdom, _⟩ := fastBox_props (b := b) g κ
  set U : Set ((Fin P.count → ℂ) × ComplexSpace n) :=
    Metric.ball (0 : Fin P.count → ℂ) κ.slot ×ˢ κ.box
  have hUo : IsOpen U := Metric.isOpen_ball.prod hboxo
  have hθ : ∀ y ∈ U,
      1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t ≠ 0 ∧
      1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t ≠ 0 := by
    intro y hy
    have hz : ∀ t, ‖y.1 t‖ < 2 * κ.slot := fun t =>
      lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm y.1 t) (by simpa using hy.1))
        (by linarith [κ.slot_pos])
    exact ⟨fast_one_add_theta_ne g κ 0 y.1 hz, fast_one_add_theta_ne g κ 1 y.1 hz⟩
  let val : (Fin P.count → ℂ) × ComplexSpace n → ℂ :=
    fun y => fastSlotTerm g E charge s (y, fastCoefficientPoint Y y.2)
  let fac : (Fin P.count → ℂ) × ComplexSpace n → ℂ :=
    fun y => fastSlotTerm g E charge (s.1, { s.2 with ratio := 0 }) (y, fastCoefficientPoint Y y.2) *
      fastLeaf_invRatioUnit g E y ^ s.2.ratio
  have hval_an : AnalyticOnNhd ℂ val U := by
    intro y hy
    exact fastSlotTerm_analyticOnNhd g charge s hc y
      ⟨hboxdom hy.2, hO y.2 hy.2, (hθ y hy).1, (hθ y hy).2⟩
  have hfac_an : AnalyticOnNhd ℂ fac U := by
    intro y hy
    have h1 : AnalyticAt ℂ
        (fun z => fastSlotTerm g E charge (s.1, { s.2 with ratio := 0 })
          (z, fastCoefficientPoint Y z.2)) y :=
      fastSlotTerm_analyticOnNhd g charge (s.1, { s.2 with ratio := 0 }) hc y
        ⟨hboxdom hy.2, hO y.2 hy.2, (hθ y hy).1, (hθ y hy).2⟩
    have h2 : AnalyticAt ℂ (fun z => fastLeaf_invRatioUnit g E z ^ s.2.ratio) y :=
      (fastLeaf_invRatioUnit_analyticAt g Y (hboxdom hy.2) (hθ y hy).2).pow _
    exact h1.mul h2
  have hfac_eq : ∀ z ∈ U, val z = z.1 (fastPoleRatio g E).inverseSlot ^ s.2.ratio * fac z := by
    intro z _
    exact fastLeaf_slotTerm_factor_eq g E charge s (z, fastCoefficientPoint Y z.2)
  have hSmall : P.SmallAnalytic val := ⟨κ.slot, κ.box, κ.slot_pos, hboxo, hbbox, hval_an⟩
  rw [FlagPresentation.flagEvaluation_coeff P hSmall (hboxdom hbbox) e]
  apply fastLeaf_ordinaryGermAt_zero_of_eventually
  have hev_box : ∀ᶠ t in 𝓝 b, complexify t ∈ κ.box :=
    (complexify_analyticAt b).continuousAt.eventually_mem (hboxo.mem_nhds hbbox)
  filter_upwards [hev_box] with t ht
  apply finsum_eq_zero_of_forall_eq_zero
  intro β
  split_ifs with hm
  · have hyU : ((0 : Fin P.count → ℂ), complexify t) ∈ U :=
      ⟨Metric.mem_ball_self κ.slot_pos, ht⟩
    have hβ_lt : β (fastPoleRatio g E).inverseSlot < s.2.ratio :=
      lt_of_lt_of_le (hβ β hm) hs
    have hcoeff0 : smallTaylorCoeff val (0, complexify t) β = 0 :=
      fastFinal_smallTaylorCoeff_factor_zero hUo hval_an hfac_an hyU
        (fastPoleRatio g E).inverseSlot s.2.ratio hfac_eq rfl β hβ_lt
    rw [hcoeff0, zero_mul]
  · rfl

private theorem fastLeaf_fastSlotStep_ratio (om χ : ℝ) (charge : Bool)
    (d : (ℂ × ℂ) × MixedCoefficientPoint S)
    (s s' : (MixedCoefficientPoint S → ℂ) × FastSlotPowers)
    (hs' : s' ∈ fastSlotStep om χ charge d s) :
    s'.2.ratio = s.2.ratio := by
  simp only [fastSlotStep, List.mem_cons, List.not_mem_nil, or_false] at hs'
  rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem fastLeaf_termListJet_ratio (om χ : ℝ) (charge : Bool)
    (s : (MixedCoefficientPoint S → ℂ) × FastSlotPowers) (w : List (Fin a)) :
    ∀ s' ∈ termListJet C (fastSlotStep om χ charge) w [s], s'.2.ratio = s.2.ratio := by
  induction w with
  | nil =>
      intro s' hs'
      simp only [termListJet, List.mem_singleton] at hs'
      rw [hs']
  | cons j w ih =>
      intro s' hs'
      simp only [termListJet, List.mem_flatMap] at hs'
      obtain ⟨s₀, hs₀, hs'⟩ := hs'
      rw [fastLeaf_fastSlotStep_ratio _ _ _ _ _ _ hs', ih s₀ hs₀]

private theorem fastLeaf_list_sum_coeff_eq_zero {T : Type*} {R : Type*} [Ring R] {m : ℕ}
    (L : List T) (F : T → Hilbert16.Retest.CoefficientArray m R)
    (ν : Hilbert16.Retest.FlagExponent m)
    (hF : ∀ x ∈ L, (F x).coeff ν = 0) :
    (L.map F).sum.coeff ν = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, Hilbert16.Retest.CoefficientArray.coeff_add,
        Pi.add_apply, hF a List.mem_cons_self, zero_add]
      exact ih (fun x hx => hF x (List.mem_cons_of_mem _ hx))

private theorem fastLeaf_tail_block_zero (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) (r Q : ℕ) (sign : Bool) (t : MixedFastRecipeIndex)
    (htr : t.1 = r) (htQ : Q ≤ t.2.2.2) (e : Space m)
    (hβ : ∀ β : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)).count → ℕ,
      (fastBasePres g (fastChartData A) (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)).Matches m le_rfl e β →
        β (fastPoleRatio g (fastExtension D)).inverseSlot < Q) :
    ∑ q ∈ Finset.range (11 ^ word.length),
      (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign
        (11 ^ word.length * mixedFastRecipeNumbering t + q)).coeff
        (exponentOfCoordinates m e) = 0 := by
  classical
  set E := fastExtension D
  set Y := fastChartData A
  set om : ℝ := (fastOmega S : ℝ)
  set P := fastBasePres g Y (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)
  set O := {x : MixedCoefficientPoint S | ‖fastAmplitudes x‖ < 2 * κ.amplitude ∧ ‖x.2.2.1‖ < 2 * κ.state ∧
      ‖x.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter}
  have hO : IsOpen O := isOpen_fastCoefficientRoom κ
  obtain ⟨hboxo, hbbox, hboxdom, hboxO⟩ := fastBox_props (b := b) g κ
  have hbO : fastCoefficientPoint Y (fun j => (b j : ℂ)) ∈ O := hboxO _ hbbox
  obtain ⟨hφ, hφb, hφa⟩ := mixedBoundedPoint_props A hO hbO
  set c := fastTerminalCoefficient S t.1 t.2.1 t.2.2.1 t.2.2.2
  have hc : AnalyticOnNhd ℂ c O := fastTerminalCoefficient_analyticOnNhd κ _ _ _ _
  obtain ⟨hcoef0, hmon0⟩ := mixedFastRecipe_at_numbering C t sign
  have hcoef : ∀ (xb : Space a) (oL oW : ℝ), mixedKernelPoint C xb ∈ O →
      (mixedFastRecipe C).coefficient sign (mixedFastRecipeNumbering t) xb oL oW = c (mixedKernelPoint C xb) := by
    intro xb oL oW _
    rw [hcoef0]
  have hslope : ((mixedFastRecipe C).monomial sign (mixedFastRecipeNumbering t)).slope = 0 := by
    rw [hmon0]
    rfl
  have hL : IsUnit (formalClock D (A.clockExpression 0)) :=
    (primary_formalClock_unit A 0 (g.primary_eq 0)).1
  have hW : IsUnit (formalClock D (A.clockExpression 1)) :=
    (primary_formalClock_unit A 1 (g.primary_eq 1)).1
  have hrecipe := recipeJet_terms_eq_classEval A (mixedFastRecipe C) sign (mixedFastRecipeNumbering t) hO c hc
    hcoef hslope hL hW hφ hφb hφa word
  have hθ : ∀ y ∈ Metric.ball (0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ) κ.slot ×ˢ κ.box,
      1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t ≠ 0 ∧
      1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t ≠ 0 := by
    intro y hy
    have hz : ∀ t, ‖y.1 t‖ < 2 * κ.slot := fun t =>
      lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm y.1 t) (by simpa using hy.1))
        (by linarith [κ.slot_pos])
    exact ⟨fast_one_add_theta_ne g κ 0 y.1 hz, fast_one_add_theta_ne g κ 1 y.1 hz⟩
  have hblock :
      ∑ q ∈ Finset.range (11 ^ word.length),
        mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign
          (11 ^ word.length * mixedFastRecipeNumbering t + q) =
        P.flagEvaluation (fun y => actionJet C (fastShiftAction g om r)
          (fastSlotTerm g E (decide (r ≠ 0)) (c, fastRecipeSlotPowers S t))
          word (y, fastCoefficientPoint Y y.2)) := by
    rw [hrecipe]
    symm
    by_cases hzero : c = fun _ => 0
    · have hadm : FastSlotAdmissible O 0 (c, fastRecipeSlotPowers S t) :=
        ⟨hc, Or.inr fun pt _ => by rw [hzero]⟩
      rw [fastSlotTerm_jet_flagEvaluation h g r (decide (r ≠ 0)) (fun hr => of_decide_eq_true hr) hO hbO
        κ.slot_pos hboxo hbbox hboxdom hboxO hθ hφ hφb hφa 0 _ hadm word]
      simp only [hzero]
      rw [clockClassEval_jet_zero A _ hO hφ hφb hφa, clockClassEval_jet_zero A _ hO hφ hφb hφa]
    · obtain ⟨hτ, hℓ⟩ := fastTerminalCoefficient_charge_multiple h t.1 t.2.1 t.2.2.1 t.2.2.2 hzero
      set N := ⌊(t.2.1 : ℝ) / (fastOmega S : ℝ)⌋₊
      have hadm : FastSlotAdmissible O N (c, fastRecipeSlotPowers S t) := by
        refine ⟨hc, Or.inl ?_⟩
        show N - t.2.2.1 + t.2.2.1 = N
        omega
      rw [fastSlotTerm_jet_flagEvaluation h g r (decide (r ≠ 0)) (fun hr => of_decide_eq_true hr) hO hbO
        κ.slot_pos hboxo hbbox hboxdom hboxO hθ hφ hφb hφa N _ hadm word]
      have hρ : ((om * (N : ℝ), if decide (r ≠ 0) = true then (r : ℝ) else 0) : ℝ × ℝ) =
          (((mixedFastRecipe C).monomial sign (mixedFastRecipeNumbering t)).rate 0,
            ((mixedFastRecipe C).monomial sign (mixedFastRecipeNumbering t)).rate 1) := by
        rw [hmon0]
        simp only [mixedFastRecipeMonomial, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine Prod.ext ?_ ?_
        · exact hτ.symm
        · simp only [← htr]
          by_cases h0 : t.1 = 0 <;> simp [h0]
      have hcl : fastSlotPowersClass (fastRecipeSlotPowers S t) =
          mixedMonomialClass ((mixedFastRecipe C).monomial sign (mixedFastRecipeNumbering t)) := by
        rw [hmon0]
        simp [fastSlotPowersClass, fastRecipeSlotPowers, mixedMonomialClass, mixedFastRecipeMonomial]
      rw [hρ, hcl]
  rw [← Hilbert16.Retest.CoefficientArray.coeff_sum, hblock]
  have hex_adm : ∃ N, FastSlotAdmissible O N (c, fastRecipeSlotPowers S t) := by
    by_cases hzero : c = fun _ => 0
    · exact ⟨0, hc, Or.inr fun pt _ => by rw [hzero]⟩
    · obtain ⟨_, hℓ⟩ := fastTerminalCoefficient_charge_multiple h t.1 t.2.1 t.2.2.1 t.2.2.2 hzero
      refine ⟨⌊(t.2.1 : ℝ) / (fastOmega S : ℝ)⌋₊, hc, Or.inl ?_⟩
      show ⌊(t.2.1 : ℝ) / (fastOmega S : ℝ)⌋₊ - t.2.2.1 + t.2.2.1 = ⌊(t.2.1 : ℝ) / (fastOmega S : ℝ)⌋₊
      omega
  obtain ⟨N, hadm⟩ := hex_adm
  obtain ⟨hadm_jet, hjet⟩ := fastSlot_actionJet_eq g E om r (decide (r ≠ 0)) hO N (c, fastRecipeSlotPowers S t) hadm word
  set Lw := termListJet C (fastSlotStep om (fastChargeWeight r) (decide (r ≠ 0))) word [(c, fastRecipeSlotPowers S t)]
  have hball : ∀ y ∈ Metric.ball (0 : Fin P.count → ℂ) κ.slot ×ˢ κ.box,
      (y, fastCoefficientPoint Y y.2) ∈ fastRuleSet g E O :=
    fun y hy => ⟨hboxO y.2 hy.2, (hθ y hy).1, (hθ y hy).2⟩
  have h1 : P.flagEvaluation (fun y => actionJet C (fastShiftAction g om r)
      (fastSlotTerm g E (decide (r ≠ 0)) (c, fastRecipeSlotPowers S t)) word (y, fastCoefficientPoint Y y.2)) =
      P.flagEvaluation (fun y => (Lw.map fun s' =>
        fastSlotTerm g E (decide (r ≠ 0)) s' (y, fastCoefficientPoint Y y.2)).sum) :=
    flagEvaluation_congr_ball P κ.slot_pos hboxo hbbox fun y hy => hjet _ (hball y hy)
  have hanalytic : ∀ s' ∈ Lw, AnalyticOnNhd ℂ
      (fun y => fastSlotTerm g E (decide (r ≠ 0)) s' (y, fastCoefficientPoint Y y.2))
      (Metric.ball 0 κ.slot ×ˢ κ.box) := by
    intro s' hs' y hy
    exact fastSlotTerm_analyticOnNhd g (decide (r ≠ 0)) s' (hadm_jet s' hs').1 y
      ⟨hboxdom hy.2, hboxO y.2 hy.2, (hθ y hy).1, (hθ y hy).2⟩
  rw [h1, flagEvaluation_list_sum P Lw _ κ.slot_pos hboxo hbbox hanalytic]
  apply fastLeaf_list_sum_coeff_eq_zero
  intro s' hs'
  have hratio : s'.2.ratio = t.2.2.2 :=
    fastLeaf_termListJet_ratio om (fastChargeWeight r) (decide (r ≠ 0)) (c, fastRecipeSlotPowers S t) word s' hs'
  have hs'Q : Q ≤ s'.2.ratio := by omega
  exact fastLeaf_slotTerm_tail_coeff_zero g Φ κ r Q (decide (r ≠ 0)) hboxO s' (hadm_jet s' hs').1 hs'Q e hβ

private theorem fastLeaf_jet_parent (R : MixedTerminalRecipe a) (word : List (Fin a))
    (sign : Bool) (q : ℕ) :
    ((mixedRecipeJet C.layout word R).monomial sign q).rate =
      (R.monomial sign (q / 11 ^ word.length)).rate ∧
    ((mixedRecipeJet C.layout word R).monomial sign q).slope =
      (R.monomial sign (q / 11 ^ word.length)).slope ∧
    (R.coefficient sign (q / 11 ^ word.length) = (fun _ _ _ => 0) →
      (mixedRecipeJet C.layout word R).coefficient sign q = fun _ _ _ => 0) := by
  induction word generalizing q with
  | nil =>
      simp [mixedRecipeJet]
  | cons j rest ih =>
      have hdiv : q / 11 / 11 ^ rest.length = q / 11 ^ (j :: rest).length := by
        rw [Nat.div_div_eq_div_mul, List.length_cons, pow_succ']
      obtain ⟨hrate, hslope, hcoef⟩ := ih (q / 11)
      rw [hdiv] at hrate hslope hcoef
      have hshift := fastLeaf_shift_fields
        ((mixedRecipeJet C.layout rest R).monomial sign (q / 11)) (q % 11)
      refine ⟨hshift.1.trans hrate, hshift.2.trans hslope, ?_⟩
      intro h0
      have hrest0 := hcoef h0
      funext xb oL oW
      dsimp [mixedRecipeJet, mixedRecipeDerivative]
      split_ifs with hmod <;> simp [hrest0]

private theorem fastLeaf_term_parent_of_ne_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (word : List (Fin a)) (g : MixedUnbalancedGeometry A 1) (sign : Bool) (q : ℕ)
    (e : Space m) (r : ℕ)
    (hr : (r : ℝ) = weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) e)
    (hne : (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign q).coeff
      (exponentOfCoordinates m e) ≠ 0) :
    ∃ t : MixedFastRecipeIndex,
      mixedFastRecipeNumbering t = q / 11 ^ word.length ∧ t.1 = r := by
  classical
  obtain ⟨hrate, hslope, hcoef⟩ := fastLeaf_jet_parent (C := C) (mixedFastRecipe C) word sign q
  have hex : ∃ t : MixedFastRecipeIndex, mixedFastRecipeNumbering t = q / 11 ^ word.length := by
    by_contra hno
    have h0 : (mixedFastRecipe C).coefficient sign (q / 11 ^ word.length) = fun _ _ _ => 0 := by
      funext xb oL oW
      unfold mixedFastRecipe
      dsimp
      rw [dif_neg hno]
    have hjet0 := hcoef h0
    have hterm0 : mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign q = 0 := by
      unfold mixedTerm mixedTermFunction
      rw [hjet0, fastLeaf_flagConstant_zero, zero_mul]
    exact hne (by rw [hterm0]; rfl)
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ht, ?_⟩
  have hmon := fastRecipe_monomial_at_number (C := C) t (q / 11 ^ word.length) ht sign
  have hs : ((mixedRecipeJet C.layout word (mixedFastRecipe C)).monomial sign q).slope = 0 := by
    rw [hslope, hmon]
    rfl
  have hr1 : ((mixedRecipeJet C.layout word (mixedFastRecipe C)).monomial sign q).rate 1 = (t.1 : ℝ) := by
    have h1 := congrFun hrate 1
    rw [h1, hmon]
    rfl
  have hcoord : fastLeafCoord (g.leadingNode 1) (exponentOfCoordinates m e) =
      ((mixedRecipeJet C.layout word (mixedFastRecipe C)).monomial sign q).rate 1 * g.leadingCoeff 1 :=
    fastLeaf_mixedTerm_support g _ sign q hs (Function.mem_support.mpr hne)
  rw [fastLeafCoord_ofCoordinates, hr1] at hcoord
  have hlc : g.leadingCoeff 1 ≠ 0 := (g.leading_pos 1).ne'
  have htr : (r : ℝ) = (t.1 : ℝ) := by
    rw [hr, fastLeaf_weightedCharge, hcoord, mul_div_assoc, div_self hlc, mul_one]
  exact_mod_cast htr.symm

open Classical in
/-- The selection of the terminal jet: at a natural charge `r` of `e`, the terms outside the selection have zero
coefficient at `e`. The damped hypothesis supplies finite support and the agreement of the final bins.
The charge part is `fastLeaf_term_natural`; the inverse-slope part is a grouped tail argument
(a term of inverse-slope degree at least the truncation degree has zero coefficient at `e`, by `κ.final_dominates`). -/
private theorem fastLeaf_selection (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (word : List (Fin a))
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (sign : Bool) (e : Space m) (r : ℕ) (hr : (r : ℝ) = weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) e) :
    (∑ᶠ q : ℕ, (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign q).coeff
        (exponentOfCoordinates m e)) =
      ∑ᶠ q : ℕ, if FastRecipeJetSelected r (fastGevreyDegree κ.gevrey
          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e)) word.length q then
        (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign q).coeff
          (exponentOfCoordinates m e)
      else 0 := by
  set Q := fastGevreyDegree κ.gevrey
    (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e)
  set n₀ := word.length
  set X : ℕ → ComplexOrdinaryGerm b := fun q =>
    (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign q).coeff
      (exponentOfCoordinates m e)
  have hsumm := fast_recipeJet_summable h g word sign
  have hZfin : {q | X q ≠ 0}.Finite := hsumm.2 _
  set Z := hZfin.toFinset
  have hLHS : (∑ᶠ q : ℕ, X q) = ∑ q ∈ Z, X q := by
    apply finsum_eq_sum_of_support_subset
    intro q hq
    exact hZfin.mem_toFinset.mpr hq
  have hRHS : (∑ᶠ q : ℕ, if FastRecipeJetSelected r Q n₀ q then X q else 0) =
      ∑ q ∈ Z.filter (fun q => FastRecipeJetSelected r Q n₀ q), X q := by
    rw [finsum_eq_sum_of_support_subset (s := Z.filter fun q => FastRecipeJetSelected r Q n₀ q)]
    · refine Finset.sum_congr rfl fun q hq => if_pos (Finset.mem_filter.mp hq).2
    · intro q hq
      rw [Function.mem_support] at hq
      by_cases hsel : FastRecipeJetSelected r Q n₀ q
      · rw [if_pos hsel] at hq
        exact Finset.mem_filter.mpr ⟨hZfin.mem_toFinset.mpr hq, hsel⟩
      · rw [if_neg hsel] at hq
        exact absurd rfl hq
  rw [hLHS, hRHS, ← Finset.sum_filter_add_sum_filter_not Z (fun q => FastRecipeJetSelected r Q n₀ q)]
  suffices htail0 : (∑ q ∈ Z.filter (fun q => ¬ FastRecipeJetSelected r Q n₀ q), X q) = 0 by
    rw [htail0, add_zero]
  let TailPred : ℕ → Prop := fun q =>
    ∃ t : MixedFastRecipeIndex, mixedFastRecipeNumbering t = q / 11 ^ n₀ ∧ t.1 = r ∧ Q ≤ t.2.2.2
  have hTail : ∀ q ∈ Z.filter (fun q => ¬ FastRecipeJetSelected r Q n₀ q), TailPred q := by
    intro q hq
    obtain ⟨hqZ, hnsel⟩ := Finset.mem_filter.mp hq
    have hne : X q ≠ 0 := hZfin.mem_toFinset.mp hqZ
    obtain ⟨t, ht1, ht2⟩ := fastLeaf_term_parent_of_ne_zero word g sign q e r hr hne
    refine ⟨t, ht1, ht2, ?_⟩
    by_contra hlt
    exact hnsel ⟨t, ht1, ht2, Nat.lt_of_not_ge hlt⟩
  let tTail : ℕ → MixedFastRecipeIndex := fun q =>
    if hq : TailPred q then hq.choose else (0, 0, 0, 0)
  have htTail : ∀ q, TailPred q →
      mixedFastRecipeNumbering (tTail q) = q / 11 ^ n₀ ∧ (tTail q).1 = r ∧ Q ≤ (tTail q).2.2.2 := by
    intro q hq
    simp only [tTail, dif_pos hq]
    exact hq.choose_spec
  set T := (Z.filter (fun q => ¬ FastRecipeJetSelected r Q n₀ q)).image tTail
  have hpow : 0 < 11 ^ n₀ := by positivity
  have hdivk : ∀ N k, k < 11 ^ n₀ → (11 ^ n₀ * N + k) / 11 ^ n₀ = N := by
    intro N k hk
    rw [Nat.mul_add_div hpow, Nat.div_eq_of_lt hk, add_zero]
  set φ : MixedFastRecipeIndex × ℕ → ℕ := fun x => 11 ^ n₀ * mixedFastRecipeNumbering x.1 + x.2
  have hφinj : Set.InjOn φ ↑(T ×ˢ Finset.range (11 ^ n₀)) := by
    intro x hx y hy hxy
    have hx2 : x.2 < 11 ^ n₀ := Finset.mem_range.mp (Finset.mem_product.mp hx).2
    have hy2 : y.2 < 11 ^ n₀ := Finset.mem_range.mp (Finset.mem_product.mp hy).2
    have h1 : mixedFastRecipeNumbering x.1 = mixedFastRecipeNumbering y.1 := by
      have := congrArg (· / 11 ^ n₀) hxy
      simpa [φ, hdivk _ _ hx2, hdivk _ _ hy2] using this
    have h2 : x.2 = y.2 := by
      have : φ x = φ y := hxy
      simp only [φ, h1] at this
      omega
    exact Prod.ext (mixedFastRecipeNumbering_injective h1) h2
  have hsub_sum :
      (∑ q ∈ Z.filter (fun q => ¬ FastRecipeJetSelected r Q n₀ q), X q) =
        ∑ q ∈ (T ×ˢ Finset.range (11 ^ n₀)).image φ, X q := by
    apply Finset.sum_subset
    · intro q hq
      have htp := hTail q hq
      refine Finset.mem_image.mpr ⟨(tTail q, q % 11 ^ n₀), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
      · exact Finset.mem_range.mpr (Nat.mod_lt _ hpow)
      · show 11 ^ n₀ * mixedFastRecipeNumbering (tTail q) + q % 11 ^ n₀ = q
        rw [(htTail q htp).1]
        exact Nat.div_add_mod q (11 ^ n₀)
    · intro q hq hqn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hxT, hxk⟩ := Finset.mem_product.mp hx
      have hk' : x.2 < 11 ^ n₀ := Finset.mem_range.mp hxk
      obtain ⟨q', hq', hq'eq⟩ := Finset.mem_image.mp hxT
      have htp' := htTail q' (hTail q' hq')
      have hnsel : ¬ FastRecipeJetSelected r Q n₀ (φ x) := by
        rintro ⟨t', ht'1, _, ht'3⟩
        have hdiv_eq : mixedFastRecipeNumbering t' = mixedFastRecipeNumbering x.1 := by
          simpa [φ, hdivk _ _ hk'] using ht'1
        have ht'eq : t' = x.1 := mixedFastRecipeNumbering_injective hdiv_eq
        have hxQ : Q ≤ x.1.2.2.2 := by
          rw [← hq'eq]
          exact htp'.2.2
        rw [ht'eq] at ht'3
        omega
      by_contra hne
      exact hqn (Finset.mem_filter.mpr ⟨hZfin.mem_toFinset.mpr hne, hnsel⟩)
  rw [hsub_sum, Finset.sum_image hφinj,
    show (∑ x ∈ T ×ˢ Finset.range (11 ^ n₀), X (φ x)) =
      ∑ x ∈ T ×ˢ Finset.range (11 ^ n₀), X (11 ^ n₀ * mixedFastRecipeNumbering x.1 + x.2) from rfl,
    Finset.sum_product' (f := fun t k => X (11 ^ n₀ * mixedFastRecipeNumbering t + k))]
  apply Finset.sum_eq_zero
  intro t htT
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp htT
  have htp' := htTail q' (hTail q' hq')
  exact fastLeaf_tail_block_zero h g Φ κ word r Q sign (tTail q') htp'.2.1 htp'.2.2 e
    (fun β hβ => fastTerminal_matchedDegree_lt_finalBin g Φ κ (r : ℝ) (Nat.cast_nonneg r) e β hβ)

/-- A presentation whose value vanishes identically extracts to zero. -/
private theorem fastLeaf_extract_zero_of_value {E : FlagChartExtension D}
    (P : FlagPresentation E) (hP : P.value = fun _ => 0) (e : Space m) (t : ComplexSpace n) :
    P.extract m le_rfl e (Fin.append t (0 : ComplexSpace k)) = 0 := by
  classical
  unfold FlagPresentation.extract
  rw [hP]
  simp [smallTaylorCoeff]

open Classical in
/-- The extraction of a presentation with a new room and value at zero small arguments is the Taylor sum of the new
value, with the factors and the matching of the original presentation. -/
private theorem fastLeaf_extract_withRoom {E : FlagChartExtension D} (P : FlagPresentation E)
    (room : Set ((Fin P.count → ℂ) × ComplexSpace n)) (hroom : IsOpen room)
    (f : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hf : AnalyticOnNhd ℂ f room) (e : Space m)
    (t : Space n) :
    (P.withRoomValue room hroom f hf).extract m le_rfl e (Fin.append (complexify t) (0 : ComplexSpace k)) =
      ∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl e β then
        smallTaylorCoeff f (0, complexify t) β * ∏ s, P.factor s (complexify t) ^ β s else 0 := by
  rw [fastTerminal_extract_at_freeZero (P.withRoomValue room hroom f hf) (fastTerminal_allEarly _)]
  rfl

/- Proof sketch. Source `08-mixed.tex:1138–1183,1366–1408`; `07-regular.tex:478–509`. `R := mixedRecipeJet C.layout word
(mixedFastRecipe C)`, `r := weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) e`, `q_e := fastFinalBin …`,
`Q_e := fastGevreyDegree κ.gevrey q_e`, `P` the final-bin presentation, `V := fastValue … word … r true q_e`.
(0) Keep the reduction already in the file: `LHS = ∑ᶠ q, (mixedTerm R A sign q).coeff e`.
(1) Charge. A term of `W`-rate `ρ₁` has flag exponents with coordinate `ρ₁ a_i` at the dominant leading node
(`formalDecayRate W ρ₁` carries `ρ₁ • clockRow 1`; `formalScale l` and `formalDecayRate L` have coordinate `0` there:
`leading_before`, `F` upper triangular). So both sides vanish unless `r` is a natural number (off the natural charges the
value is `0`), and only terms of `W`-rate `r` count.
(2) `flagEvaluation_coeff` (OneRateLayers/Pending/FlagEvaluationCoeff.lean:939): the RHS germ is `(P.flagEvaluation V).coeff e`
(`SmallAnalytic V` from `fastValue_analytic_wide`: the true wide room contains `(0, w)` for `w` near `b`; `P.flagEvaluation`
only reads the exponents and factors, which `withRoomValue` keeps).
(3) `fastValue_true_flagEvaluation_coeff` (FastRecipeSeries.lean): `(P.flagEvaluation V).coeff e =
∑ᶠ q, if FastRecipeJetSelected r Q_e |word| q then (mixedTerm R A sign q).coeff e else 0`.
(4) Selection: the selected terms are those of `W`-rate `r` whose recipe index has inverse-slope degree `< Q_e`. A term of
`W`-rate `r` and inverse-slope degree `i ≥ Q_e` has coefficient `0` at `e`: its monomial array is
`h^i`-divisible (the flag evaluation of its slot form is a multiple of the inverse slot's array to the power `i`), while every
multi-index matching `e` has inverse-slot degree `< Q_e` (`κ.final_dominates`, `fastFinalBin`). So both finsums agree.
Status: `fastValue_true_flagEvaluation_coeff` (FastRecipeSeries.lean) is proved; `fast_flagEvaluation` (FastFlagEvaluation.lean)
and `flagEvaluation_coeff` (OneRateLayers/Pending/FlagEvaluationCoeff.lean) are imported. The proof body does step (0).
-/
/-- The terminal coefficient germs are those of the terminal extraction of the label's bin. Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem fastPreChart_leaf (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (word : List (Fin a)) (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) :
    ∀ (sign : Bool) (e : Space m),
      (mixedTerminalArray (fun (x : MixedRegime) => mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign).coeff
          (exponentOfCoordinates m e) =
        ordinaryGermAt b fun (t : Space n) =>
          if hν :
              0 ≤ weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) e then
            ((fastBasePres g (fastChartData A) (fastOmega_pos S)
                      (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) e)
                      hν).withRoomValue
                  (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                    (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) e) true
                    (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))
                  (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                    (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) e) true
                    (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))
                  (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey
                    (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) e) true
                    (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))
                  (AnalyticOnNhd.mono
                    (fastValue_analytic_wide g Φ κ word
                      (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) e) true
                      (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))
                    (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                      (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) e) true
                      (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e)))).extract
              m le_rfl e (Fin.append (complexify t) (0))
          else 0 := by
  intro sign e
  classical
  obtain ⟨delta, hd, hs⟩ := fastRecipe_index_supported h C
  have hsum : FlagFamilySummable
      (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign) :=
    fastRecipeJet_summable_of_envelopes C delta A word
      (fun lcut _ wcut _ => fastFormalFamily_summable h delta hd (mixedRegime A)
        (fastTerminal_regime_order_gt g) A rfl lcut wcut)
      (fastRecipeJet_envelope C delta hs A word) sign
  change (flagSum (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign)).coeff
    (exponentOfCoordinates m e) = _
  rw [fastTerminal_flagSum_coeff _ hsum]
  by_cases hN : ∃ j : ℕ, (j : ℝ) = weightedCharge (g.leadingNode 1) (g.leadingCoeff 1) e
  · obtain ⟨r, hr⟩ := hN
    have hflag := fastValue_true_flagEvaluation_coeff h g Φ κ word r
      (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e) sign e
    rw [fastLeaf_selection h word g Φ κ sign e r hr, ← hr, ← hflag,
      FlagPresentation.flagEvaluation_coeff _ (fastLeaf_smallAnalytic word g Φ κ r _)
        ((fastBox_props (b := b) g κ).2.2.1 (fastBox_props (b := b) g κ).2.1) e] 
    congr 1
    funext t
    rw [dif_pos (Nat.cast_nonneg (α := ℝ) r)]
    exact (fastLeaf_extract_withRoom _ _ _ _ _ e t).symm
  · have hLHS : (∑ᶠ p : ℕ, (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign p).coeff
        (exponentOfCoordinates m e)) = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero
      intro p
      by_contra hne
      obtain ⟨j, hj⟩ := fastLeaf_term_natural word g sign p e hne
      have hlc : g.leadingCoeff 1 ≠ 0 := (g.leading_pos 1).ne'
      apply hN
      refine ⟨j, ?_⟩
      rw [fastLeaf_weightedCharge, hj, mul_div_assoc, div_self hlc, mul_one]
    rw [hLHS]
    symm
    rw [← fastLeaf_ordinaryGermAt_zero b]
    congr 1
    funext t
    split_ifs with hν
    · refine fastLeaf_extract_zero_of_value _ ?_ e _
      exact fastLeaf_value_zero g Φ κ word _ hN _
    · rfl

end Hilbert16.MixedLayers

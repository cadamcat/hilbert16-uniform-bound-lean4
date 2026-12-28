import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.SmallRecipeSummable
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallBasic
import Hilbert16.MixedLayers.Weighted.Pending.SmallFlagEvaluation
import Hilbert16.MixedLayers.Weighted.Pending.SmallRecipeSeries
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallTerminalLeaf.Charge
import Hilbert16.MixedLayers.Weighted.Pending.SmallTerminalLeaf.Indices
import Hilbert16.MixedLayers.Weighted.Pending.SmallTerminalLeaf.Support
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotForm
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoeff
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.DerivativeSupport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallTerminal_flagFirstIndex_lt {r : ℕ} {ν : Space r}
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

private theorem smallTerminal_allEarly {E : FlagChartExtension D} (P : FlagPresentation E) :
    ∀ s, P.Early m s := by
  intro s
  change flagFirstIndex (P.exponent s) < m
  exact smallTerminal_flagFirstIndex_lt (P.exponent_positive s)

private theorem smallTerminal_pointAt {E : FlagChartExtension D} (P : FlagPresentation E)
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

private theorem smallTerminal_shifted {E : FlagChartExtension D} (P : FlagPresentation E)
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
private theorem smallTerminal_extract_at_freeZero {E : FlagChartExtension D} (P : FlagPresentation E)
    (hP : ∀ s, P.Early m s) (α : Space m) (t : ComplexSpace n) :
    P.extract m le_rfl α (Fin.append t (0 : ComplexSpace k)) =
      ∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl α β then
        smallTaylorCoeff P.value (0, t) β * ∏ s, P.factor s t ^ β s else 0 := by
  simp [FlagPresentation.extract, smallTerminal_pointAt P hP t,
    smallTerminal_shifted P (t := t)]

private theorem smallTerminal_inverseDegree_lt_finalBin
    {A : PrimitiveFlagMap (.mixed S C) D} {G : MixedTreeCoefficients S}
    (g : MixedUnbalancedGeometry A 0)
    (κ : MixedSmallConstants g G) (e : Space m)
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
  have hscaled : 2 * κ.finalConstant * N ≤ κ.gevrey * (2 : ℝ) ^ p := by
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

private theorem smallTerminal_matchedDegree_lt_finalBin
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G)
    (ν : ℝ) (hν : 0 ≤ ν) (hνS : ν ∈ smallChargeSet S) (e : Space m)
    (β : Fin (smallBasePres g (fastChartData A) ν hν).count → ℕ)
    (hβ : (smallBasePres g (fastChartData A) ν hν).Matches m le_rfl e β) :
    β (fastPoleRatio g (fastExtension D)).inverseSlot <
      fastGevreyDegree κ.gevrey
        (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e) := by
  apply smallTerminal_inverseDegree_lt_finalBin g κ e β
  exact κ.final_dominates ν hν m le_rfl e β hνS
    (Nat.succ_le_of_lt g.retirementNode.isLt) hβ

/-- The coefficient of a summable flag sum at an exponent is the finite sum of the coefficients of the members. -/
private theorem smallTerminal_flagSum_coeff {R : Type*} [Ring R] {m : ℕ}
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

/-- The charges of the tree terms are nonnegative (the main cost of every tree is nonnegative). -/
private theorem smallTerminal_treeCharge_nonneg {G : MixedTreeCoefficients S} (I : MixedSmallInputs G)
    {ν : ℝ} (h : ν ∈ mixedTreeChargeSet S 0) : 0 ≤ ν := by
  rcases h with ⟨T, hT⟩
  rcases Finset.mem_image.mp hT with ⟨j, -, hEq⟩
  have hmain := I.costs.main_nonnegative T j
  rw [hEq] at hmain
  exact hmain

/-- A term of the small-damping selection carries a nonnegative charge. -/
private theorem smallTerminal_selected_nonneg {G : MixedTreeCoefficients S} (I : MixedSmallInputs G)
    {ν : ℝ} {Q len q : ℕ} (h : SmallRecipeJetSelected S ν Q len q) : 0 ≤ ν := by
  obtain ⟨i, -, hsel⟩ := h
  rcases i with _ | ⟨⟨ν', hν'⟩, B, l, e⟩
  · have h0 : ν = 0 := hsel
    exact le_of_eq h0.symm
  · have h1 : (ν' : ℝ) = ν := hsel.1
    rw [← h1]
    exact smallTerminal_treeCharge_nonneg I hν'

/-- The zero germ of the zero function. -/
private theorem smallTerminal_ordinaryGermAt_zero :
    ordinaryGermAt b (fun _ : Space n => (0 : ℂ)) = 0 := by
  classical
  dsimp [ordinaryGermAt]
  split_ifs with h
  · apply Subtype.ext
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
  · rfl

/-- The ordinary point lies in the ordinary domain of the small-damping charts. -/
private theorem smallTerminal_complexify_mem {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G) :
    complexify b ∈ (fastChartData A).ordinaryDomain :=
  (smallBox_props g κ).2.2.1 (smallBox_props g κ).2.1

/-- A function analytic on a neighbourhood of the complexified base point with zero small arguments is small-analytic. -/
private theorem smallTerminal_sa_of_nhds {E : FlagChartExtension D} (P : FlagPresentation E)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : ∀ᶠ z in nhds ((0 : Fin P.count → ℂ), complexify b), AnalyticAt ℂ f z) :
    P.SmallAnalytic f := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hf
  refine ⟨ε, Metric.ball (complexify b) ε, hε, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
  intro z hz
  apply hball
  rw [Prod.dist_eq]
  exact max_lt (Metric.mem_ball.mp hz.1) (Metric.mem_ball.mp hz.2)

/-- The real part of a difference of three complex numbers of norm at most `B` is at least `-3 B`. -/
private theorem smallTerminal_re_lower (x y w : ℂ) (B : ℝ) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hw : ‖w‖ ≤ B) :
    -3 * B ≤ (x - y - w).re := by
  have h1 : ‖x - y - w‖ ≤ 3 * B := by
    have h2 := norm_sub_le (x - y) w
    have h3 := norm_sub_le x y
    linarith
  have h4 := abs_le.mp ((Complex.abs_re_le_norm _).trans h1)
  linarith [h4.1]

/-- The value of a small-damping presentation is analytic on a product of a ball of small arguments with a
neighbourhood of the base point: the base point lies in the wide room, which is open. -/
private theorem smallTerminal_smallAnalytic {A : PrimitiveFlagMap (.mixed S C) D} (word : List (Fin a))
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) :
    (smallBasePres g (fastChartData A) ν hν).SmallAnalytic
      (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p) := by
  obtain ⟨-, hbbox, hboxdom, hboxC⟩ := smallBox_props g κ
  have hother : otherMixedClock (0 : Fin 2) = 1 := by decide
  have hc : 0 < g.leadingCoeff 0 / g.leadingCoeff 1 := by
    by_contra h
    push_neg at h
    nlinarith [Real.exp_pos (-3 * κ.backgroundBound), κ.cutoff_small, κ.cutoff_pos]
  have hrU : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (complexify b)‖ := by
    unfold MixedUnbalancedGeometry.ratioUnit
    rw [hother, norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_of_nonneg hc.le]
    have hre := smallTerminal_re_lower _ _ _ _ (κ.box_background _ hbbox (g.leadingNode 0))
      (κ.box_background _ hbbox (g.leadingNode 1)) (κ.box_background _ hbbox g.ratioNode)
    have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) hc.le
    linarith [κ.cutoff_small, κ.cutoff_pos]
  have hne : g.ratioUnit (fastExtension D) (complexify b) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hrU
    linarith [κ.cutoff_pos]
  have hmem : ((0 : Fin (Fintype.card (FastSlotIndex g)) → ℂ), complexify b) ∈
      smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
    refine ⟨hboxdom hbbox, hboxC _ hbbox, ?_, ?_, ?_, ?_, hrU⟩
    · intro t
      dsimp only
      rw [Pi.zero_apply, norm_zero]
      linarith [κ.slot_pos]
    · dsimp only
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
      exact hne
    · dsimp only
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      exact one_ne_zero
    · intro h
      cases h
  have hwide := smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p
  have hv := smallValue_analytic_wide G g I κ word ν true p
  exact smallTerminal_sa_of_nhds _ (Filter.eventually_of_mem (hwide.mem_nhds hmem) fun z hz => hv z hz)

open Classical in
/-- The complete coefficient sum of a separated word jet equals the sum carried by the
terminal presentation. The equality allows cancellation within each derivative block.
Source: `08-mixed.tex:691–705,737–768,1138–1183,1366–1408`. -/
private theorem smallTerminal_selection {A : PrimitiveFlagMap (.mixed S C) D} (word : List (Fin a))
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (sign : Bool) (e : Space m) :
    (∑ᶠ q : ℕ, (mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign q).coeff
      (exponentOfCoordinates m e)) =
    ∑ᶠ q : ℕ, if SmallRecipeJetSelected S (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e)
        (fastGevreyDegree κ.gevrey (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))
        word.length q then
      (mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign q).coeff
        (exponentOfCoordinates m e) else 0 := by
  classical
  let R := mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)
  let ν := weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e
  let Q := fastGevreyDegree κ.gevrey
    (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e)
  let B := 11 ^ word.length
  let X : ℕ → ComplexOrdinaryGerm b := fun q => (mixedTerm R A sign q).coeff (exponentOfCoordinates m e)
  let sel : ℕ → Prop := fun p => ∃ i : MixedSeparatedIndex S 0,
    mixedSeparatedNumbering S 0 i = p ∧
      match i with
      | none => ν = 0
      | some ⟨ν', B', l, e'⟩ => (ν' : ℝ) = ν ∧ l < mixedSmallClusterBound S ν ∧
          0 ≤ e' + (mixedSmallInverseShift S ν : ℤ) ∧
          (e' + (mixedSmallInverseShift S ν : ℤ)).toNat ≤ Q ∧
          ∃ m', B' = mixedSmallSlopeIndex S ν m'
  change (∑ᶠ q, X q) = ∑ᶠ q, if sel (q / B) then X q else 0
  have hB : 0 < B := by dsimp [B]; positivity
  have hdiv : ∀ p r, r ∈ Finset.range B → (B * p + r) / 11 ^ word.length = p := by
    intro p r hr
    rw [show 11 ^ word.length = B from rfl, Nat.mul_add_div hB,
      Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero]
  have hsum := mixedSmall_recipe_summable C (mixedRegime A) (small_regime_order_lt g) A rfl word sign
  apply SmallTerminalLeaf.finsum_group_select X B hB (hsum.2 _) sel
  intro p hnot
  have of_zero (hz : ∀ xb oL oW, (mixedSeparatedRecipe C 0).coefficient sign p xb oL oW = 0) :
      ∑ r ∈ Finset.range B, X (B * p + r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hz' : ∀ xb oL oW, (mixedSeparatedRecipe C 0).coefficient sign
        ((B * p + r) / 11 ^ word.length) xb oL oW = 0 := by
      rw [hdiv p r hr]
      exact hz
    have hjet := SmallTerminalLeaf.jet_coeff_zero C.layout word (mixedSeparatedRecipe C 0) sign (B * p + r) hz'
    have ht := SmallTerminalLeaf.term_of_zero_coeff R A sign (B * p + r) hjet
    simp only [X, ht, Hilbert16.Retest.CoefficientArray.coeff_zero]
    rfl
  by_cases hex : ∃ i : MixedSeparatedIndex S 0, mixedSeparatedNumbering S 0 i = p
  · obtain ⟨i, hi⟩ := hex
    obtain ⟨hc, hm⟩ := mixedSeparatedRecipe_at_numbering C i sign
    rw [hi] at hc hm
    cases i with
    | none =>
      have hν : ν ≠ 0 := fun h => hnot ⟨none, hi, h⟩
      apply Finset.sum_eq_zero
      intro r hr
      by_contra hne
      have hs : ((mixedSeparatedRecipe C 0).monomial sign
          ((B * p + r) / 11 ^ word.length)).slope = 0 := by rw [hdiv p r hr, hm]; rfl
      have hv : ((mixedSeparatedRecipe C 0).monomial sign
          ((B * p + r) / 11 ^ word.length)).rate 0 = 0 := by rw [hdiv p r hr, hm]; rfl
      exact hν (SmallTerminalLeaf.term_charge g word (mixedSeparatedRecipe C 0) sign (B * p + r) 0 hs hv e hne)
    | some idx =>
      obtain ⟨ν', B', l, e'⟩ := idx
      have hν' : 0 ≤ (ν' : ℝ) := smallTerminal_treeCharge_nonneg I ν'.property
      by_cases hcharge : (ν' : ℝ) = ν
      · by_cases hz : ∀ x, mixedTreeSeparatedSum (S := S) 0 (ν' : ℝ) B' l e' x = 0
        · apply of_zero
          intro xb oL oW
          rw [hc]
          exact hz (mixedKernelPoint C xb)
        · obtain ⟨hl, he, m', hB'⟩ := SmallTerminalLeaf.residue_supported I (ν' : ℝ) hν' B' l e' hz
          let q' := (e' + (mixedSmallInverseShift S (ν' : ℝ) : ℤ)).toNat
          have hq : ¬ q' ≤ Q := by
            intro hq
            apply hnot
            refine ⟨some ⟨ν', B', l, e'⟩, hi, hcharge, ?_⟩
            rw [← hcharge]
            exact ⟨hl, he, hq, m', hB'⟩
          let j : Option (ℕ × ℕ × ℕ) := some (l, q', m')
          have hj : smallSeriesActive S (ν' : ℝ) q' j := ⟨hl, le_rfl, ν'.property⟩
          have hindex : smallSeriesRecipeIndex S (ν' : ℝ) j = some ⟨ν', B', l, e'⟩ := by
            have heq : mixedSmallInverseIndex S (ν' : ℝ) q' = e' := by
              dsimp [mixedSmallInverseIndex, q']
              rw [Int.toNat_of_nonneg he]
              omega
            simp only [j, smallSeriesRecipeIndex, dif_pos ν'.property]
            rw [← hB', heq]
          have hid := small_term_identity (C := C) g I κ word (ν' : ℝ) hν' sign q' j hj κ.slot_pos
            (by linarith [κ.slot_pos])
          rw [smallSeriesTerm_eq_slotTerm g (fastExtension D) (ν' : ℝ) q' j hj, hindex, hi] at hid
          have hsupport := SmallTerminalLeaf.degreeSupport_slotJet g κ (ν' : ℝ) hν' word
            (smallSeriesSlotCharge (ν' : ℝ) j) (smallSeriesSlotData S (ν' : ℝ) j)
            (smallSeriesSlotData_analytic I (ν' : ℝ) hν' j)
          by_contra hne
          have hv : ((smallBasePres g (fastChartData A) (ν' : ℝ) hν').flagEvaluation
              (fun y => mixedOutputJet C (fun v =>
                smallSlotTerm g (fastExtension D) (smallSeriesSlotCharge (ν' : ℝ) j)
                  (smallSeriesSlotData S (ν' : ℝ) j)
                  (smallShiftAction g (ν' : ℝ) v (y, fastCoefficientPoint (fastChartData A) y.2))) word 0)).coeff
                (exponentOfCoordinates m e) ≠ 0 := by
            rw [hid, Hilbert16.Retest.CoefficientArray.coeff_sum]
            exact hne
          obtain ⟨β, hβ, hdegree⟩ := hsupport _ hv
          have hmatch := SmallTerminalLeaf.matches_of_productExponent _ β e (smallTerminal_allEarly _) hβ
          have hbound := smallTerminal_matchedDegree_lt_finalBin g G κ (ν' : ℝ) hν'
            (Or.inr ν'.property) e β hmatch
          have hd : q' ≤ β (fastPoleRatio g (fastExtension D)).inverseSlot := hdegree
          exact hq (le_trans hd (Nat.le_of_lt hbound))
      · apply Finset.sum_eq_zero
        intro r hr
        by_contra hne
        have hs : ((mixedSeparatedRecipe C 0).monomial sign
            ((B * p + r) / 11 ^ word.length)).slope = 0 := by rw [hdiv p r hr, hm]; rfl
        have hv : ((mixedSeparatedRecipe C 0).monomial sign
            ((B * p + r) / 11 ^ word.length)).rate 0 = (ν' : ℝ) := by
          rw [hdiv p r hr, hm]
          simp [mixedSeparatedMonomial]
        exact hcharge (SmallTerminalLeaf.term_charge g word (mixedSeparatedRecipe C 0) sign
          (B * p + r) (ν' : ℝ) hs hv e hne).symm
  · apply of_zero
    intro xb oL oW
    simp only [mixedSeparatedRecipe, dif_neg hex]

open Classical in
/-- The flag evaluation coefficients of a presentation are the germs of its terminal extraction. -/
private theorem smallTerminal_extract_germ {E : FlagChartExtension D} (P : FlagPresentation E)
    (hP : ∀ s, P.Early m s) (hf : P.SmallAnalytic P.value) (hb : complexify b ∈ P.ordinaryDomain)
    (e : Space m) :
    (P.flagEvaluation P.value).coeff (exponentOfCoordinates m e) =
      ordinaryGermAt b fun (t : Space n) => P.extract m le_rfl e (Fin.append (complexify t) (0 : ComplexSpace k)) := by
  rw [P.flagEvaluation_coeff hf hb e]
  congr 1
  funext t
  rw [smallTerminal_extract_at_freeZero P hP e (complexify t)]

/-- The terminal coefficient germs are those of the terminal extraction of the label's bin. Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem smallPreChart_leaf {A : PrimitiveFlagMap (.mixed S C) D} (word : List (Fin a)) (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) :
    ∀ (sign : Bool) (e : Space m),
      (mixedTerminalArray (fun (x : MixedRegime) => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign).coeff
          (exponentOfCoordinates m e) =
        ordinaryGermAt b fun (t : Space n) =>
          if hν :
              0 ≤ weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e then
            ((smallBasePres g (fastChartData A)
                      (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e)
                      hν).withRoomValue
                  (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot
                    (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e) true
                    (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))
                  (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                    (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e) true
                    (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))
                  (smallValue g (fastChartData A) word κ.cutoff κ.gevrey
                    (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e) true
                    (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))
                  (AnalyticOnNhd.mono
                    (smallValue_analytic_wide G g I κ word
                      (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e) true
                      (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))
                    (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
                      (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e) true
                      (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e)))).extract
              m le_rfl e (Fin.append (complexify t) (0))
          else 0 := by
  intro sign e
  classical
  have hsum : FlagFamilySummable
      (mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign) :=
    mixedSmall_recipe_summable C (mixedRegime A) (small_regime_order_lt g) A rfl word sign
  change (flagSum (mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign)).coeff
    (exponentOfCoordinates m e) = _
  rw [smallTerminal_flagSum_coeff _ hsum]
  have hsel := smallTerminal_selection word g G I κ sign e
  by_cases hν : 0 ≤ weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e
  · simp only [dif_pos hν]
    have hflag := smallValue_true_flagEvaluation_coeff g G I κ word _ hν
      (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e) sign e
    refine hsel.trans (hflag.symm.trans ?_)
    exact smallTerminal_extract_germ
      ((smallBasePres g (fastChartData A) (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e) hν).withRoomValue
        (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot
          (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e) true
          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))
        (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
          (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e) true
          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))
        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey
          (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e) true
          (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))
        (AnalyticOnNhd.mono
          (smallValue_analytic_wide G g I κ word (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e) true
            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))
          (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
            (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e) true
            (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))))
      (smallTerminal_allEarly _)
      (smallTerminal_smallAnalytic word g G I κ _ hν _)
      (smallTerminal_complexify_mem g G κ) e
  · simp only [dif_neg hν]
    rw [hsel]
    have hz : ∀ q : ℕ,
        (if SmallRecipeJetSelected S (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) e)
            (fastGevreyDegree κ.gevrey (fastFinalBin κ.gevrey κ.finalConstant (g.retirementNode.val + 1) e))
            word.length q then
          (mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign q).coeff
            (exponentOfCoordinates m e) else 0) = 0 := by
      intro q
      rw [if_neg (fun hq => hν (smallTerminal_selected_nonneg I hq))]
    rw [finsum_eq_zero_of_forall_eq_zero hz]
    exact smallTerminal_ordinaryGermAt_zero.symm

end Hilbert16.MixedLayers

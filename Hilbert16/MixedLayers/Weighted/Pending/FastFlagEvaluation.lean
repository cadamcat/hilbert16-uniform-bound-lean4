import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.FastSlotForm
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotExponent
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationAdd
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoeff
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoordinate
import Hilbert16.OneRateLayers.Pending.FlagEvaluationInverse
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-!
# Flag evaluations of the fast-damping small arguments

The flag evaluations of the damping argument `D`, of `L·D`, of the charge argument, of `1/L` and of the inverse retained
ratio `h = L/W` are the formal arrays `e^{-ωL}`, `L e^{-ωL}`, `e^{-νW}`, `L⁻¹` and `L W⁻¹` of the flag substitution, and
an analytic function of the coefficient point evaluates to the germ of its value at the bounded arguments.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-! ### Germs, constants and monomials at the base point -/

private theorem ff_germ_congr {g₁ g₂ : Space n → ℂ} (h : g₁ =ᶠ[nhds b] g₂) :
    ordinaryGermAt b g₁ = ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  by_cases h₁ : AnalyticAt ℝ g₁ b
  · have h₂ : AnalyticAt ℝ g₂ b := h₁.congr h
    rw [dif_pos h₁, dif_pos h₂]
    exact (ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 h
  · have h₂ : ¬AnalyticAt ℝ g₂ b := fun h₂ => h₁ (h₂.congr h.symm)
    rw [dif_neg h₁, dif_neg h₂]

private theorem ff_germ_mul {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t * g₂ t) = ordinaryGermAt b g₁ * ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t * g₂ t) b := h₁.mul h₂
  rw [dif_pos h₁, dif_pos h₂, dif_pos h₃]
  rfl

private theorem ff_germ_one : ordinaryGermAt b (fun _ => (1 : ℂ)) = 1 := by
  dsimp [ordinaryGermAt]
  rw [dif_pos analyticAt_const]
  apply Subtype.ext
  rfl

private theorem ff_germ_zero : ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  rfl

private theorem ff_const_congr (m : ℕ) {g₁ g₂ : Space n → ℂ} (h : g₁ =ᶠ[nhds b] g₂) :
    flagConstant (b := b) m g₁ = flagConstant (b := b) m g₂ := by
  unfold flagConstant
  rw [ff_germ_congr h]

private theorem ff_const_mul (m : ℕ) {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    flagConstant (b := b) m (fun t => g₁ t * g₂ t) =
      flagConstant (b := b) m g₁ * flagConstant (b := b) m g₂ := by
  unfold flagConstant
  rw [ff_germ_mul h₁ h₂, map_mul]

private theorem ff_const_one (m : ℕ) :
    flagConstant (b := b) m (fun _ => (1 : ℂ)) = (1 : FlagArray m n b) := by
  unfold flagConstant
  rw [ff_germ_one, map_one]

private theorem ff_const_zero (m : ℕ) :
    flagConstant (b := b) m (fun _ => (0 : ℂ)) = (0 : FlagArray m n b) := by
  unfold flagConstant
  rw [ff_germ_zero, map_zero]

/-- Constant arrays of functions that agree with real ordinary functions on the chart ball. -/
private theorem ff_const_ball {E : FlagChartExtension D} (m : ℕ) {f : ComplexSpace n → ℂ}
    {g : Space n → ℂ} (h : ∀ t ∈ Metric.ball b E.radius, f (complexify t) = g t) :
    flagConstant (b := b) m (fun t => f (complexify t)) = flagConstant (b := b) m g := by
  apply ff_const_congr m
  filter_upwards [Metric.ball_mem_nhds b E.radius_positive] with t ht
  exact h t ht

private theorem ff_exp_add (m : ℕ) (x y : Space m) :
    exponentOfCoordinates m (x + y) = exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show toLex ((x + y) 0, exponentOfCoordinates m (Fin.tail (x + y)))
      = toLex (x 0, exponentOfCoordinates m (Fin.tail x))
        + toLex (y 0, exponentOfCoordinates m (Fin.tail y))
    rw [show Fin.tail (x + y) = Fin.tail x + Fin.tail y from rfl, ih]
    rfl

private theorem ff_monomial_mul (m : ℕ) (x y : Space m) :
    flagMonomial (b := b) m x * flagMonomial (b := b) m y = flagMonomial (b := b) m (x + y) := by
  unfold flagMonomial
  rw [ff_exp_add, Hilbert16.Retest.CoefficientArray.monomial_mul]

private theorem ff_monomial_zero (m : ℕ) : flagMonomial (b := b) m (0 : Space m) = 1 := by
  unfold flagMonomial
  rw [exponentOfCoordinates_zero]
  exact Hilbert16.Retest.CoefficientArray.monomial_zero

private theorem ff_analyticAt_exp {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) :
    AnalyticAt ℝ (fun t => ((Real.exp (g t) : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp hg.rexp

private theorem ff_analyticAt_ofReal {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) :
    AnalyticAt ℝ (fun t => ((g t : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp hg

private theorem ff_bg_analytic (j : Fin m) : AnalyticAt ℝ (fun t : Space n => D.background t j) b :=
  analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains) j

/-- The ring inverse of `y` is `x` when `x * y = 1`. -/
private theorem ff_inverse_of_mul (x y : FlagArray m n b) (h : x * y = 1) : Ring.inverse y = x := by
  have hu : IsUnit y := isUnit_iff_exists.2 ⟨x, by rw [mul_comm]; exact h, h⟩
  calc Ring.inverse y = Ring.inverse y * (x * y) := by rw [h, mul_one]
    _ = (Ring.inverse y * y) * x := by ring
    _ = x := by rw [Ring.inverse_mul_cancel y hu, one_mul]

/-- The inverse of a formal flag scale is its shift monomial times the inverse background factor. -/
private theorem ff_scale_inverse (i : Fin m) :
    Ring.inverse (formalScale D i) =
      flagMonomial (b := b) m (F.coefficient i) *
        flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ)) := by
  apply ff_inverse_of_mul
  unfold formalScale
  have h0 : AnalyticAt ℝ (fun t : Space n => -D.background t i) b := (ff_bg_analytic i).neg
  have h1 : AnalyticAt ℝ (fun t : Space n => ((Real.exp (-D.background t i) : ℝ) : ℂ)) b :=
    ff_analyticAt_exp h0
  have h2 : AnalyticAt ℝ (fun t : Space n => ((Real.exp (D.background t i) : ℝ) : ℂ)) b :=
    ff_analyticAt_exp (ff_bg_analytic i)
  have hfun : (fun t : Space n => ((Real.exp (-D.background t i) : ℝ) : ℂ) *
      ((Real.exp (D.background t i) : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
    funext t
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have hC : flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ)) *
      flagConstant (b := b) m (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ)) = 1 := by
    rw [← ff_const_mul m h1 h2, hfun, ff_const_one m]
  have hM : flagMonomial (b := b) m (F.coefficient i) * flagMonomial (b := b) m (-(F.coefficient i)) = 1 := by
    rw [ff_monomial_mul, add_neg_cancel, ff_monomial_zero]
  calc flagMonomial (b := b) m (F.coefficient i) *
        flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ)) *
      (flagMonomial (b := b) m (-(F.coefficient i)) *
        flagConstant (b := b) m (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ)))
      = (flagMonomial (b := b) m (F.coefficient i) * flagMonomial (b := b) m (-(F.coefficient i))) *
        (flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ)) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ))) := by ring
    _ = 1 := by rw [hM, hC, one_mul]

/-! ### Small analyticity and evaluation -/

private theorem ff_sa_const {E : FlagChartExtension D} (P : FlagPresentation E) (c : ℂ) :
    P.SmallAnalytic (fun _ => c) :=
  ⟨1, Set.univ, one_pos, isOpen_univ, Set.mem_univ _, fun _ _ => analyticAt_const⟩

private theorem ff_sa_coord {E : FlagChartExtension D} (P : FlagPresentation E) (t : Fin P.count) :
    P.SmallAnalytic (fun y => y.1 t) :=
  ⟨1, Set.univ, one_pos, isOpen_univ, Set.mem_univ _, fun y _ => analyticAt_pi_iff.mp analyticAt_fst t⟩

private theorem ff_sa_join {E : FlagChartExtension D} (P : FlagPresentation E)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) :
    ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      AnalyticOnNhd ℂ f (Metric.ball 0 ρ ×ˢ V) ∧ AnalyticOnNhd ℂ g (Metric.ball 0 ρ ×ˢ V) := by
  obtain ⟨ρ₁, V₁, hρ₁, hV₁, hb₁, hf'⟩ := hf
  obtain ⟨ρ₂, V₂, hρ₂, hV₂, hb₂, hg'⟩ := hg
  refine ⟨min ρ₁ ρ₂, V₁ ∩ V₂, lt_min hρ₁ hρ₂, hV₁.inter hV₂, ⟨hb₁, hb₂⟩, ?_, ?_⟩
  · exact hf'.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) Set.inter_subset_left)
  · exact hg'.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) Set.inter_subset_right)

private theorem ff_sa_add {E : FlagChartExtension D} (P : FlagPresentation E)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) :
    P.SmallAnalytic (fun y => f y + g y) := by
  obtain ⟨ρ, V, hρ, hV, hb, hf', hg'⟩ := ff_sa_join P hf hg
  exact ⟨ρ, V, hρ, hV, hb, fun y hy => (hf' y hy).add (hg' y hy)⟩

private theorem ff_sa_mul {E : FlagChartExtension D} (P : FlagPresentation E)
    {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) :
    P.SmallAnalytic (fun y => f y * g y) := by
  obtain ⟨ρ, V, hρ, hV, hb, hf', hg'⟩ := ff_sa_join P hf hg
  exact ⟨ρ, V, hρ, hV, hb, fun y hy => (hf' y hy).mul (hg' y hy)⟩

private theorem ff_sa_sum {E : FlagChartExtension D} (P : FlagPresentation E) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hf : ∀ i ∈ s, P.SmallAnalytic (f i)) :
    P.SmallAnalytic (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ff_sa_const P 0
  | insert a s ha ih =>
    have hsum : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hsum]
    exact ff_sa_add P (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem ff_eval_const {E : FlagChartExtension D} (P : FlagPresentation E) (r : ℂ) :
    P.flagEvaluation (fun _ => r) = flagConstant (b := b) m (fun _ => r) :=
  P.flagEvaluation_ordinary (h := fun _ => r) isOpen_univ (Set.mem_univ _) (fun _ _ => analyticAt_const)

private theorem ff_eval_mul_const {E : FlagChartExtension D} (P : FlagPresentation E) (r : ℂ)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f) :
    P.flagEvaluation (fun y => r * f y) = flagConstant (b := b) m (fun _ => r) * P.flagEvaluation f := by
  rw [← ff_eval_const P r]
  exact P.flagEvaluation_mul (ff_sa_const P r) hf

private theorem ff_eval_sum {E : FlagChartExtension D} (P : FlagPresentation E) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hf : ∀ i ∈ s, P.SmallAnalytic (f i)) :
    P.flagEvaluation (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, P.flagEvaluation (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (ff_eval_const P 0).trans (ff_const_zero m)
  | insert a s ha ih =>
    have hsum : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hsum, P.flagEvaluation_add (hf a (Finset.mem_insert_self a s))
      (ff_sa_sum P s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-! ### Slots of the fast presentation -/

private theorem ff_oc1 : otherMixedClock (1 : Fin 2) = 0 := by decide

private theorem ff_clock_real {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A d) (Y : MixedChartData A E) (c : Fin 2)
    {t : Space n} (ht : t ∈ Metric.ball b E.radius) :
    (Y.clock c).value (complexify t) = (((A.primary (g.primaryIndex c)).ordinary.value t : ℝ) : ℂ) := by
  rw [(Y.clock c).real_agreement t ht, g.primary_eq c]
  rfl

private theorem ff_decay_primary {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) (ρ : ℝ) :
    formalDecayRate D (A.clockExpression c) ρ =
      flagMonomial (b := b) m (ρ • (A.primary (g.primaryIndex c)).coefficient) *
        flagConstant (b := b) m
          (fun t => ((Real.exp (-(ρ * (A.primary (g.primaryIndex c)).ordinary.value t)) : ℝ) : ℂ)) := by
  rw [g.primary_eq c]
  rfl

/-- A used slot evaluates to its shift monomial times its ordinary factor. -/
private theorem ff_slot_eval {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A d) (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (s : FastSlot m) (hs : s.Valid g) :
    (fastBasePres g Y hω ν hν).flagEvaluation (fun y => fastSlotAt g y.1 s hs) =
      flagMonomial (b := b) m (fastSlotExponent g ω ν s) *
        flagConstant (b := b) m (fun w => fastSlotFactor g Y ω ν s (complexify w)) := by
  have h := (fastBasePres g Y hω ν hν).flagEvaluation_coordinate (fastSlotEquiv g ⟨s, hs⟩)
  have hsymm : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨s, hs⟩) = ⟨s, hs⟩ :=
    Equiv.symm_apply_apply _ _
  have hex : (fastBasePres g Y hω ν hν).exponent (fastSlotEquiv g ⟨s, hs⟩) =
      fastSlotExponent g ω ν s := by
    show fastSlotExponent g ω ν ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨s, hs⟩)).1 = _
    rw [hsymm]
  have hfa : ∀ w, (fastBasePres g Y hω ν hν).factor (fastSlotEquiv g ⟨s, hs⟩) w =
      fastSlotFactor g Y ω ν s w := by
    intro w
    show fastSlotFactor g Y ω ν ((fastSlotEquiv g).symm (fastSlotEquiv g ⟨s, hs⟩)).1 w = _
    rw [hsymm]
  show (fastBasePres g Y hω ν hν).flagEvaluation (fun y => y.1 (fastSlotEquiv g ⟨s, hs⟩)) = _
  rw [h, hex]
  simp only [hfa]

/-- Shift slot: the damping argument `D = e^{-ωL}` of the clock `0`. -/
private theorem ff_conj1 {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) :
    (fastBasePres g Y hω ν hν).flagEvaluation (fun y => fastSlotAt g y.1 .shift trivial) =
      formalDecayRate D (A.clockExpression 0) ω := by
  rw [ff_slot_eval g Y hω ν hν .shift trivial, ff_decay_primary g 0 ω]
  have hexp : fastSlotExponent g ω ν .shift = ω • (A.primary (g.primaryIndex 0)).coefficient := by
    show ω • g.clockRow (otherMixedClock 1) = _
    rw [ff_oc1]
    rfl
  have hfac : flagConstant (b := b) m (fun w => fastSlotFactor g Y ω ν .shift (complexify w)) =
      flagConstant (b := b) m
        (fun t => ((Real.exp (-(ω * (A.primary (g.primaryIndex 0)).ordinary.value t)) : ℝ) : ℂ)) := by
    apply ff_const_ball (E := E) m (f := fun w => fastSlotFactor g Y ω ν .shift w)
    intro t ht
    show Complex.exp (-(ω : ℂ) * (Y.clock (otherMixedClock 1)).value (complexify t)) = _
    rw [ff_oc1, ff_clock_real g Y 0 ht, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp, hfac]

/-- Charge slot: `e^{-νW}` of the clock `1`, for `ν ≠ 0`. -/
private theorem ff_conj3 {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (hν0 : ν ≠ 0) :
    (fastBasePres g Y hω ν hν).flagEvaluation (fun y => fastSlotAt g y.1 .charge trivial) =
      formalDecayRate D (A.clockExpression 1) ν := by
  rw [ff_slot_eval g Y hω ν hν .charge trivial, ff_decay_primary g 1 ν]
  have hexp : fastSlotExponent g ω ν .charge = ν • (A.primary (g.primaryIndex 1)).coefficient := by
    show fastChargeWeight ν • g.clockRow 1 = _
    rw [fastChargeWeight, if_neg hν0]
    rfl
  have hfac : flagConstant (b := b) m (fun w => fastSlotFactor g Y ω ν .charge (complexify w)) =
      flagConstant (b := b) m
        (fun t => ((Real.exp (-(ν * (A.primary (g.primaryIndex 1)).ordinary.value t)) : ℝ) : ℂ)) := by
    apply ff_const_ball (E := E) m (f := fun w => fastSlotFactor g Y ω ν .charge w)
    intro t ht
    show Complex.exp (-(fastChargeWeight ν : ℂ) * (Y.clock 1).value (complexify t)) = _
    rw [fastChargeWeight, if_neg hν0, ff_clock_real g Y 1 ht, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp, hfac]

/-! ### Reindexing the sums over the slots -/

/-- A sum over the slot kinds, one constructor at a time. -/
private theorem ff_sum_fastSlot {M : Type*} [AddCommMonoid M] (H : FastSlot m → M) :
    ∑ s : FastSlot m, H s = H .charge + H .shift + ∑ l : Fin m, H (.shiftNode l) + H .shiftOrdinary +
      H .inverse + ∑ c : Fin 2, ∑ l : Fin m, H (.thetaNode c l) + ∑ c : Fin 2, H (.thetaOrdinary c) +
      ∑ c : Fin 2, H (.leadInverse c) := by
  classical
  let e : (Unit ⊕ Unit ⊕ Fin m ⊕ Unit ⊕ Unit ⊕ (Fin 2 × Fin m) ⊕ Fin 2 ⊕ Fin 2) → FastSlot m := fun i =>
    match i with
    | .inl _ => .charge
    | .inr (.inl _) => .shift
    | .inr (.inr (.inl l)) => .shiftNode l
    | .inr (.inr (.inr (.inl _))) => .shiftOrdinary
    | .inr (.inr (.inr (.inr (.inl _)))) => .inverse
    | .inr (.inr (.inr (.inr (.inr (.inl p))))) => .thetaNode p.1 p.2
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl c)))))) => .thetaOrdinary c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr c)))))) => .leadInverse c
  let g : FastSlot m → (Unit ⊕ Unit ⊕ Fin m ⊕ Unit ⊕ Unit ⊕ (Fin 2 × Fin m) ⊕ Fin 2 ⊕ Fin 2) := fun s =>
    match s with
    | .charge => .inl ()
    | .shift => .inr (.inl ())
    | .shiftNode l => .inr (.inr (.inl l))
    | .shiftOrdinary => .inr (.inr (.inr (.inl ())))
    | .inverse => .inr (.inr (.inr (.inr (.inl ()))))
    | .thetaNode c l => .inr (.inr (.inr (.inr (.inr (.inl (c, l))))))
    | .thetaOrdinary c => .inr (.inr (.inr (.inr (.inr (.inr (.inl c))))))
    | .leadInverse c => .inr (.inr (.inr (.inr (.inr (.inr (.inr c))))))
  have hl : ∀ i, g (e i) = i := by
    rintro (_ | _ | l | _ | _ | p | c | c) <;> rfl
  have hr : ∀ s, e (g s) = s := by
    intro s
    cases s <;> rfl
  have hbij : Function.Bijective e :=
    ⟨fun x y h => by rw [← hl x, ← hl y, h], fun s => ⟨g s, hr s⟩⟩
  rw [← Fintype.sum_bijective e hbij (fun i => H (e i)) H (fun _ => rfl)]
  simp only [e, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, Fin.sum_univ_two]
  abel

open Classical in
/-- A sum over the used slots is a sum over all slot kinds, with the unused ones taken as zero. -/
private theorem ff_sum_index {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {M : Type*} [AddCommMonoid M]
    (G : (s : FastSlot m) → s.Valid g → M) :
    ∑ s : FastSlotIndex g, G s.1 s.2 = ∑ s : FastSlot m, if h : s.Valid g then G s h else 0 := by
  calc ∑ s : FastSlotIndex g, G s.1 s.2
      = ∑ s : {s : FastSlot m // s.Valid g}, (if h : s.1.Valid g then G s.1 h else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        rw [dif_pos s.2]
    _ = ∑ s ∈ Finset.univ.filter (fun s : FastSlot m => s.Valid g),
          (if h : s.Valid g then G s h else 0) :=
        (Finset.sum_subtype (Finset.univ.filter fun s : FastSlot m => s.Valid g)
          (fun x => by simp) (fun s : FastSlot m => if h : s.Valid g then G s h else 0)).symm
    _ = ∑ s : FastSlot m, if h : s.Valid g then G s h else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro s _
        split_ifs <;> first | rfl | contradiction

open Classical in
/-- The flag evaluation of a linear combination of the used slots, as a sum over the slot kinds. -/
private theorem ff_linear_slots {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A d) (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (c : FastSlot m → ℂ) :
    (fastBasePres g Y hω ν hν).flagEvaluation
        (fun y => ∑ s : FastSlotIndex g, c s.1 * y.1 (fastSlotEquiv g s)) =
      ∑ s : FastSlot m, if h : s.Valid g then
        flagConstant (b := b) m (fun _ => c s) *
          (flagMonomial (b := b) m (fastSlotExponent g ω ν s) *
            flagConstant (b := b) m (fun w => fastSlotFactor g Y ω ν s (complexify w)))
        else 0 := by
  refine Eq.trans ?_ (ff_sum_index g (fun s _ => flagConstant (b := b) m (fun _ => c s) *
          (flagMonomial (b := b) m (fastSlotExponent g ω ν s) *
            flagConstant (b := b) m (fun w => fastSlotFactor g Y ω ν s (complexify w)))))
  refine (ff_eval_sum (fastBasePres g Y hω ν hν) Finset.univ
    (fun (s : FastSlotIndex g) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) =>
      c s.1 * y.1 (fastSlotEquiv g s))
    (fun s _ => ff_sa_mul (fastBasePres g Y hω ν hν) (ff_sa_const _ (c s.1))
      (ff_sa_coord (fastBasePres g Y hω ν hν) (fastSlotEquiv g s)))).trans ?_
  apply Finset.sum_congr rfl
  intro s _
  refine (ff_eval_mul_const (fastBasePres g Y hω ν hν) (c s.1)
    (ff_sa_coord (fastBasePres g Y hω ν hν) (fastSlotEquiv g s))).trans ?_
  congr 1
  exact ff_slot_eval g Y hω ν hν s.1 s.2

/-- The ordinary part of a primary clock is analytic at the base point. -/
private theorem ff_ord_analytic (A : PrimitiveFlagMap (.mixed S C) D) (i : Fin A.primaryCount) :
    AnalyticAt ℝ (A.primary i).ordinary.value b :=
  (A.primary i).ordinary.analytic b D.ordinary_contains

/-- A constant times a product of two analytic factors. -/
private theorem ff_const_mul3 (m : ℕ) (c : ℂ) {f₁ f₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ f₁ b)
    (h₂ : AnalyticAt ℝ f₂ b) :
    flagConstant (b := b) m (fun t => c * (f₁ t * f₂ t)) =
      flagConstant (b := b) m (fun _ => c) * (flagConstant (b := b) m f₁ * flagConstant (b := b) m f₂) := by
  have hc : flagConstant (b := b) m (fun t => c * (f₁ t * f₂ t)) =
      flagConstant (b := b) m (fun _ => c) * flagConstant (b := b) m (fun t => f₁ t * f₂ t) :=
    ff_const_mul m analyticAt_const (h₁.mul h₂)
  rw [hc, ff_const_mul m h₁ h₂]

/-- The formal clock of a primary clock, expanded in the scales. -/
private theorem ff_clock_expand {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) :
    formalClock D (A.clockExpression c) =
      (∑ j : Fin m, flagConstant (b := b) m (fun _ => ((A.primary (g.primaryIndex c)).coefficient j : ℂ)) *
          formalScale D j) +
        flagConstant (b := b) m (fun t => ((A.primary (g.primaryIndex c)).ordinary.value t : ℂ)) := by
  rw [g.primary_eq c]
  rfl

/-- The row of the clock `0` used by the damping slots. -/
private theorem ff_clockRow_zero {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (j : Fin m) : g.clockRow (otherMixedClock 1) j = (A.primary (g.primaryIndex 0)).coefficient j := by
  rw [ff_oc1]
  rfl

open Classical in
/-- The shift-node slot of the damping sum contributes its coefficient times the scale and the damping. -/
private theorem ff_shiftNode_term {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (l : Fin m) :
    (if h : (FastSlot.shiftNode l : FastSlot m).Valid g then
      flagMonomial (b := b) m (fastSlotExponent g ω ν (.shiftNode l)) *
        flagConstant (b := b) m (fun w => fastSlotFactor g Y ω ν (.shiftNode l) (complexify w))
      else 0) =
    flagConstant (b := b) m (fun _ => ((A.primary (g.primaryIndex 0)).coefficient l : ℂ)) *
      formalScale D l * formalDecayRate D (A.clockExpression 0) ω := by
  by_cases hv : (A.primary (g.primaryIndex 0)).coefficient l = 0
  · have hval : ¬ (FastSlot.shiftNode l : FastSlot m).Valid g := by
      show ¬ (g.clockRow (otherMixedClock 1) l ≠ 0)
      rw [ff_clockRow_zero g l, hv]
      simp
    rw [dif_neg hval, hv, Complex.ofReal_zero, ff_const_zero m, zero_mul, zero_mul]
  · have hval : (FastSlot.shiftNode l : FastSlot m).Valid g := by
      show g.clockRow (otherMixedClock 1) l ≠ 0
      rw [ff_clockRow_zero g l]
      exact hv
    rw [dif_pos hval, ff_decay_primary g 0 ω]
    have hexp : fastSlotExponent g ω ν (.shiftNode l) =
        -(F.coefficient l) + ω • (A.primary (g.primaryIndex 0)).coefficient := by
      show ω • g.clockRow (otherMixedClock 1) - F.coefficient l = _
      rw [show g.clockRow (otherMixedClock 1) = (A.primary (g.primaryIndex 0)).coefficient from
        funext (ff_clockRow_zero g)]
      abel
    have hfac : flagConstant (b := b) m (fun w => fastSlotFactor g Y ω ν (.shiftNode l) (complexify w)) =
        flagConstant (b := b) m (fun t => ((A.primary (g.primaryIndex 0)).coefficient l : ℂ) *
          (((Real.exp (D.background t l) : ℝ) : ℂ) *
            ((Real.exp (-(ω * (A.primary (g.primaryIndex 0)).ordinary.value t)) : ℝ) : ℂ))) := by
      apply ff_const_ball (E := E) m (f := fun w => fastSlotFactor g Y ω ν (.shiftNode l) w)
      intro t ht
      show ((g.clockRow (otherMixedClock 1) l : ℝ) : ℂ) *
          Complex.exp (E.background (complexify t) l - (ω : ℂ) *
            (Y.clock (otherMixedClock 1)).value (complexify t)) = _
      rw [ff_clockRow_zero g l, ff_oc1, E.real_agreement t ht l, ff_clock_real g Y 0 ht,
        Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hB : AnalyticAt ℝ (fun t : Space n => D.background t l) b := ff_bg_analytic l
    have hR : AnalyticAt ℝ (fun t : Space n => -(ω * (A.primary (g.primaryIndex 0)).ordinary.value t)) b :=
      (analyticAt_const.mul (ff_ord_analytic A (g.primaryIndex 0))).neg
    rw [hfac, ff_const_mul3 m _ (ff_analyticAt_exp hB) (ff_analyticAt_exp hR), hexp, ← ff_monomial_mul m]
    unfold formalScale
    ring

/-- The shift monomial of a scale times its inverse background factor, times the scale, is one. -/
private theorem ff_scale_mul (i : Fin m) :
    flagMonomial (b := b) m (F.coefficient i) *
      flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ)) *
      formalScale D i = 1 := by
  unfold formalScale
  have h1 : AnalyticAt ℝ (fun t : Space n => ((Real.exp (-D.background t i) : ℝ) : ℂ)) b :=
    ff_analyticAt_exp (ff_bg_analytic i).neg
  have h2 : AnalyticAt ℝ (fun t : Space n => ((Real.exp (D.background t i) : ℝ) : ℂ)) b :=
    ff_analyticAt_exp (ff_bg_analytic i)
  have hfun : (fun t : Space n => ((Real.exp (-D.background t i) : ℝ) : ℂ) *
      ((Real.exp (D.background t i) : ℝ) : ℂ)) = fun _ => (1 : ℂ) := by
    funext t
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have hC : flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ)) *
      flagConstant (b := b) m (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ)) = 1 := by
    rw [← ff_const_mul m h1 h2, hfun, ff_const_one m]
  have hM : flagMonomial (b := b) m (F.coefficient i) *
      flagMonomial (b := b) m (-(F.coefficient i)) = 1 := by
    rw [ff_monomial_mul, add_neg_cancel, ff_monomial_zero]
  calc _ = (flagMonomial (b := b) m (F.coefficient i) * flagMonomial (b := b) m (-(F.coefficient i))) *
        (flagConstant (b := b) m (fun t => ((Real.exp (-D.background t i) : ℝ) : ℂ)) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t i) : ℝ) : ℂ))) := by ring
    _ = 1 := by rw [hM, hC, one_mul]

/-- The inverse of a formal scale is the shift monomial times the inverse background factor. -/
private theorem ff_scale_inv_mul (i : Fin m) :
    Ring.inverse (formalScale D i) * formalScale D i = 1 := by
  rw [ff_scale_inverse i]
  exact ff_scale_mul i

/-- The ratio of two scales is the shift monomial of the difference of their rows times the ratio of the
background factors. -/
private theorem ff_ratio_scale (i j : Fin m) :
    flagMonomial (b := b) m (F.coefficient i - F.coefficient j) *
      flagConstant (b := b) m (fun t => ((Real.exp (D.background t j - D.background t i) : ℝ) : ℂ)) =
    Ring.inverse (formalScale D i) * formalScale D j := by
  rw [ff_scale_inverse i]
  unfold formalScale
  have h1 : AnalyticAt ℝ (fun t : Space n => ((Real.exp (-D.background t i) : ℝ) : ℂ)) b :=
    ff_analyticAt_exp (ff_bg_analytic i).neg
  have h2 : AnalyticAt ℝ (fun t : Space n => ((Real.exp (D.background t j) : ℝ) : ℂ)) b :=
    ff_analyticAt_exp (ff_bg_analytic j)
  have hfun : (fun t : Space n => ((Real.exp (-D.background t i) : ℝ) : ℂ) *
      ((Real.exp (D.background t j) : ℝ) : ℂ)) =
      fun t => ((Real.exp (D.background t j - D.background t i) : ℝ) : ℂ) := by
    funext t
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hC := ff_const_mul m h1 h2
  rw [hfun] at hC
  have hM : flagMonomial (b := b) m (F.coefficient i - F.coefficient j) =
      flagMonomial (b := b) m (F.coefficient i) * flagMonomial (b := b) m (-(F.coefficient j)) := by
    rw [ff_monomial_mul, sub_eq_add_neg]
  rw [hC, hM]
  ring

/-- A dependent conditional with zero in both branches is zero. -/
private theorem ff_dite_zero (P : Prop) [Decidable P] :
    (if _h : P then (0 : FlagArray m n b) else 0) = 0 := by
  split_ifs <;> rfl

/-- A linear form with fixed coefficients is at most `1/2` on a small ball. -/
private theorem ff_norm_bound {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ι → ℂ, ‖z‖ < ρ → ‖∑ t, c t * z t‖ ≤ 1 / 2 := by
  set K := ∑ t, ‖c t‖ with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun t _ => norm_nonneg _
  refine ⟨1 / (2 * (K + 1)), by positivity, fun z hz => ?_⟩
  calc ‖∑ t, c t * z t‖ ≤ ∑ t, ‖c t * z t‖ := norm_sum_le _ _
    _ ≤ ∑ t, ‖c t‖ * (1 / (2 * (K + 1))) := Finset.sum_le_sum fun t _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (le_of_lt ((norm_le_pi_norm z t).trans_lt hz)) (norm_nonneg _)
    _ = K * (1 / (2 * (K + 1))) := by rw [← Finset.sum_mul]
    _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith

/-- A small-analytic function that does not vanish near the zero slice has small-analytic reciprocal, and
the product with the reciprocal is one there. -/
private theorem ff_inv_domain {E : FlagChartExtension D} (P : FlagPresentation E)
    {u : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hu : P.SmallAnalytic u)
    (hne : ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : (Fin P.count → ℂ) × ComplexSpace n, ‖y.1‖ < ρ → u y ≠ 0) :
    ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      AnalyticOnNhd ℂ u (Metric.ball 0 ρ ×ˢ V) ∧ ∀ y ∈ Metric.ball 0 ρ ×ˢ V, u y ≠ 0 := by
  obtain ⟨ρ1, V1, hρ1, hV1, hb1, hu'⟩ := hu
  obtain ⟨ρ2, hρ2, hne'⟩ := hne
  refine ⟨min ρ1 ρ2, V1, lt_min hρ1 hρ2, hV1, hb1, ?_, ?_⟩
  · exact hu'.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) subset_rfl)
  · intro y hy
    apply hne' y
    have h1 : y.1 ∈ Metric.ball (0 : Fin P.count → ℂ) (min ρ1 ρ2) := hy.1
    rw [mem_ball_zero_iff] at h1
    exact h1.trans_le (min_le_right _ _)

open Classical in
/-- The leading inverse slot: its flag evaluation is the inverse of the leading scale. -/
private theorem ff_leadInv_eval {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A d) (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (c : Fin 2) :
    (fastBasePres g Y hω ν hν).flagEvaluation (fun y => fastSlotAt g y.1 (.leadInverse c) trivial) =
      Ring.inverse (formalScale D (g.leadingNode c)) := by
  rw [ff_slot_eval g Y hω ν hν (.leadInverse c) trivial, ff_scale_inverse]
  congr 1
  apply ff_const_ball (E := E) m (f := fun w => fastSlotFactor g Y ω ν (.leadInverse c) w)
  intro t ht
  show Complex.exp (-E.background (complexify t) (g.leadingNode c)) = _
  rw [E.real_agreement t ht, Complex.ofReal_exp, Complex.ofReal_neg]

/-- Constant arrays of a quotient of two real constants. -/
private theorem ff_const_scale_div (a c : ℝ) :
    flagConstant (b := b) m (fun _ => ((a / c : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun _ => ((c⁻¹ : ℝ) : ℂ)) * flagConstant (b := b) m (fun _ => ((a : ℝ) : ℂ)) := by
  rw [← ff_const_mul m (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => ((c⁻¹ : ℝ) : ℂ)) b)
    (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => ((a : ℝ) : ℂ)) b)]
  congr 1
  funext _
  push_cast
  ring

/-- The inverse of a nonzero real constant times it is one, as constant arrays. -/
private theorem ff_const_inv_mul (c : ℝ) (hc : c ≠ 0) :
    flagConstant (b := b) m (fun _ => ((c⁻¹ : ℝ) : ℂ)) * flagConstant (b := b) m (fun _ => ((c : ℝ) : ℂ)) = 1 := by
  rw [← ff_const_mul m (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => ((c⁻¹ : ℝ) : ℂ)) b)
    (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => ((c : ℝ) : ℂ)) b)]
  rw [show (fun _ : Space n => ((c⁻¹ : ℝ) : ℂ) * ((c : ℝ) : ℂ)) = fun _ => (1 : ℂ) from by
    funext _
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc, Complex.ofReal_one]]
  exact ff_const_one m

open Classical in
/-- The node term of the retained correction at the clock `c`: its nodes are the shifted scales of the
dependent nodes, with the leading node removed. -/
private theorem ff_theta_node {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (c : Fin 2) (l : Fin m) :
    (if h : (FastSlot.thetaNode c l : FastSlot m).Valid g then
      flagConstant (b := b) m (fun _ => ((g.clockRow c l / g.leadingCoeff c : ℝ) : ℂ)) *
        (flagMonomial (b := b) m (fastSlotExponent g ω ν (.thetaNode c l)) *
          flagConstant (b := b) m (fun w => fastSlotFactor g Y ω ν (.thetaNode c l) (complexify w)))
      else 0) =
    flagConstant (b := b) m (fun _ => (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun _ => ((g.clockRow c l : ℝ) : ℂ)) *
          (Ring.inverse (formalScale D (g.leadingNode c)) * formalScale D l) -
      if l = g.leadingNode c then
        flagConstant (b := b) m (fun _ => (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ)) *
          flagConstant (b := b) m (fun _ => ((g.clockRow c l : ℝ) : ℂ)) *
            (Ring.inverse (formalScale D (g.leadingNode c)) * formalScale D l)
      else 0 := by
  have hexp : fastSlotExponent g ω ν (.thetaNode c l) =
      F.coefficient (g.leadingNode c) - F.coefficient l := rfl
  by_cases hl : l = g.leadingNode c
  · rw [if_pos hl, sub_self, dif_neg (fun h => h.2 hl)]
  · rw [if_neg hl, sub_zero]
    by_cases ha : g.clockRow c l = 0
    · have hα : flagConstant (b := b) m (fun _ => ((g.clockRow c l : ℝ) : ℂ)) = 0 := by
        rw [ha, Complex.ofReal_zero, ff_const_zero m]
      rw [dif_neg (fun h => h.1 ha), hα, mul_zero, zero_mul]
    · have hv : (FastSlot.thetaNode c l : FastSlot m).Valid g := ⟨ha, hl⟩
      rw [dif_pos hv, hexp]
      have hfac : flagConstant (b := b) m (fun w => fastSlotFactor g Y ω ν (.thetaNode c l) (complexify w)) =
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t l - D.background t (g.leadingNode c)) : ℝ) : ℂ)) := by
        apply ff_const_ball (E := E) m (f := fun w => fastSlotFactor g Y ω ν (.thetaNode c l) w)
        intro t ht
        show Complex.exp (E.background (complexify t) l - E.background (complexify t) (g.leadingNode c)) = _
        rw [E.real_agreement t ht l, E.real_agreement t ht (g.leadingNode c), Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      rw [hfac, ff_const_scale_div (g.clockRow c l) (g.leadingCoeff c), ff_ratio_scale, mul_assoc]

/-- The formal clock, expanded in the scales with the clock row. -/
private theorem ff_clock_expand' {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) :
    formalClock D (A.clockExpression c) =
      (∑ j : Fin m, flagConstant (b := b) m (fun _ => ((g.clockRow c j : ℝ) : ℂ)) * formalScale D j) +
        flagConstant (b := b) m (fun t => ((A.primary (g.primaryIndex c)).ordinary.value t : ℂ)) := by
  rw [ff_clock_expand g c]
  rfl

open Classical in
/-- The ordinary term of the retained correction at the clock `c`. -/
private theorem ff_theta_ord {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (c : Fin 2) :
    (if h : (FastSlot.thetaOrdinary c : FastSlot m).Valid g then
      flagConstant (b := b) m (fun _ => (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ)) *
        (flagMonomial (b := b) m (fastSlotExponent g ω ν (.thetaOrdinary c)) *
          flagConstant (b := b) m (fun w => fastSlotFactor g Y ω ν (.thetaOrdinary c) (complexify w)))
      else 0) =
    flagConstant (b := b) m (fun _ => (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ)) *
      (flagConstant (b := b) m (fun t => ((A.primary (g.primaryIndex c)).ordinary.value t : ℂ)) *
        Ring.inverse (formalScale D (g.leadingNode c))) := by
  rw [dif_pos (show (FastSlot.thetaOrdinary c : FastSlot m).Valid g from trivial)]
  have hexp : fastSlotExponent g ω ν (.thetaOrdinary c) = F.coefficient (g.leadingNode c) := rfl
  rw [hexp, ff_scale_inverse (g.leadingNode c)]
  have hR := ff_ord_analytic A (g.primaryIndex c)
  have hE : AnalyticAt ℝ (fun t : Space n => -D.background t (g.leadingNode c)) b :=
    (ff_bg_analytic (g.leadingNode c)).neg
  have hfac : flagConstant (b := b) m (fun w => fastSlotFactor g Y ω ν (.thetaOrdinary c) (complexify w)) =
      flagConstant (b := b) m (fun t => ((A.primary (g.primaryIndex c)).ordinary.value t : ℂ) *
        ((Real.exp (-D.background t (g.leadingNode c)) : ℝ) : ℂ)) := by
    apply ff_const_ball (E := E) m (f := fun w => fastSlotFactor g Y ω ν (.thetaOrdinary c) w)
    intro t ht
    show (Y.clock c).value (complexify t) *
        Complex.exp (-E.background (complexify t) (g.leadingNode c)) = _
    rw [ff_clock_real g Y c ht, E.real_agreement t ht, Complex.ofReal_exp, Complex.ofReal_neg]
  rw [hfac, ff_const_mul m (ff_analyticAt_ofReal hR) (ff_analyticAt_exp hE)]
  ring

open Classical in
/-- The retained correction at the clock `c`, one plus its sum over the used slots, times the inverse of the
leading scale, equals the clock expansion. -/
private theorem ff_theta_eval {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν)
    (c : Fin 2) :
    (fastBasePres g Y hω ν hν).flagEvaluation
        (fun y => 1 + ∑ t : Fin (Fintype.card (FastSlotIndex g)),
          fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y.1 t) =
      flagConstant (b := b) m (fun _ => (((g.leadingCoeff c)⁻¹ : ℝ) : ℂ)) *
        (Ring.inverse (formalScale D (g.leadingNode c)) * formalClock D (A.clockExpression c)) := by
  have hre : (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      ∑ t : Fin (Fintype.card (FastSlotIndex g)), fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * y.1 t) =
      fun y => ∑ s : FastSlotIndex g, fastThetaCoeff g c s.1 * y.1 (fastSlotEquiv g s) := by
    funext y
    rw [← Equiv.sum_comp (fastSlotEquiv g)]
    simp only [Equiv.symm_apply_apply]
  refine ((fastBasePres g Y hω ν hν).flagEvaluation_add (ff_sa_const _ 1)
    (ff_sa_sum _ Finset.univ _ (fun t _ => ff_sa_mul _ (ff_sa_const _ _) (ff_sa_coord _ _)))).trans ?_
  rw [ff_eval_const, ff_const_one]
  refine Eq.trans (congrArg (fun x : FlagArray m n b => (1 : FlagArray m n b) + x)
    ((congrArg (fastBasePres g Y hω ν hν).flagEvaluation hre).trans
      (ff_linear_slots g Y hω ν hν (fun s => fastThetaCoeff g c s)))) ?_
  rw [ff_sum_fastSlot]
  rcases (show c = 0 ∨ c = 1 from by fin_cases c <;> simp) with rfl | rfl
  · simp only [fastThetaCoeff, ff_const_zero, zero_mul, ff_dite_zero, add_zero, zero_add,
      Finset.sum_const_zero, Fin.sum_univ_two, ite_true, ite_false, Fin.isValue,
      (by decide : ((1 : Fin 2) = 0) = False)]
    have hlead : (flagConstant (b := b) m (fun _ => (((g.leadingCoeff 0)⁻¹ : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun _ => ((g.clockRow 0 (g.leadingNode 0) : ℝ) : ℂ))) *
        (Ring.inverse (formalScale D (g.leadingNode 0)) * formalScale D (g.leadingNode 0)) = 1 := by
      rw [ff_scale_inv_mul, mul_one]
      exact ff_const_inv_mul _ (g.leading_pos 0).ne'
    have hS : ∑ x : Fin m, (flagConstant (b := b) m (fun _ => (((g.leadingCoeff 0)⁻¹ : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun _ => ((g.clockRow 0 x : ℝ) : ℂ))) *
        (Ring.inverse (formalScale D (g.leadingNode 0)) * formalScale D x) =
        flagConstant (b := b) m (fun _ => (((g.leadingCoeff 0)⁻¹ : ℝ) : ℂ)) *
          (Ring.inverse (formalScale D (g.leadingNode 0)) *
            ∑ j : Fin m, flagConstant (b := b) m (fun _ => ((g.clockRow 0 j : ℝ) : ℂ)) * formalScale D j) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [Finset.sum_congr rfl (fun l _ => ff_theta_node g Y hω ν hν 0 l), ff_theta_ord g Y hω ν hν 0]
    rw [ff_clock_expand' g 0, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hlead, hS]
    ring
  · simp only [fastThetaCoeff, ff_const_zero, zero_mul, ff_dite_zero, add_zero, zero_add,
      Finset.sum_const_zero, Fin.sum_univ_two, ite_true, ite_false, Fin.isValue,
      (by decide : ((0 : Fin 2) = 1) = False)]
    have hlead : (flagConstant (b := b) m (fun _ => (((g.leadingCoeff 1)⁻¹ : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun _ => ((g.clockRow 1 (g.leadingNode 1) : ℝ) : ℂ))) *
        (Ring.inverse (formalScale D (g.leadingNode 1)) * formalScale D (g.leadingNode 1)) = 1 := by
      rw [ff_scale_inv_mul, mul_one]
      exact ff_const_inv_mul _ (g.leading_pos 1).ne'
    have hS : ∑ x : Fin m, (flagConstant (b := b) m (fun _ => (((g.leadingCoeff 1)⁻¹ : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun _ => ((g.clockRow 1 x : ℝ) : ℂ))) *
        (Ring.inverse (formalScale D (g.leadingNode 1)) * formalScale D x) =
        flagConstant (b := b) m (fun _ => (((g.leadingCoeff 1)⁻¹ : ℝ) : ℂ)) *
          (Ring.inverse (formalScale D (g.leadingNode 1)) *
            ∑ j : Fin m, flagConstant (b := b) m (fun _ => ((g.clockRow 1 j : ℝ) : ℂ)) * formalScale D j) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [Finset.sum_congr rfl (fun l _ => ff_theta_node g Y hω ν hν 1 l), ff_theta_ord g Y hω ν hν 1]
    rw [ff_clock_expand' g 1, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hlead, hS]
    ring

open Classical in
/-- The shift-ordinary slot of the damping sum contributes the ordinary clock part times the damping. -/
private theorem ff_shiftOrd_term {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) :
    (if h : (FastSlot.shiftOrdinary : FastSlot m).Valid g then
      flagMonomial (b := b) m (fastSlotExponent g ω ν .shiftOrdinary) *
        flagConstant (b := b) m (fun w => fastSlotFactor g Y ω ν .shiftOrdinary (complexify w))
      else 0) =
    flagConstant (b := b) m (fun t => ((A.primary (g.primaryIndex 0)).ordinary.value t : ℂ)) *
      formalDecayRate D (A.clockExpression 0) ω := by
  rw [dif_pos (show (FastSlot.shiftOrdinary : FastSlot m).Valid g from trivial), ff_decay_primary g 0 ω]
  have hexp : fastSlotExponent g ω ν .shiftOrdinary = ω • (A.primary (g.primaryIndex 0)).coefficient := by
    show ω • g.clockRow (otherMixedClock 1) = _
    rw [show g.clockRow (otherMixedClock 1) = (A.primary (g.primaryIndex 0)).coefficient from
      funext (ff_clockRow_zero g)]
  have hfac : flagConstant (b := b) m (fun w => fastSlotFactor g Y ω ν .shiftOrdinary (complexify w)) =
      flagConstant (b := b) m (fun t => ((A.primary (g.primaryIndex 0)).ordinary.value t : ℂ) *
        ((Real.exp (-(ω * (A.primary (g.primaryIndex 0)).ordinary.value t)) : ℝ) : ℂ)) := by
    apply ff_const_ball (E := E) m (f := fun w => fastSlotFactor g Y ω ν .shiftOrdinary w)
    intro t ht
    show (Y.clock (otherMixedClock 1)).value (complexify t) *
        Complex.exp (-(ω : ℂ) * (Y.clock (otherMixedClock 1)).value (complexify t)) = _
    rw [ff_oc1, ff_clock_real g Y 0 ht, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have hR := ff_ord_analytic A (g.primaryIndex 0)
  have hE : AnalyticAt ℝ (fun t : Space n => -(ω * (A.primary (g.primaryIndex 0)).ordinary.value t)) b :=
    (analyticAt_const.mul hR).neg
  rw [hexp, hfac, ff_const_mul m (ff_analyticAt_ofReal hR) (ff_analyticAt_exp hE)]
  ring

open Classical in
/-- The damping argument `L·D` evaluates to the formal clock times the formal damping. -/
private theorem ff_conj2 {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) :
    (fastBasePres g Y hω ν hν).flagEvaluation (fun y => fastLDValue g y.1) =
      formalClock D (A.clockExpression 0) * formalDecayRate D (A.clockExpression 0) ω := by
  refine (ff_linear_slots g Y hω ν hν (fun s => match s with
    | .shiftNode _ => (1 : ℂ) | .shiftOrdinary => 1 | _ => 0)).trans ?_
  rw [ff_sum_fastSlot]
  dsimp only
  simp only [ff_const_zero, ff_const_one, zero_mul, one_mul, ff_dite_zero, add_zero, zero_add,
    Finset.sum_const_zero]
  rw [Finset.sum_congr rfl (fun l _ => ff_shiftNode_term g Y hω ν hν l), ff_shiftOrd_term g Y hω ν hν,
    ff_clock_expand g 0, add_mul, Finset.sum_mul]

open Classical in
/-- The leading inverse slot divided by the retained denominator has the inverse of the formal clock. -/
private theorem ff_conj4 {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) :
    (fastBasePres g Y hω ν hν).flagEvaluation
        (fun y => fastSlotAt g y.1 (.leadInverse 0) trivial /
          ((g.leadingCoeff 0 : ℂ) * (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t))) =
      Ring.inverse (formalClock D (A.clockExpression 0)) := by
  have hden : ∀ (t : Fin (Fintype.card (FastSlotIndex g)))
      (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n),
      (fastPoleRatio g E).denominator t y.2 = fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 := by
    intro t y
    show fastThetaCoeff g (otherMixedClock 1) _ = _
    rw [ff_oc1]
  have hfun : (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      fastSlotAt g y.1 (.leadInverse 0) trivial /
        ((g.leadingCoeff 0 : ℂ) * (1 + ∑ t, (fastPoleRatio g E).denominator t y.2 * y.1 t))) =
      fun y => fastSlotAt g y.1 (.leadInverse 0) trivial *
        ((g.leadingCoeff 0 : ℂ) * (1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t))⁻¹ := by
    funext y
    simp only [hden, div_eq_mul_inv]
  refine (congrArg (fastBasePres g Y hω ν hν).flagEvaluation hfun).trans ?_
  have hsum : (fastBasePres g Y hω ν hν).SmallAnalytic
      (fun y => 1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t) :=
    ff_sa_add _ (ff_sa_const _ 1) (ff_sa_sum _ Finset.univ _ fun t _ =>
      ff_sa_mul _ (ff_sa_const _ _) (ff_sa_coord _ _))
  have hu : (fastBasePres g Y hω ν hν).SmallAnalytic
      (fun y => (g.leadingCoeff 0 : ℂ) * (1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t)) :=
    ff_sa_mul _ (ff_sa_const _ _) hsum
  obtain ⟨ρ0, hρ0, hbound⟩ := ff_norm_bound (fun t => fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1)
  have hleadne : (g.leadingCoeff 0 : ℂ) ≠ 0 := by exact_mod_cast (g.leading_pos 0).ne'
  have hne : ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : (Fin (fastBasePres g Y hω ν hν).count → ℂ) × ComplexSpace n,
      ‖y.1‖ < ρ →
        (g.leadingCoeff 0 : ℂ) * (1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t) ≠ 0 := by
    refine ⟨ρ0, hρ0, fun y hy => mul_ne_zero hleadne ?_⟩
    have h := hbound y.1 hy
    intro h0
    have h1 : ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t = -1 := by
      linear_combination h0
    rw [h1] at h
    norm_num at h
  obtain ⟨ρ, V, hρ, hV, hb, hA, hN⟩ := ff_inv_domain (fastBasePres g Y hω ν hν) hu hne
  have hv : (fastBasePres g Y hω ν hν).SmallAnalytic
      (fun y => ((g.leadingCoeff 0 : ℂ) * (1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t))⁻¹) :=
    ⟨ρ, V, hρ, hV, hb, fun y hy => (hA y hy).inv (hN y hy)⟩
  have hfg : ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      ∀ y ∈ Metric.ball (0 : Fin (fastBasePres g Y hω ν hν).count → ℂ) ρ ×ˢ V,
        (g.leadingCoeff 0 : ℂ) * (1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t) *
          ((g.leadingCoeff 0 : ℂ) * (1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t))⁻¹ = 1 :=
    ⟨ρ, V, hρ, hV, hb, fun y hy => mul_inv_cancel₀ (hN y hy)⟩
  have hX : (fastBasePres g Y hω ν hν).SmallAnalytic
      (fun y => fastSlotAt g y.1 (.leadInverse 0) trivial) :=
    ff_sa_coord _ _
  have hκ : flagConstant (b := b) m (fun _ => (((g.leadingCoeff 0)⁻¹ : ℝ) : ℂ)) *
      flagConstant (b := b) m (fun _ => ((g.leadingCoeff 0 : ℝ) : ℂ)) = 1 :=
    ff_const_inv_mul (g.leadingCoeff 0) (g.leading_pos 0).ne'
  have hu_eval : (fastBasePres g Y hω ν hν).flagEvaluation
      (fun y => (g.leadingCoeff 0 : ℂ) * (1 + ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * y.1 t)) =
      Ring.inverse (formalScale D (g.leadingNode 0)) * formalClock D (A.clockExpression 0) :=
    ((ff_eval_mul_const (fastBasePres g Y hω ν hν) (g.leadingCoeff 0 : ℂ) hsum).trans
      (congrArg (fun x : FlagArray m n b => flagConstant (b := b) m (fun _ => (g.leadingCoeff 0 : ℂ)) * x)
        (ff_theta_eval g Y hω ν hν 0))).trans (by
      calc _ = (flagConstant (b := b) m (fun _ => (((g.leadingCoeff 0)⁻¹ : ℝ) : ℂ)) *
              flagConstant (b := b) m (fun _ => (g.leadingCoeff 0 : ℂ))) *
              (Ring.inverse (formalScale D (g.leadingNode 0)) * formalClock D (A.clockExpression 0)) := by ring
        _ = _ := by rw [hκ, one_mul])
  have hX_eval := ff_leadInv_eval g Y hω ν hν 0
  have hunit : IsUnit (Ring.inverse (formalScale D (g.leadingNode 0))) :=
    isUnit_iff_exists.2 ⟨formalScale D (g.leadingNode 0), ff_scale_inv_mul _, by
      rw [mul_comm]; exact ff_scale_inv_mul _⟩
  have hri : Ring.inverse (Ring.inverse (formalScale D (g.leadingNode 0))) = formalScale D (g.leadingNode 0) :=
    ff_inverse_of_mul _ _ (by rw [mul_comm]; exact ff_scale_inv_mul _)
  refine ((fastBasePres g Y hω ν hν).flagEvaluation_mul hX hv).trans ?_
  refine (congrArg₂ (· * ·) hX_eval ((fastBasePres g Y hω ν hν).flagEvaluation_inverse hu hv hfg)).trans ?_
  refine (congrArg (fun x => Ring.inverse (formalScale D (g.leadingNode 0)) * Ring.inverse x) hu_eval).trans ?_
  rw [Ring.inverse_mul (Or.inl hunit), hri]
  calc Ring.inverse (formalScale D (g.leadingNode 0)) *
        (Ring.inverse (formalClock D (A.clockExpression 0)) * formalScale D (g.leadingNode 0))
      = Ring.inverse (formalClock D (A.clockExpression 0)) *
          (Ring.inverse (formalScale D (g.leadingNode 0)) * formalScale D (g.leadingNode 0)) := by ring
    _ = Ring.inverse (formalClock D (A.clockExpression 0)) := by rw [ff_scale_inv_mul, mul_one]

/-- A function of the ordinary inputs is small-analytic on an open set containing the base point. -/
private theorem ff_sa_ordinary {E : FlagChartExtension D} (P : FlagPresentation E) (h : ComplexSpace n → ℂ)
    {V : Set (ComplexSpace n)} (hV : IsOpen V) (hb : complexify b ∈ V) (hh : AnalyticOnNhd ℂ h V) :
    P.SmallAnalytic (fun y => h y.2) :=
  ⟨1, V, one_pos, hV, hb, fun y hy => (hh y.2 hy.2).comp analyticAt_snd⟩

/-- The ratio unit is analytic on the domain of the chart extension. -/
private theorem ff_ratio_analytic {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 1) :
    AnalyticOnNhd ℂ (fun w => g.ratioUnit E w) E.domain := by
  intro w hw
  unfold MixedUnbalancedGeometry.ratioUnit
  exact analyticAt_const.mul
    ((((E.background_analytic _ w hw).sub (E.background_analytic _ w hw)).sub
      (E.background_analytic _ w hw)).cexp)

/-- The ratio unit is nonzero. -/
private theorem ff_ratio_ne {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 1) (x : ComplexSpace n) : g.ratioUnit E x ≠ 0 := by
  unfold MixedUnbalancedGeometry.ratioUnit
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  exact Complex.ofReal_ne_zero.mpr (div_ne_zero (g.leading_pos 1).ne' (g.leading_pos 0).ne')

/-- The ratio unit at a real ordinary point is the constant `a_1/a_0` times the damped background factor. -/
private theorem ff_ratio_flag {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 1) :
    flagConstant (b := b) m (fun t => g.ratioUnit E (complexify t)) =
      flagConstant (b := b) m (fun _ => ((g.leadingCoeff 1 / g.leadingCoeff 0 : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun t => ((Real.exp (D.background t (g.leadingNode 1) -
          D.background t (g.leadingNode 0) - D.background t g.ratioNode) : ℝ) : ℂ)) := by
  have hd : AnalyticAt ℝ (fun t : Space n => D.background t (g.leadingNode 1) - D.background t (g.leadingNode 0)
      - D.background t g.ratioNode) b :=
    ((ff_bg_analytic (g.leadingNode 1)).sub (ff_bg_analytic (g.leadingNode 0))).sub (ff_bg_analytic g.ratioNode)
  have h3 : AnalyticAt ℝ (fun t : Space n => ((Real.exp (D.background t (g.leadingNode 1) -
      D.background t (g.leadingNode 0) - D.background t g.ratioNode) : ℝ) : ℂ)) b :=
    ff_analyticAt_exp hd
  have hc : flagConstant (b := b) m (fun t => g.ratioUnit E (complexify t)) =
      flagConstant (b := b) m (fun t => ((g.leadingCoeff 1 / g.leadingCoeff 0 : ℝ) : ℂ) *
        ((Real.exp (D.background t (g.leadingNode 1) - D.background t (g.leadingNode 0) -
          D.background t g.ratioNode) : ℝ) : ℂ)) := by
    apply ff_const_ball (E := E) m (f := fun w => g.ratioUnit E w)
    intro t ht
    show ((g.leadingCoeff 1 / g.leadingCoeff (otherMixedClock 1) : ℝ) : ℂ) *
        Complex.exp (E.background (complexify t) (g.leadingNode 1) -
          E.background (complexify t) (g.leadingNode (otherMixedClock 1)) -
          E.background (complexify t) g.ratioNode) = _
    rw [ff_oc1, E.real_agreement t ht, E.real_agreement t ht, E.real_agreement t ht,
      Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_sub]
  rw [hc]
  exact ff_const_mul m analyticAt_const h3

/-- The inverse of a formal scale is a unit. -/
private theorem ff_ri_unit (i : Fin m) : IsUnit (Ring.inverse (formalScale D i)) :=
  isUnit_iff_exists.2 ⟨formalScale D i, ff_scale_inv_mul i, by rw [mul_comm]; exact ff_scale_inv_mul i⟩

open Classical in
/-- The inverse slot of the retained ratio evaluates to the inverse of the ratio scale. -/
private theorem ff_inv_eval {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A d) (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) :
    (fastBasePres g Y hω ν hν).flagEvaluation (fun y => fastSlotAt g y.1 .inverse trivial) =
      Ring.inverse (formalScale D g.ratioNode) := by
  rw [ff_slot_eval g Y hω ν hν .inverse trivial, ff_scale_inverse]
  congr 1
  apply ff_const_ball (E := E) m (f := fun w => fastSlotFactor g Y ω ν .inverse w)
  intro t ht
  show Complex.exp (-E.background (complexify t) g.ratioNode) = _
  rw [E.real_agreement t ht, Complex.ofReal_exp, Complex.ofReal_neg]

/-- The logarithmic row tie of the retained ratio: the inverse scales of the ratio and of the two leading
nodes satisfy `RI(Z_k) RI(Z_0) = RI(Z_1) E_1` with `E_1 = e^{B_1 - B_0 - B_k}`. -/
private theorem ff_log_tie {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    Ring.inverse (formalScale D g.ratioNode) * Ring.inverse (formalScale D (g.leadingNode 0)) =
      Ring.inverse (formalScale D (g.leadingNode 1)) *
        flagConstant (b := b) m (fun t => ((Real.exp (D.background t (g.leadingNode 1) -
          D.background t (g.leadingNode 0) - D.background t g.ratioNode) : ℝ) : ℂ)) := by
  have hT := g.log_row_tie
  have ho : otherMixedClock (1 : Fin 2) = 0 := ff_oc1
  rw [ho] at hT
  rw [ff_scale_inverse g.ratioNode, ff_scale_inverse (g.leadingNode 0), ff_scale_inverse (g.leadingNode 1),
    hT]
  have h1 : AnalyticAt ℝ (fun t : Space n => ((Real.exp (-D.background t g.ratioNode) : ℝ) : ℂ)) b :=
    ff_analyticAt_exp (ff_bg_analytic g.ratioNode).neg
  have h0 : AnalyticAt ℝ (fun t : Space n => ((Real.exp (-D.background t (g.leadingNode 0)) : ℝ) : ℂ)) b :=
    ff_analyticAt_exp (ff_bg_analytic (g.leadingNode 0)).neg
  have h2 : AnalyticAt ℝ (fun t : Space n => ((Real.exp (-D.background t (g.leadingNode 1)) : ℝ) : ℂ)) b :=
    ff_analyticAt_exp (ff_bg_analytic (g.leadingNode 1)).neg
  have hd : AnalyticAt ℝ (fun t : Space n => D.background t (g.leadingNode 1) - D.background t (g.leadingNode 0)
      - D.background t g.ratioNode) b :=
    ((ff_bg_analytic (g.leadingNode 1)).sub (ff_bg_analytic (g.leadingNode 0))).sub (ff_bg_analytic g.ratioNode)
  have h3 : AnalyticAt ℝ (fun t : Space n => ((Real.exp (D.background t (g.leadingNode 1) -
      D.background t (g.leadingNode 0) - D.background t g.ratioNode) : ℝ) : ℂ)) b :=
    ff_analyticAt_exp hd
  have hfun : (fun t : Space n => ((Real.exp (-D.background t g.ratioNode) : ℝ) : ℂ) *
      ((Real.exp (-D.background t (g.leadingNode 0)) : ℝ) : ℂ)) =
      fun t => ((Real.exp (-D.background t (g.leadingNode 1)) : ℝ) : ℂ) *
        ((Real.exp (D.background t (g.leadingNode 1) - D.background t (g.leadingNode 0) -
          D.background t g.ratioNode) : ℝ) : ℂ) := by
    funext t
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hCC : flagConstant (b := b) m (fun t => ((Real.exp (-D.background t g.ratioNode) : ℝ) : ℂ)) *
      flagConstant (b := b) m (fun t => ((Real.exp (-D.background t (g.leadingNode 0)) : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun t => ((Real.exp (-D.background t (g.leadingNode 1)) : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun t => ((Real.exp (D.background t (g.leadingNode 1) -
          D.background t (g.leadingNode 0) - D.background t g.ratioNode) : ℝ) : ℂ)) := by
    rw [← ff_const_mul m h1 h0, hfun, ff_const_mul m h2 h3]
  have hM : flagMonomial (b := b) m (F.coefficient (g.leadingNode 0) + F.coefficient g.ratioNode) =
      flagMonomial (b := b) m (F.coefficient g.ratioNode) * flagMonomial (b := b) m (F.coefficient (g.leadingNode 0)) := by
    rw [ff_monomial_mul, add_comm]
  rw [hM]
  linear_combination (flagMonomial (b := b) m (F.coefficient g.ratioNode) *
    flagMonomial (b := b) m (F.coefficient (g.leadingNode 0))) * hCC

/-- The final identity of the retained ratio, in an abstract commutative ring. -/
private theorem ff_alg_final {R : Type*} [CommRing R] (RIk RI0 RI1 FC0 FC1 κ0 κ1 A1 E1 : R)
    (hlog : RIk * RI0 = RI1 * E1) (hκ0 : IsUnit κ0) (hκ1 : κ1 * A1 = 1) (hRIk : IsUnit RIk) (hRI0 : IsUnit RI0) :
    RIk * (κ0 * (RI0 * FC0)) * Ring.inverse (κ0 * A1 * E1 * (κ1 * (RI1 * FC1))) =
      FC0 * Ring.inverse FC1 := by
  have hprod : κ0 * A1 * E1 * (κ1 * (RI1 * FC1)) = (κ0 * E1 * RI1) * FC1 := by
    linear_combination (κ0 * E1 * RI1 * FC1) * hκ1
  have ha_eq : κ0 * E1 * RI1 = κ0 * (RIk * RI0) := by
    rw [hlog]
    ring
  have ha : IsUnit (κ0 * E1 * RI1) := by
    rw [ha_eq]
    exact hκ0.mul (hRIk.mul hRI0)
  rw [hprod, Ring.inverse_mul (Or.inl ha)]
  have hmc := Ring.mul_inverse_cancel _ ha
  calc RIk * (κ0 * (RI0 * FC0)) * (Ring.inverse FC1 * Ring.inverse (κ0 * E1 * RI1))
      = (κ0 * (RIk * RI0)) * FC0 * Ring.inverse FC1 * Ring.inverse (κ0 * E1 * RI1) := by ring
    _ = (κ0 * E1 * RI1) * FC0 * Ring.inverse FC1 * Ring.inverse (κ0 * E1 * RI1) := by rw [← ha_eq]
    _ = FC0 * Ring.inverse FC1 * ((κ0 * E1 * RI1) * Ring.inverse (κ0 * E1 * RI1)) := by ring
    _ = FC0 * Ring.inverse FC1 := by rw [hmc, mul_one]

open Classical in
/-- The inverse of the retained ratio has the formal quotient of the two clocks. -/
private theorem ff_conj5 {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 1) (Y : MixedChartData A E) {ω : ℝ} (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) :
    (fastBasePres g Y hω ν hν).flagEvaluation (fun y => ((fastPoleRatio g E).value y)⁻¹) =
      formalClock D (A.clockExpression 0) * Ring.inverse (formalClock D (A.clockExpression 1)) := by
  have hfun : ∀ y : (Fin (fastBasePres g Y hω ν hν).count → ℂ) × ComplexSpace n,
      ((fastPoleRatio g E).value y)⁻¹ =
        (fastSlotAt g y.1 .inverse trivial *
          (1 + ∑ t, fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1 * y.1 t)) *
        (g.ratioUnit E y.2 * (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t))⁻¹ := by
    intro y
    show (g.ratioUnit E y.2 * (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t) /
      (fastSlotAt g y.1 .inverse trivial *
        (1 + ∑ t, fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1 * y.1 t)))⁻¹ = _
    rw [inv_div, div_eq_mul_inv]
  refine (congrArg (fastBasePres g Y hω ν hν).flagEvaluation (funext hfun)).trans ?_
  have hK : (fastBasePres g Y hω ν hν).SmallAnalytic (fun y => fastSlotAt g y.1 .inverse trivial) :=
    ff_sa_coord _ _
  have hD0 : (fastBasePres g Y hω ν hν).SmallAnalytic
      (fun y => 1 + ∑ t, fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1 * y.1 t) :=
    ff_sa_add _ (ff_sa_const _ 1) (ff_sa_sum _ Finset.univ _ fun t _ =>
      ff_sa_mul _ (ff_sa_const _ _) (ff_sa_coord _ _))
  have hN1 : (fastBasePres g Y hω ν hν).SmallAnalytic
      (fun y => 1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t) :=
    ff_sa_add _ (ff_sa_const _ 1) (ff_sa_sum _ Finset.univ _ fun t _ =>
      ff_sa_mul _ (ff_sa_const _ _) (ff_sa_coord _ _))
  have hb : complexify b ∈ E.domain := E.ball_domain b (Metric.mem_ball_self E.radius_positive)
  have hU : (fastBasePres g Y hω ν hν).SmallAnalytic (fun y => g.ratioUnit E y.2) :=
    ff_sa_ordinary _ (fun w => g.ratioUnit E w) E.domain_open hb (ff_ratio_analytic g)
  have hUN : (fastBasePres g Y hω ν hν).SmallAnalytic
      (fun y => g.ratioUnit E y.2 * (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t)) :=
    ff_sa_mul _ hU hN1
  obtain ⟨ρ0, hρ0, hbound⟩ := ff_norm_bound (fun t => fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1)
  have hne : ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : (Fin (fastBasePres g Y hω ν hν).count → ℂ) × ComplexSpace n,
      ‖y.1‖ < ρ → g.ratioUnit E y.2 * (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t) ≠ 0 := by
    refine ⟨ρ0, hρ0, fun y hy => mul_ne_zero (ff_ratio_ne g _) ?_⟩
    intro h0
    have h := hbound y.1 hy
    have h1 : ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t = -1 := by
      linear_combination h0
    rw [h1] at h
    norm_num at h
  obtain ⟨ρ, V, hρ, hV, hb', hA, hN⟩ := ff_inv_domain (fastBasePres g Y hω ν hν) hUN hne
  have hgInv : (fastBasePres g Y hω ν hν).SmallAnalytic
      (fun y => (g.ratioUnit E y.2 * (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t))⁻¹) :=
    ⟨ρ, V, hρ, hV, hb', fun y hy => (hA y hy).inv (hN y hy)⟩
  have hfg : ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      ∀ y ∈ Metric.ball (0 : Fin (fastBasePres g Y hω ν hν).count → ℂ) ρ ×ˢ V,
        (g.ratioUnit E y.2 * (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t)) *
          (g.ratioUnit E y.2 * (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t))⁻¹ = 1 :=
    ⟨ρ, V, hρ, hV, hb', fun y hy => mul_inv_cancel₀ (hN y hy)⟩
  have hKD0 : (fastBasePres g Y hω ν hν).SmallAnalytic
      (fun y => fastSlotAt g y.1 .inverse trivial *
        (1 + ∑ t, fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1 * y.1 t)) :=
    ff_sa_mul _ hK hD0
  have hD0_eval : (fastBasePres g Y hω ν hν).flagEvaluation
      (fun y => 1 + ∑ t, fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t).1 * y.1 t) =
      flagConstant (b := b) m (fun _ => (((g.leadingCoeff 0)⁻¹ : ℝ) : ℂ)) *
        (Ring.inverse (formalScale D (g.leadingNode 0)) * formalClock D (A.clockExpression 0)) := by
    rw [ff_oc1]
    exact ff_theta_eval g Y hω ν hν 0
  have hU_eval : (fastBasePres g Y hω ν hν).flagEvaluation (fun y => g.ratioUnit E y.2) =
      flagConstant (b := b) m (fun _ => ((g.leadingCoeff 1 / g.leadingCoeff 0 : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun t => ((Real.exp (D.background t (g.leadingNode 1) -
          D.background t (g.leadingNode 0) - D.background t g.ratioNode) : ℝ) : ℂ)) :=
    ((fastBasePres g Y hω ν hν).flagEvaluation_ordinary (h := fun w => g.ratioUnit E w) E.domain_open hb
      (ff_ratio_analytic g)).trans (ff_ratio_flag g)
  have hκ0 : flagConstant (b := b) m (fun _ => (((g.leadingCoeff 0)⁻¹ : ℝ) : ℂ)) *
      flagConstant (b := b) m (fun _ => ((g.leadingCoeff 0 : ℝ) : ℂ)) = 1 :=
    ff_const_inv_mul (g.leadingCoeff 0) (g.leading_pos 0).ne'
  have hκ1 : flagConstant (b := b) m (fun _ => (((g.leadingCoeff 1)⁻¹ : ℝ) : ℂ)) *
      flagConstant (b := b) m (fun _ => ((g.leadingCoeff 1 : ℝ) : ℂ)) = 1 :=
    ff_const_inv_mul (g.leadingCoeff 1) (g.leading_pos 1).ne'
  have hκ0u : IsUnit (flagConstant (b := b) m (fun _ => (((g.leadingCoeff 0)⁻¹ : ℝ) : ℂ))) :=
    isUnit_iff_exists.2 ⟨_, hκ0, by rw [mul_comm]; exact hκ0⟩
  rw [(fastBasePres g Y hω ν hν).flagEvaluation_mul hKD0 hgInv,
    (fastBasePres g Y hω ν hν).flagEvaluation_mul hK hD0,
    (fastBasePres g Y hω ν hν).flagEvaluation_inverse hUN hgInv hfg,
    (fastBasePres g Y hω ν hν).flagEvaluation_mul hU hN1, ff_inv_eval g Y hω ν hν, hD0_eval, hU_eval,
    ff_theta_eval g Y hω ν hν 1, ff_const_scale_div (g.leadingCoeff 1) (g.leadingCoeff 0)]
  exact ff_alg_final _ _ _ _ _ _ _ _ _ (ff_log_tie g) hκ0u hκ1 (ff_ri_unit _) (ff_ri_unit _)

/-- The complexified layout of a real argument is the layout direction of that argument. -/
private theorem ff_layout_complexify {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (y : Space a) : mixedComplexLayout C (complexify y) = mixedDirection (C.layout y) := by
  classical
  have hdecomp : y = ∑ j : Fin a, y j • (Pi.single j 1 : Space a) := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using (Finset.univ_sum_single y).symm
  have hlayout : C.layout y = ∑ j : Fin a, y j • C.layout (Pi.single j 1) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul]
  ext <;>
    simp only [mixedComplexLayout, mixedDirection, complexify, hlayout, Finset.sum_apply,
      Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Complex.real_smul,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]

/-- The mixed complex layout is analytic. -/
private theorem ff_layout_analytic {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (y : ComplexSpace a) : AnalyticAt ℂ (mixedComplexLayout C) y := by
  let term (j : Fin a) : ComplexSpace a →L[ℂ] (ℂ × ℂ) × MixedCoefficientPoint S :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a => ℂ) j).smulRight
      (mixedDirection (C.layout (Pi.single j 1)))
  have hsum : AnalyticAt ℂ (fun z => ∑ j, (term j) z) y :=
    Finset.analyticAt_fun_sum _ fun j _ => (term j).analyticAt y
  have heq : (fun z => ∑ j, (term j) z) = mixedComplexLayout C := by
    funext z
    simp [term, mixedComplexLayout, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  exact heq ▸ hsum

/-- The flag evaluation of a function of the coefficient point is the constant array of its values along
the bounded arguments. -/
private theorem ff_conj6 {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) {ω : ℝ}
    (hω : 0 < ω) (ν : ℝ) (hν : 0 ≤ ν) (f : MixedCoefficientPoint S → ℂ)
    (hf : AnalyticAt ℂ f (fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ)))) :
    (fastBasePres g (fastChartData A) hω ν hν).flagEvaluation
        (fun y => f (fastCoefficientPoint (fastChartData A) y.2)) =
      flagConstant (b := b) m fun t => f (mixedKernelPoint C (A.boundedArguments t)) := by
  have hdom : ∀ j : Fin a, complexify b ∈ ((fastChartData A).bounded j).domain := fun j =>
    ((fastChartData A).bounded j).ball_domain b (Metric.mem_ball_self (fastExtension D).radius_positive)
  have hvals : AnalyticAt ℂ (fun w : ComplexSpace n => fun j : Fin a => ((fastChartData A).bounded j).value w)
      (complexify b) :=
    analyticAt_pi_iff.mpr fun j => ((fastChartData A).bounded j).analytic _ (hdom j)
  have hF : AnalyticAt ℂ (fastCoefficientPoint (fastChartData A)) (complexify b) :=
    analyticAt_snd.comp ((ff_layout_analytic C _).comp hvals)
  have hh0 : AnalyticAt ℂ (fun w => f (fastCoefficientPoint (fastChartData A) w)) (complexify b) :=
    hf.comp hF
  refine ((fastBasePres g (fastChartData A) hω ν hν).flagEvaluation_ordinary
    (h := fun w => f (fastCoefficientPoint (fastChartData A) w))
    (isOpen_analyticAt ℂ (fun w => f (fastCoefficientPoint (fastChartData A) w))) hh0 (fun w hw => hw)).trans ?_
  apply ff_const_ball (E := fastExtension D) m (f := fun w => f (fastCoefficientPoint (fastChartData A) w))
  intro t ht
  show f (fastCoefficientPoint (fastChartData A) (complexify t)) = f (mixedKernelPoint C (A.boundedArguments t))
  congr 1
  show (mixedComplexLayout C (fun j => ((fastChartData A).bounded j).value (complexify t))).2 = _
  have hvals' : (fun j => ((fastChartData A).bounded j).value (complexify t)) =
      complexify (A.boundedArguments t) :=
    funext fun j => ((fastChartData A).bounded j).real_agreement t ht
  rw [hvals', ff_layout_complexify]
  rfl

/- Proof sketch. Source: `08-mixed.tex:105–127` (the clocks `R = a_R Z_n (1 + θ_R)`, `P = a_P Z_i (1 + θ_P)`, the ratio
`C = P/R`), `:1009–1016` (`D = e^{-ωL}`, `L·D` as a sum of its summands), `07-regular.tex:433–509`. Mirror
`layer_flagEvaluation` (OneRateLayers/Pending/LayerEvaluation.lean:1298 and its sketch). Write
`P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν`, `Y := fastChartData A`, `E := fastExtension D`. Germs of
functions agreeing on a real neighbourhood of `b` are equal; on the real ball the chart backgrounds are the real ones
(`FlagChartExtension.real_agreement`) and the chart clocks and bounded arguments their real parts (`real_agreement` of
`Y.clock`, `Y.bounded`). Every node of a primary clock is dependent, so `formalScale D l = flagMonomial (-F_l) * e^{B_l}`
and `formalClock D (A.clockExpression c) = ∑_l a_l formalScale l + R_c` (`formalClock`, `A.clockExpression c` is primary,
`g.primary_eq`).
(1) `flagEvaluation_coordinate` for the shift slot (exponent `ω • clockRow 0`, factor `exp (-ω R_0)`) is
`formalDecayRate D (A.clockExpression 0) ω` (`formalDecayRate`, `.primary`).
(2) `fastLDValue` is the sum of the `shiftNode l` slots (`a_l Z_l D`, only `a_l ≠ 0`) and the `shiftOrdinary` slot
(`R_0 D`): `flagEvaluation_add`, `_coordinate`; `flagMonomial (ω a - F_l) * e^{B_l - ω R_0} = formalScale l * formalDecayRate`.
(3) The charge slot (`ν ≠ 0`: exponent `ν • clockRow 1`, factor `exp (-ν R_1)`) is `formalDecayRate D (A.clockExpression 1) ν`.
(4) `1 + θ_L`: `flagEvaluation_add/_mul/_ordinary/_coordinate` give `formalClock (L) * Ring.inverse (a_n formalScale n)`
(`thetaNode 0 l = Z_l / Z_n`, `thetaOrdinary 0 = R_0 / Z_n`, coefficients `fastThetaCoeff`); `leadInverse 0` is
`Ring.inverse (formalScale n)`; `flagEvaluation_inverse` for the quotient: `Ring.inverse (formalClock L)`.
(5) `h = y_inv (1 + θ_L) / (unit (1 + θ_W))` where the denominators do not vanish near zero slots (`κ`-free: at zero slots
both corrections are `0` and `unit ≠ 0`); `y_inv = Ring.inverse (formalScale k)`, `unit = (a_i / a_n) e^{B_i - B_n - B_k}`
(`ratioUnit`), and `g.log_row_tie` gives `formalScale i = formalScale n * formalScale k * e^{B_i - B_n - B_k}`; hence
`formalClock L * Ring.inverse (formalClock W)`. The field inverse `(value y)⁻¹` equals this quotient also at `y_inv = 0` (both `0`).
(6) `flagEvaluation_ordinary`; at real points `fastCoefficientPoint Y (complexify t) = mixedKernelPoint C (A.boundedArguments t)`
(linearity of `mixedComplexLayout` and the real agreement of the bounded arguments). -/
/-- The flag evaluations of the damping argument, of `L·D`, of the charge argument, of `1/L` and of the inverse retained
ratio are the formal arrays `e^{-ωL}`, `L e^{-ωL}`, `e^{-νW}`, `L⁻¹` and `L W⁻¹`; an analytic function of the coefficient
point evaluates to the germ of its value at the bounded arguments. Source: `08-mixed.tex:105–127,1009–1016`;
`07-regular.tex:433–509`. -/
theorem fast_flagEvaluation (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).flagEvaluation
        (fun y => fastSlotAt g y.1 .shift trivial) =
      formalDecayRate D (A.clockExpression 0) (fastOmega S : ℝ) ∧
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).flagEvaluation (fun y => fastLDValue g y.1) =
      formalClock D (A.clockExpression 0) * formalDecayRate D (A.clockExpression 0) (fastOmega S : ℝ) ∧
    (ν ≠ 0 → (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).flagEvaluation
        (fun y => fastSlotAt g y.1 .charge trivial) = formalDecayRate D (A.clockExpression 1) ν) ∧
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).flagEvaluation
        (fun y => fastSlotAt g y.1 (.leadInverse 0) trivial /
          ((g.leadingCoeff 0 : ℂ) * (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t y.2 * y.1 t))) =
      Ring.inverse (formalClock D (A.clockExpression 0)) ∧
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).flagEvaluation
        (fun y => ((fastPoleRatio g (fastExtension D)).value y)⁻¹) =
      formalClock D (A.clockExpression 0) * Ring.inverse (formalClock D (A.clockExpression 1)) ∧
    ∀ f : MixedCoefficientPoint S → ℂ,
      AnalyticAt ℂ f (fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ))) →
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).flagEvaluation
          (fun y => f (fastCoefficientPoint (fastChartData A) y.2)) =
        flagConstant m fun t => f (mixedKernelPoint C (A.boundedArguments t)) := by
  refine ⟨ff_conj1 g (fastChartData A) (fastOmega_pos S) ν hν,
    ff_conj2 g (fastChartData A) (fastOmega_pos S) ν hν,
    fun hν0 => ff_conj3 g (fastChartData A) (fastOmega_pos S) ν hν hν0,
    ff_conj4 g (fastChartData A) (fastOmega_pos S) ν hν, ff_conj5 g (fastChartData A) (fastOmega_pos S) ν hν,
    fun f hf => ff_conj6 g (fastOmega_pos S) ν hν f hf⟩

end Hilbert16.MixedLayers

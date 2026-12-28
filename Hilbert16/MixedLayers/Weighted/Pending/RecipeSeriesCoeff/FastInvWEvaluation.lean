import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.MixedLayers.Weighted.Pending.FastFlagEvaluation
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagEvaluationAdd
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
# The flag evaluation of the fast slot `1/W`
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-! ### Helper lemmas for the flag evaluation of the retained inverse slots -/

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

private theorem ff_clock_real {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A d) (Y : MixedChartData A E) (c : Fin 2)
    {t : Space n} (ht : t ∈ Metric.ball b E.radius) :
    (Y.clock c).value (complexify t) = (((A.primary (g.primaryIndex c)).ordinary.value t : ℝ) : ℂ) := by
  rw [(Y.clock c).real_agreement t ht, g.primary_eq c]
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

/-- The formal clock of a primary clock, expanded in the scales. -/
private theorem ff_clock_expand {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) :
    formalClock D (A.clockExpression c) =
      (∑ j : Fin m, flagConstant (b := b) m (fun _ => ((A.primary (g.primaryIndex c)).coefficient j : ℂ)) *
          formalScale D j) +
        flagConstant (b := b) m (fun t => ((A.primary (g.primaryIndex c)).ordinary.value t : ℂ)) := by
  rw [g.primary_eq c]
  rfl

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

/-- The flag evaluation of the inverse leading slot of `W` over its retained correction is the inverse of the formal
clock `W`. Source: `08-mixed.tex:105–127`; `07-regular.tex:433–509`. -/
theorem fast_flagEvaluation_invW {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (ν : ℝ) (hν : 0 ≤ ν) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).flagEvaluation (fastInvWSlot g (fastExtension D)) =
      Ring.inverse (formalClock D (A.clockExpression 1)) := by
  have hfun : fastInvWSlot g (fastExtension D) =
      fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        fastSlotAt g y.1 (.leadInverse 1) trivial *
          ((g.leadingCoeff 1 : ℂ) * (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t))⁻¹ := by
    funext y
    unfold fastInvWSlot
    exact div_eq_mul_inv _ _
  refine (congrArg (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).flagEvaluation hfun).trans ?_
  have hsum : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).SmallAnalytic
      (fun y => 1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t) :=
    ff_sa_add _ (ff_sa_const _ 1) (ff_sa_sum _ Finset.univ _ fun t _ =>
      ff_sa_mul _ (ff_sa_const _ _) (ff_sa_coord _ _))
  have hu : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).SmallAnalytic
      (fun y => (g.leadingCoeff 1 : ℂ) * (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t)) :=
    ff_sa_mul _ (ff_sa_const _ _) hsum
  obtain ⟨ρ0, hρ0, hbound⟩ := ff_norm_bound (fun t => fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1)
  have hleadne : (g.leadingCoeff 1 : ℂ) ≠ 0 := by exact_mod_cast (g.leading_pos 1).ne'
  have hne : ∃ ρ : ℝ, 0 < ρ ∧ ∀ y : (Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → ℂ) ×
      ComplexSpace n, ‖y.1‖ < ρ →
        (g.leadingCoeff 1 : ℂ) * (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t) ≠ 0 := by
    refine ⟨ρ0, hρ0, fun y hy => mul_ne_zero hleadne ?_⟩
    have h := hbound y.1 hy
    intro h0
    have h1 : ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t = -1 := by
      linear_combination h0
    rw [h1] at h
    norm_num at h
  obtain ⟨ρ, V, hρ, hV, hb, hA, hN⟩ :=
    ff_inv_domain (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν) hu hne
  have hv : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).SmallAnalytic
      (fun y => ((g.leadingCoeff 1 : ℂ) * (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t))⁻¹) :=
    ⟨ρ, V, hρ, hV, hb, fun y hy => (hA y hy).inv (hN y hy)⟩
  have hfg : ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      ∀ y ∈ Metric.ball (0 : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → ℂ) ρ ×ˢ V,
        (g.leadingCoeff 1 : ℂ) * (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t) *
          ((g.leadingCoeff 1 : ℂ) * (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t))⁻¹ = 1 :=
    ⟨ρ, V, hρ, hV, hb, fun y hy => mul_inv_cancel₀ (hN y hy)⟩
  have hX : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).SmallAnalytic
      (fun y => fastSlotAt g y.1 (.leadInverse 1) trivial) :=
    ff_sa_coord _ _
  have hκ : flagConstant (b := b) m (fun _ => (((g.leadingCoeff 1)⁻¹ : ℝ) : ℂ)) *
      flagConstant (b := b) m (fun _ => ((g.leadingCoeff 1 : ℝ) : ℂ)) = 1 :=
    ff_const_inv_mul (g.leadingCoeff 1) (g.leading_pos 1).ne'
  have hu_eval : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).flagEvaluation
      (fun y => (g.leadingCoeff 1 : ℂ) * (1 + ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * y.1 t)) =
      Ring.inverse (formalScale D (g.leadingNode 1)) * formalClock D (A.clockExpression 1) :=
    ((ff_eval_mul_const (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν) (g.leadingCoeff 1 : ℂ) hsum).trans
      (congrArg (fun x : FlagArray m n b => flagConstant (b := b) m (fun _ => (g.leadingCoeff 1 : ℂ)) * x)
        (ff_theta_eval g (fastChartData A) (fastOmega_pos S) ν hν 1))).trans (by
      calc _ = (flagConstant (b := b) m (fun _ => (((g.leadingCoeff 1)⁻¹ : ℝ) : ℂ)) *
              flagConstant (b := b) m (fun _ => (g.leadingCoeff 1 : ℂ))) *
              (Ring.inverse (formalScale D (g.leadingNode 1)) * formalClock D (A.clockExpression 1)) := by ring
        _ = _ := by rw [hκ, one_mul])
  have hX_eval := ff_leadInv_eval g (fastChartData A) (fastOmega_pos S) ν hν 1
  have hunit : IsUnit (Ring.inverse (formalScale D (g.leadingNode 1))) :=
    isUnit_iff_exists.2 ⟨formalScale D (g.leadingNode 1), ff_scale_inv_mul _, by
      rw [mul_comm]; exact ff_scale_inv_mul _⟩
  have hri : Ring.inverse (Ring.inverse (formalScale D (g.leadingNode 1))) = formalScale D (g.leadingNode 1) :=
    ff_inverse_of_mul _ _ (by rw [mul_comm]; exact ff_scale_inv_mul _)
  refine ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).flagEvaluation_mul hX hv).trans ?_
  refine (congrArg₂ (· * ·) hX_eval
    ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).flagEvaluation_inverse hu hv hfg)).trans ?_
  refine (congrArg (fun x => Ring.inverse (formalScale D (g.leadingNode 1)) * Ring.inverse x) hu_eval).trans ?_
  rw [Ring.inverse_mul (Or.inl hunit), hri]
  calc Ring.inverse (formalScale D (g.leadingNode 1)) *
        (Ring.inverse (formalClock D (A.clockExpression 1)) * formalScale D (g.leadingNode 1))
      = Ring.inverse (formalClock D (A.clockExpression 1)) *
          (Ring.inverse (formalScale D (g.leadingNode 1)) * formalScale D (g.leadingNode 1)) := by ring
    _ = Ring.inverse (formalClock D (A.clockExpression 1)) := by rw [ff_scale_inv_mul, mul_one]

end Hilbert16.MixedLayers

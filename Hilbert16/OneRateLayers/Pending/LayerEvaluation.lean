import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerLeafBridge
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.FlagEvaluationAdd
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoeff
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoordinate
import Hilbert16.OneRateLayers.Pending.FlagEvaluationInverse
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
import Hilbert16.OneRateLayers.Pending.LayerClockPrimary
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# Flag evaluations of the layer arguments
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {E : FlagChartExtension D}

/-! ### Germs at the base point -/

private theorem lf_germ_congr {g₁ g₂ : Space n → ℂ} (h : g₁ =ᶠ[nhds b] g₂) :
    ordinaryGermAt b g₁ = ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  by_cases h₁ : AnalyticAt ℝ g₁ b
  · have h₂ : AnalyticAt ℝ g₂ b := h₁.congr h
    rw [dif_pos h₁, dif_pos h₂]
    exact (ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 h
  · have h₂ : ¬AnalyticAt ℝ g₂ b := fun h₂ => h₁ (h₂.congr h.symm)
    rw [dif_neg h₁, dif_neg h₂]

private theorem lf_germ_mul {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t * g₂ t) = ordinaryGermAt b g₁ * ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t * g₂ t) b := h₁.mul h₂
  rw [dif_pos h₁, dif_pos h₂, dif_pos h₃]
  rfl

private theorem lf_germ_one : ordinaryGermAt b (fun _ => (1 : ℂ)) = 1 := by
  dsimp [ordinaryGermAt]
  rw [dif_pos analyticAt_const]
  apply Subtype.ext
  rfl

private theorem lf_germ_zero : ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  unfold ordinaryGermAt
  rw [dif_pos analyticAt_const]
  rfl

/-! ### Constant arrays -/

private theorem lf_const_congr (m : ℕ) {g₁ g₂ : Space n → ℂ} (h : g₁ =ᶠ[nhds b] g₂) :
    flagConstant (b := b) m g₁ = flagConstant (b := b) m g₂ := by
  unfold flagConstant
  rw [lf_germ_congr h]

private theorem lf_const_mul (m : ℕ) {g₁ g₂ : Space n → ℂ} (h₁ : AnalyticAt ℝ g₁ b)
    (h₂ : AnalyticAt ℝ g₂ b) :
    flagConstant (b := b) m (fun t => g₁ t * g₂ t) =
      flagConstant (b := b) m g₁ * flagConstant (b := b) m g₂ := by
  unfold flagConstant
  rw [lf_germ_mul h₁ h₂, map_mul]

private theorem lf_const_one (m : ℕ) :
    flagConstant (b := b) m (fun _ => (1 : ℂ)) = (1 : FlagArray m n b) := by
  unfold flagConstant
  rw [lf_germ_one, map_one]

private theorem lf_const_zero (m : ℕ) :
    flagConstant (b := b) m (fun _ => (0 : ℂ)) = (0 : FlagArray m n b) := by
  unfold flagConstant
  rw [lf_germ_zero, map_zero]

/-! ### Shift monomials -/

private theorem lf_exp_add (m : ℕ) (x y : Space m) :
    exponentOfCoordinates m (x + y) = exponentOfCoordinates m x + exponentOfCoordinates m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show toLex ((x + y) 0, exponentOfCoordinates m (Fin.tail (x + y)))
      = toLex (x 0, exponentOfCoordinates m (Fin.tail x))
        + toLex (y 0, exponentOfCoordinates m (Fin.tail y))
    rw [show Fin.tail (x + y) = Fin.tail x + Fin.tail y from rfl, ih]
    rfl

private theorem lf_monomial_mul (m : ℕ) (x y : Space m) :
    flagMonomial (b := b) m x * flagMonomial (b := b) m y = flagMonomial (b := b) m (x + y) := by
  unfold flagMonomial
  rw [lf_exp_add, CoefficientArray.monomial_mul]

private theorem lf_monomial_zero (m : ℕ) : flagMonomial (b := b) m (0 : Space m) = 1 := by
  unfold flagMonomial
  rw [exponentOfCoordinates_zero]
  exact CoefficientArray.monomial_zero

/-! ### Small analyticity is closed under the operations of the presentation -/

private theorem lf_sa_const (P : FlagPresentation E) (c : ℂ) : P.SmallAnalytic (fun _ => c) :=
  ⟨1, Set.univ, one_pos, isOpen_univ, Set.mem_univ _, fun _ _ => analyticAt_const⟩

private theorem lf_sa_coord (P : FlagPresentation E) (t : Fin P.count) :
    P.SmallAnalytic (fun y => y.1 t) :=
  ⟨1, Set.univ, one_pos, isOpen_univ, Set.mem_univ _, fun y _ => analyticAt_pi_iff.mp analyticAt_fst t⟩

private theorem lf_sa_ordinary (P : FlagPresentation E) (h : ComplexSpace n → ℂ) {V : Set (ComplexSpace n)}
    (hV : IsOpen V) (hb : complexify b ∈ V) (hh : AnalyticOnNhd ℂ h V) :
    P.SmallAnalytic (fun y => h y.2) :=
  ⟨1, V, one_pos, hV, hb, fun y hy => (hh y.2 hy.2).comp analyticAt_snd⟩

private theorem lf_sa_join (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) :
    ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      AnalyticOnNhd ℂ f (Metric.ball 0 ρ ×ˢ V) ∧ AnalyticOnNhd ℂ g (Metric.ball 0 ρ ×ˢ V) := by
  obtain ⟨ρ₁, V₁, hρ₁, hV₁, hb₁, hf'⟩ := hf
  obtain ⟨ρ₂, V₂, hρ₂, hV₂, hb₂, hg'⟩ := hg
  refine ⟨min ρ₁ ρ₂, V₁ ∩ V₂, lt_min hρ₁ hρ₂, hV₁.inter hV₂, ⟨hb₁, hb₂⟩, ?_, ?_⟩
  · exact hf'.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) Set.inter_subset_left)
  · exact hg'.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) Set.inter_subset_right)

private theorem lf_sa_add (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) : P.SmallAnalytic (fun y => f y + g y) := by
  obtain ⟨ρ, V, hρ, hV, hb, hf', hg'⟩ := lf_sa_join P hf hg
  exact ⟨ρ, V, hρ, hV, hb, fun y hy => (hf' y hy).add (hg' y hy)⟩

private theorem lf_sa_mul (P : FlagPresentation E) {f g : (Fin P.count → ℂ) × ComplexSpace n → ℂ}
    (hf : P.SmallAnalytic f) (hg : P.SmallAnalytic g) : P.SmallAnalytic (fun y => f y * g y) := by
  obtain ⟨ρ, V, hρ, hV, hb, hf', hg'⟩ := lf_sa_join P hf hg
  exact ⟨ρ, V, hρ, hV, hb, fun y hy => (hf' y hy).mul (hg' y hy)⟩

private theorem lf_sa_sum (P : FlagPresentation E) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hf : ∀ i ∈ s, P.SmallAnalytic (f i)) :
    P.SmallAnalytic (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lf_sa_const P 0
  | insert a s ha ih =>
    have hsum : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hsum]
    exact lf_sa_add P (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Flag evaluation of functions of the ordinary inputs -/

private theorem lf_smallTaylor_zero {p : ℕ} (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) : smallTaylorCoeff f y 0 = f y := by
  have hlen : (multiIndexList (0 : Fin p → ℕ)).length = 0 := by
    simp [multiIndexList]
  have key : ∀ (k : ℕ), k = 0 → ∀ v : Fin k → (Fin p → ℂ) × ComplexSpace n,
      iteratedFDeriv ℂ k f y v = f y := by
    intro k hk v
    subst hk
    exact iteratedFDeriv_zero_apply v
  unfold smallTaylorCoeff
  rw [key _ hlen]
  simp

/-- The `L`-th derivative of a function of the ordinary inputs vanishes on a direction whose
small component is zero. -/
private theorem lf_iter_zero {p : ℕ} (h : ComplexSpace n → ℂ) (L : ℕ)
    (x : (Fin p → ℂ) × ComplexSpace n) (hL : 0 < L) (v : Fin L → (Fin p → ℂ) × ComplexSpace n)
    (hv : (v ⟨0, hL⟩).2 = 0) :
    iteratedFDeriv ℂ L (fun y : (Fin p → ℂ) × ComplexSpace n => h y.2) x v = 0 := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  set f : (Fin p → ℂ) × ComplexSpace n → ℂ := fun y => h y.2 with hf
  have hv0 : (v 0).2 = 0 := by simpa using hv
  have hinv : ∀ t : ℂ, iteratedFDeriv ℂ L' f (x + t • v 0) = iteratedFDeriv ℂ L' f x := by
    intro t
    have hcomp : (fun z => f (z + t • v 0)) = f := by
      funext z
      simp [hf, hv0]
    have hT := iteratedFDeriv_comp_add_right' (𝕜 := ℂ) L' (t • v 0) (f := f)
    rw [hcomp] at hT
    exact (congrFun hT x).symm
  have hfd : fderiv ℂ (iteratedFDeriv ℂ L' f) x (v 0) = 0 := by
    by_cases hd : DifferentiableAt ℂ (iteratedFDeriv ℂ L' f) x
    · have h1 : HasDerivAt (fun t : ℂ => x + t • v 0) (v 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (v 0)).const_add x
      have h2 : HasDerivAt (fun t : ℂ => iteratedFDeriv ℂ L' f (x + t • v 0))
          (fderiv ℂ (iteratedFDeriv ℂ L' f) x (v 0)) 0 := by
        exact HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℂ)) hd.hasFDerivAt h1 (by simp)
      have hconst : (fun t : ℂ => iteratedFDeriv ℂ L' f (x + t • v 0)) =
          fun _ => iteratedFDeriv ℂ L' f x :=
        funext hinv
      rw [hconst] at h2
      exact h2.unique (hasDerivAt_const (0 : ℂ) _)
    · rw [fderiv_zero_of_not_differentiableAt hd]
      rfl
  rw [iteratedFDeriv_succ_apply_left, hfd]
  rfl

/-- The small Taylor coefficients of positive order of a function of the ordinary inputs vanish. -/
private theorem lf_smallTaylor_ne_zero {p : ℕ} (h : ComplexSpace n → ℂ) (z : ComplexSpace n)
    {β : Fin p → ℕ} (hβ : β ≠ 0) :
    smallTaylorCoeff (fun y : (Fin p → ℂ) × ComplexSpace n => h y.2) (0, z) β = 0 := by
  have hk : (multiIndexList β).length ≠ 0 := by
    obtain ⟨t, ht⟩ : ∃ t, β t ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hβ (funext hcon)
    have hmem : t ∈ multiIndexList β :=
      List.mem_flatMap.2 ⟨t, List.mem_finRange t, List.mem_replicate.2 ⟨ht, rfl⟩⟩
    exact (List.length_pos_of_mem hmem).ne'
  unfold smallTaylorCoeff
  rw [lf_iter_zero h (multiIndexList β).length (0, z) (Nat.pos_of_ne_zero hk) _ rfl, zero_div]

private theorem lf_productExponent_zero (P : FlagPresentation E) : P.productExponent 0 = 0 := by
  unfold FlagPresentation.productExponent
  simp [exponentOfCoordinates_zero]

/-- A function of the ordinary inputs evaluates to its germ at exponent zero. This needs no analyticity:
its small Taylor coefficients of positive order vanish identically. -/
private theorem lf_eval_ordinary (P : FlagPresentation E) (h : ComplexSpace n → ℂ) :
    P.flagEvaluation (fun y => h y.2) = flagConstant m fun t => h (complexify t) := by
  classical
  have hzero : ∀ β : Fin P.count → ℕ, β ≠ 0 → P.smallCoeffGerm (fun y => h y.2) β = 0 := by
    intro β hβ
    unfold FlagPresentation.smallCoeffGerm
    have hfun : (fun t : Space n => smallTaylorCoeff
        (fun y : (Fin P.count → ℂ) × ComplexSpace n => h y.2) (0, complexify t) β) =
          fun _ => (0 : ℂ) := by
      funext t
      exact lf_smallTaylor_ne_zero h _ hβ
    rw [hfun]
    exact lf_germ_zero
  have hG : P.smallCoeffGerm (fun y => h y.2) 0 = ordinaryGermAt b (fun t => h (complexify t)) := by
    unfold FlagPresentation.smallCoeffGerm
    congr 1
    funext t
    exact lf_smallTaylor_zero _ _
  have hsum : ∀ ν : FlagExponent m,
      (∑ᶠ β : Fin P.count → ℕ, if P.productExponent β = ν then
          P.smallCoeffGerm (fun y => h y.2) β * ∏ t, P.factorGerm t ^ β t else 0) =
        if ν = 0 then ordinaryGermAt b (fun t => h (complexify t)) else 0 := by
    intro ν
    rw [finsum_eq_single _ (0 : Fin P.count → ℕ)]
    · by_cases hν : ν = 0
      · subst hν
        simp [lf_productExponent_zero, hG]
      · have hν' : (0 : FlagExponent m) ≠ ν := fun e => hν e.symm
        simp [lf_productExponent_zero, hν, hν']
    · intro β hβ
      split_ifs <;> simp [hzero β hβ]
  have hfe : P.flagEvaluation (fun y => h y.2) = arrayOfCoeff (fun ν : FlagExponent m =>
      if ν = 0 then ordinaryGermAt b (fun t => h (complexify t)) else 0) := by
    unfold FlagPresentation.flagEvaluation
    congr 1
    funext ν
    exact hsum ν
  have hsupp : PrefixLeftFinite (Function.support fun ν : FlagExponent m =>
      if ν = 0 then ordinaryGermAt b (fun t => h (complexify t)) else 0) := by
    refine (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent m))).mono ?_
    intro ν hν
    by_contra hne
    exact hν (if_neg fun e => hne (Set.mem_singleton_iff.mpr e))
  rw [hfe]
  unfold arrayOfCoeff flagConstant
  rw [dif_pos hsupp]
  apply CoefficientArray.ext
  funext ν
  simp [CoefficientArray.coeff_constantHom]

/-- The flag evaluation of a finite sum of small-analytic functions. -/
private theorem lf_eval_sum (P : FlagPresentation E) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hf : ∀ i ∈ s, P.SmallAnalytic (f i)) :
    P.flagEvaluation (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, P.flagEvaluation (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (lf_eval_ordinary P (fun _ : ComplexSpace n => (0 : ℂ))).trans (lf_const_zero m)
  | insert a s ha ih =>
    have hsum : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hsum, P.flagEvaluation_add (hf a (Finset.mem_insert_self a s))
      (lf_sa_sum P s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- A constant times a small-analytic function. -/
private theorem lf_eval_mul_const (P : FlagPresentation E) (r : ℂ)
    {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f) :
    P.flagEvaluation (fun y => r * f y) = flagConstant (b := b) m (fun _ => r) * P.flagEvaluation f := by
  have hr : P.flagEvaluation (fun _ => r) = flagConstant (b := b) m (fun _ => r) :=
    lf_eval_ordinary P (fun _ => r)
  rw [← hr]
  exact P.flagEvaluation_mul (lf_sa_const P r) hf

/-! ### Exponents and factors of the layer presentation -/

private theorem lf_lit_zero : (0 : Fin (m + 3)).val = 0 := rfl

private theorem lf_lit_one : (1 : Fin (m + 3)).val = 1 := by simp

private theorem lf_lit_two : (2 : Fin (m + 3)).val = 2 := by simp

private theorem lf_exponent_zero {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) :
    layerExponent A 0 = (layerPrimary A).coefficient := by
  unfold layerExponent
  rw [if_pos lf_lit_zero]

private theorem lf_exponent_one {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) :
    layerExponent A 1 = (layerPrimary A).coefficient - F.coefficient (layerLeadNode A) := by
  have h0 : (1 : Fin (m + 3)).val ≠ 0 := by rw [lf_lit_one]; norm_num
  unfold layerExponent
  rw [if_neg h0, if_pos lf_lit_one]

private theorem lf_exponent_two {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) :
    layerExponent A 2 = F.coefficient (layerLeadNode A) := by
  have h0 : (2 : Fin (m + 3)).val ≠ 0 := by rw [lf_lit_two]; norm_num
  have h1 : (2 : Fin (m + 3)).val ≠ 1 := by rw [lf_lit_two]; norm_num
  unfold layerExponent
  rw [if_neg h0, if_neg h1, if_pos lf_lit_two]

private theorem lf_exponent_ratio {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D)
    (l : Fin m) (hu : LayerRatioUsed A l) :
    layerExponent A (layerRatioIndex l) = F.coefficient (layerLeadNode A) - F.coefficient l := by
  have h1 : (layerRatioIndex l).val ≠ 0 := by simp [layerRatioIndex]
  have h2 : (layerRatioIndex l).val ≠ 1 := by simp [layerRatioIndex]
  have h3 : (layerRatioIndex l).val ≠ 2 := by simp [layerRatioIndex]
  have h4 : 3 ≤ (layerRatioIndex l).val := by simp [layerRatioIndex]
  have hn : layerRatioNode (layerRatioIndex l) h4 = l := Fin.ext (by simp [layerRatioNode, layerRatioIndex])
  have hu' : LayerRatioUsed A (layerRatioNode (layerRatioIndex l) h4) := by rw [hn]; exact hu
  unfold layerExponent
  rw [if_neg h1, if_neg h2, if_neg h3, dif_pos h4, if_pos hu', hn]

private theorem lf_factor_zero {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) (w : ComplexSpace n) :
    layerFactor Y 0 w = Complex.exp (-Y.clock.value w) := by
  unfold layerFactor
  rw [if_pos lf_lit_zero]

private theorem lf_factor_one {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) (w : ComplexSpace n) :
    layerFactor Y 1 w = Complex.exp (E.background w (layerLeadNode A) - Y.clock.value w) := by
  have h0 : (1 : Fin (m + 3)).val ≠ 0 := by rw [lf_lit_one]; norm_num
  unfold layerFactor
  rw [if_neg h0, if_pos lf_lit_one]

private theorem lf_factor_two {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) (w : ComplexSpace n) :
    layerFactor Y 2 w = Complex.exp (-E.background w (layerLeadNode A)) / (layerLeadCoeff A : ℂ) := by
  have h0 : (2 : Fin (m + 3)).val ≠ 0 := by rw [lf_lit_two]; norm_num
  have h1 : (2 : Fin (m + 3)).val ≠ 1 := by rw [lf_lit_two]; norm_num
  unfold layerFactor
  rw [if_neg h0, if_neg h1, if_pos lf_lit_two]

private theorem lf_factor_ratio {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) (w : ComplexSpace n) (l : Fin m) (hu : LayerRatioUsed A l) :
    layerFactor Y (layerRatioIndex l) w =
      Complex.exp (E.background w l - E.background w (layerLeadNode A)) := by
  have h1 : (layerRatioIndex l).val ≠ 0 := by simp [layerRatioIndex]
  have h2 : (layerRatioIndex l).val ≠ 1 := by simp [layerRatioIndex]
  have h3 : (layerRatioIndex l).val ≠ 2 := by simp [layerRatioIndex]
  have h4 : 3 ≤ (layerRatioIndex l).val := by simp [layerRatioIndex]
  have hn : layerRatioNode (layerRatioIndex l) h4 = l := Fin.ext (by simp [layerRatioNode, layerRatioIndex])
  have hu' : LayerRatioUsed A (layerRatioNode (layerRatioIndex l) h4) := by rw [hn]; exact hu
  unfold layerFactor
  rw [if_neg h1, if_neg h2, if_neg h3, dif_pos h4, if_pos hu', hn]

/-! ### Real agreement of the chart data at the base point -/

private theorem lf_clock_real {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) {t : Space n} (ht : t ∈ Metric.ball b E.radius) :
    Y.clock.value (complexify t) = (((layerPrimary A).ordinary.value t : ℝ) : ℂ) := by
  rw [Y.clock.real_agreement t ht]
  have hcl := (layer_clock_primary A).choose_spec
  have hval : clockOrdinaryPart (A.clockExpression 0) t = (layerPrimary A).ordinary.value t := by
    rw [hcl]
    rfl
  rw [hval]

private theorem complexify_real_sum {ι n : ℕ} (c : Fin ι → ℝ) (f : Fin ι → Space n) :
    ∑ j, (c j : ℂ) • complexify (f j) = complexify (∑ j, c j • f j) := by
  funext i
  simp [complexify, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul]

set_option linter.unusedSimpArgs false in
private theorem layerComplexLayout_real {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (y : Space a) :
    layerComplexLayout C (complexify y) =
      ((layerClock C y : ℂ), layerBoundedArguments C y) := by
  classical
  have hdecomp : y = ∑ j, y j • (Pi.single j (1 : ℝ)) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  have hmap : C.layout y = ∑ j, y j • C.layout (Pi.single j (1 : ℝ)) := by
    calc
      C.layout y = C.layout (∑ j, y j • (Pi.single j (1 : ℝ))) :=
        congrArg C.layout hdecomp
      _ = ∑ j, C.layout (y j • (Pi.single j (1 : ℝ))) := map_sum C.layout _ _
      _ = ∑ j, y j • C.layout (Pi.single j (1 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact C.layout.map_smul (y j) (Pi.single j (1 : ℝ))
  apply Prod.ext
  · simp [layerComplexLayout, layerDirection, layerClock, hmap, Prod.fst_sum,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, complexify]
  · simp only [layerComplexLayout, Prod.snd_sum, layerDirection, layerBoundedDirection,
      layerBoundedArguments, complexify]
    rw [hmap]
    simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
      exact complexify_real_sum (fun j => y j)
        (fun j => (C.layout (Pi.single j (1 : ℝ))).2.1)
    · apply Prod.ext
      · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
        exact complexify_real_sum (fun j => y j)
          (fun j => (C.layout (Pi.single j (1 : ℝ))).2.2.1)
      · apply Prod.ext
        · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
          simp [Complex.ofReal_sum, Complex.ofReal_mul, smul_eq_mul]
        · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
          exact complexify_real_sum (fun j => y j)
            (fun j => (C.layout (Pi.single j (1 : ℝ))).2.2.2.2)

/-! ### Evaluation of the small arguments -/

private theorem lf_eval_const (P : FlagPresentation E) (r : ℂ) :
    P.flagEvaluation (fun _ => r) = flagConstant m (fun _ => r) :=
  lf_eval_ordinary P (fun _ => r)

private theorem lf_sa_const_mul_coord (P : FlagPresentation E) (c : ℂ) (t : Fin P.count) :
    P.SmallAnalytic (fun y => c * y.1 t) :=
  lf_sa_mul P (lf_sa_const P c) (lf_sa_coord P t)

/-- The real agreement of the ordinary exponentials at the base point, as germs. -/
private theorem lf_analyticAt_exp {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) :
    AnalyticAt ℝ (fun t => ((Real.exp (g t) : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp hg.rexp

private theorem lf_slot_zero (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) :
    (layerPresentation X C word Y 0 0).flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0) =
      flagMonomial m (layerPrimary A).coefficient *
        flagConstant m (fun t => ((Real.exp (-(layerPrimary A).ordinary.value t) : ℝ) : ℂ)) := by
  set P := layerPresentation X C word Y 0 0 with hP
  have hc : P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0) =
      flagMonomial m (P.exponent (0 : Fin (m + 3))) *
        flagConstant m (fun s => P.factor (0 : Fin (m + 3)) (complexify s)) :=
    P.flagEvaluation_coordinate (0 : Fin (m + 3))
  have hex : P.exponent (0 : Fin (m + 3)) = (layerPrimary A).coefficient := lf_exponent_zero A
  rw [hc, hex]
  congr 1
  apply lf_const_congr
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds b E.radius_positive) fun s hs => ?_
  show layerFactor Y 0 (complexify s) = _
  dsimp only
  rw [lf_factor_zero, lf_clock_real Y hs, Complex.ofReal_exp, Complex.ofReal_neg]

private theorem lf_slot_one (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) :
    (layerPresentation X C word Y 0 0).flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 1) =
      flagMonomial m ((layerPrimary A).coefficient - F.coefficient (layerLeadNode A)) *
        flagConstant m (fun t => ((Real.exp (D.background t (layerLeadNode A) -
          (layerPrimary A).ordinary.value t) : ℝ) : ℂ)) := by
  set P := layerPresentation X C word Y 0 0 with hP
  have hc : P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 1) =
      flagMonomial m (P.exponent (1 : Fin (m + 3))) *
        flagConstant m (fun s => P.factor (1 : Fin (m + 3)) (complexify s)) :=
    P.flagEvaluation_coordinate (1 : Fin (m + 3))
  have hex : P.exponent (1 : Fin (m + 3)) =
      (layerPrimary A).coefficient - F.coefficient (layerLeadNode A) := lf_exponent_one A
  rw [hc, hex]
  congr 1
  apply lf_const_congr
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds b E.radius_positive) fun s hs => ?_
  show layerFactor Y 1 (complexify s) = _
  dsimp only
  rw [lf_factor_one, E.real_agreement s hs, lf_clock_real Y hs, Complex.ofReal_exp,
    Complex.ofReal_sub]

private theorem lf_slot_two (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) :
    (layerPresentation X C word Y 0 0).flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) =
      flagMonomial m (F.coefficient (layerLeadNode A)) *
        flagConstant m (fun t => ((Real.exp (-D.background t (layerLeadNode A)) / layerLeadCoeff A :
          ℝ) : ℂ)) := by
  set P := layerPresentation X C word Y 0 0 with hP
  have hc : P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) =
      flagMonomial m (P.exponent (2 : Fin (m + 3))) *
        flagConstant m (fun s => P.factor (2 : Fin (m + 3)) (complexify s)) :=
    P.flagEvaluation_coordinate (2 : Fin (m + 3))
  have hex : P.exponent (2 : Fin (m + 3)) = F.coefficient (layerLeadNode A) := lf_exponent_two A
  rw [hc, hex]
  congr 1
  apply lf_const_congr
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds b E.radius_positive) fun s hs => ?_
  show layerFactor Y 2 (complexify s) = _
  dsimp only
  rw [lf_factor_two, E.real_agreement s hs, Complex.ofReal_div, Complex.ofReal_exp,
    Complex.ofReal_neg]

private theorem lf_slot_ratio (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (l : Fin m) (hu : LayerRatioUsed A l) :
    (layerPresentation X C word Y 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (layerRatioIndex l)) =
      flagMonomial m (F.coefficient (layerLeadNode A) - F.coefficient l) *
        flagConstant m (fun t => ((Real.exp (D.background t l - D.background t (layerLeadNode A)) :
          ℝ) : ℂ)) := by
  set P := layerPresentation X C word Y 0 0 with hP
  have hc : P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (layerRatioIndex l)) =
      flagMonomial m (P.exponent (layerRatioIndex l)) *
        flagConstant m (fun s => P.factor (layerRatioIndex l) (complexify s)) :=
    P.flagEvaluation_coordinate (layerRatioIndex l)
  have hex : P.exponent (layerRatioIndex l) = F.coefficient (layerLeadNode A) - F.coefficient l :=
    lf_exponent_ratio A l hu
  rw [hc, hex]
  congr 1
  apply lf_const_congr
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds b E.radius_positive) fun s hs => ?_
  show layerFactor Y (layerRatioIndex l) (complexify s) = _
  dsimp only
  rw [lf_factor_ratio Y (complexify s) l hu, E.real_agreement s hs, E.real_agreement s hs,
    Complex.ofReal_exp,
    Complex.ofReal_sub]

/-- The clock is a function of the ordinary inputs, times the coordinate of slot two. -/
private theorem lf_eval_clock (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) :
    (layerPresentation X C word Y 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2 * y.1 2) =
      flagConstant m (fun t => ((layerPrimary A).ordinary.value t : ℂ)) *
        (layerPresentation X C word Y 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) := by
  set P := layerPresentation X C word Y 0 0 with hP
  have hcb : complexify b ∈ Y.clock.domain :=
    Y.clock.ball_domain b (Metric.mem_ball_self E.radius_positive)
  have hsa : P.SmallAnalytic (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2) :=
    lf_sa_ordinary P _ Y.clock.domain_open hcb Y.clock.analytic
  have hcoord : P.SmallAnalytic (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) :=
    lf_sa_coord P (2 : Fin (m + 3))
  have hm : P.flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2 * y.1 2) =
      P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2) *
        P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) :=
    P.flagEvaluation_mul hsa hcoord
  have ho : P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2) =
      flagConstant m (fun t => Y.clock.value (complexify t)) :=
    lf_eval_ordinary P _
  rw [hm, ho]
  congr 1
  apply lf_const_congr
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds b E.radius_positive) fun s hs => ?_
  exact lf_clock_real Y hs

/-- The complexified clock and its bounded neighbourhood: the theta correction is analytic on
the clock domain. -/
private theorem lf_analyticAt_theta {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E)
    (y : (Fin (m + 3) → ℂ) × ComplexSpace n) (hy : y.2 ∈ Y.clock.domain) :
    AnalyticAt ℂ (layerTheta Y) y := by
  have hsmall : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1) y :=
    analyticAt_fst
  have hratio : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n =>
      ∑ l : Fin m, (layerRatioCoeff A l : ℂ) * z.1 (layerRatioIndex l)) y :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hsmall) (layerRatioIndex l))
  have hclock : AnalyticAt ℂ
      (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value z.2) y :=
    (Y.clock.analytic _ hy).comp analyticAt_snd
  have hcoord : AnalyticAt ℂ (fun z : (Fin (m + 3) → ℂ) × ComplexSpace n => z.1 2) y :=
    (analyticAt_pi_iff.mp hsmall) 2
  have hcorr := hclock.mul hcoord
  change AnalyticAt ℂ (fun z => (∑ l : Fin m, (layerRatioCoeff A l : ℂ) *
    z.1 (layerRatioIndex l)) + Y.clock.value z.2 * z.1 2) y
  exact hratio.add hcorr

/-- Near the base point with small arguments, the theta correction has norm below one half. -/
private theorem lf_theta_small {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) :
    ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
      V ⊆ Y.clock.domain ∧
      ∀ y ∈ Metric.ball (0 : Fin (m + 3) → ℂ) ρ ×ˢ V, ‖layerTheta Y y‖ < 1 / 2 := by
  have hcb : complexify b ∈ Y.clock.domain :=
    Y.clock.ball_domain b (Metric.mem_ball_self E.radius_positive)
  have hanal := lf_analyticAt_theta (C := C) (A := A) Y ((0 : Fin (m + 3) → ℂ), complexify b) hcb
  have hcont := hanal.continuousAt
  have hzero : layerTheta Y ((0 : Fin (m + 3) → ℂ), complexify b) = 0 := by
    simp [layerTheta]
  obtain ⟨δ, hδ, hδΘ⟩ := Metric.continuousAt_iff.1 hcont (1 / 2) (by norm_num)
  obtain ⟨ε, hε, hεdom⟩ := Metric.isOpen_iff.1 Y.clock.domain_open (complexify b) hcb
  have hδ2 : 0 < δ / 2 := by linarith
  refine ⟨δ / 2, Metric.ball (complexify b) (min ε (δ / 2)), hδ2, Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min hε hδ2),
    fun z hz => hεdom (Metric.ball_subset_ball (min_le_left _ _) hz), ?_⟩
  rintro ⟨y1, y2⟩ ⟨h1, h2⟩
  have hd1 : dist y1 (0 : Fin (m + 3) → ℂ) < δ / 2 := Metric.mem_ball.1 h1
  have hd2 : dist y2 (complexify b) < min ε (δ / 2) := Metric.mem_ball.1 h2
  have hdist : dist ((y1, y2) : (Fin (m + 3) → ℂ) × ComplexSpace n)
      ((0 : Fin (m + 3) → ℂ), complexify b) < δ := by
    rw [Prod.dist_eq]
    apply max_lt
    · simp only at hd1 ⊢
      linarith
    · simp only at hd2 ⊢
      linarith [min_le_right ε (δ / 2)]
  have hfin := hδΘ hdist
  rw [hzero, dist_zero_right] at hfin
  exact hfin


/-! ### Germ identities of the formal expansions -/

private theorem lf_analyticAt_neg_div {g : Space n → ℝ} (hg : AnalyticAt ℝ g b) (c : ℝ) :
    AnalyticAt ℝ (fun t => ((Real.exp (-g t) / c : ℝ) : ℂ)) b :=
  (Complex.ofRealCLM.analyticAt _).comp hg.neg.rexp.div_const

/-- One term of the formal clock against the inverse leading factor is the corresponding ratio term. -/
private theorem lf_term_identity (c A₀ : ℝ) (hA : A₀ ≠ 0) (u v : Space m) {gj gi : Space n → ℝ}
    (hgj : AnalyticAt ℝ gj b) (hgi : AnalyticAt ℝ gi b) :
    flagConstant (b := b) m (fun _ => (c : ℂ)) *
        (flagMonomial (b := b) m (-u) *
          flagConstant (b := b) m (fun t => ((Real.exp (gj t) : ℝ) : ℂ))) *
      (flagMonomial (b := b) m v *
          flagConstant (b := b) m (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ))) =
    flagConstant (b := b) m (fun _ => ((c / A₀ : ℝ) : ℂ)) *
      (flagMonomial (b := b) m (v - u) *
          flagConstant (b := b) m (fun t => ((Real.exp (gj t - gi t) : ℝ) : ℂ))) := by
  have hc : AnalyticAt ℝ (fun _ : Space n => (c : ℂ)) b := analyticAt_const
  have hej : AnalyticAt ℝ (fun t => ((Real.exp (gj t) : ℝ) : ℂ)) b := lf_analyticAt_exp hgj
  have heg : AnalyticAt ℝ (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ)) b :=
    lf_analyticAt_neg_div hgi A₀
  have hejg : AnalyticAt ℝ (fun t => ((Real.exp (gj t - gi t) : ℝ) : ℂ)) b :=
    lf_analyticAt_exp (hgj.sub hgi)
  have hcA : AnalyticAt ℝ (fun _ : Space n => ((c / A₀ : ℝ) : ℂ)) b := analyticAt_const
  have hkey : flagConstant (b := b) m (fun t => (c : ℂ) * ((Real.exp (gj t) : ℝ) : ℂ) *
      ((Real.exp (-gi t) / A₀ : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun t => ((c / A₀ : ℝ) : ℂ) * ((Real.exp (gj t - gi t) : ℝ) : ℂ)) := by
    apply lf_const_congr
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    have hr : c * Real.exp (gj t) * (Real.exp (-gi t) / A₀) = c / A₀ * Real.exp (gj t - gi t) := by
      rw [Real.exp_sub, Real.exp_neg]
      field_simp
    exact_mod_cast hr
  have hmon : flagMonomial (b := b) m (-u) * flagMonomial (b := b) m v =
      flagMonomial (b := b) m (v - u) := by
    rw [lf_monomial_mul, neg_add_eq_sub]
  have h1 : flagConstant (b := b) m (fun t => (c : ℂ) * ((Real.exp (gj t) : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun _ => (c : ℂ)) *
        flagConstant (b := b) m (fun t => ((Real.exp (gj t) : ℝ) : ℂ)) :=
    lf_const_mul (b := b) m hc hej
  have h2 : flagConstant (b := b) m (fun t => (c : ℂ) * ((Real.exp (gj t) : ℝ) : ℂ) *
      ((Real.exp (-gi t) / A₀ : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun t => (c : ℂ) * ((Real.exp (gj t) : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ)) :=
    lf_const_mul (b := b) m (hc.mul hej) heg
  have h3 : flagConstant (b := b) m (fun t => ((c / A₀ : ℝ) : ℂ) * ((Real.exp (gj t - gi t) : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun _ => ((c / A₀ : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun t => ((Real.exp (gj t - gi t) : ℝ) : ℂ)) :=
    lf_const_mul (b := b) m hcA hejg
  have hsplit : flagConstant (b := b) m (fun _ => (c : ℂ)) *
        (flagMonomial (b := b) m (-u) *
          flagConstant (b := b) m (fun t => ((Real.exp (gj t) : ℝ) : ℂ))) *
      (flagMonomial (b := b) m v *
          flagConstant (b := b) m (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ))) =
      (flagConstant (b := b) m (fun _ => (c : ℂ)) *
          flagConstant (b := b) m (fun t => ((Real.exp (gj t) : ℝ) : ℂ)) *
          flagConstant (b := b) m (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ))) *
        (flagMonomial (b := b) m (-u) * flagMonomial (b := b) m v) := by
    ring
  rw [hsplit, hmon, ← h1, ← h2, hkey, h3]
  ring

/-- The product of the leading slot and the inverse leading factor has the expected constant. -/
private theorem lf_W_H (c v : Space m) (A₀ : ℝ) (hA : A₀ ≠ 0) {gB go : Space n → ℝ}
    (hB : AnalyticAt ℝ gB b) (ho : AnalyticAt ℝ go b) :
    flagConstant (b := b) m (fun _ => (A₀ : ℂ)) *
        (flagMonomial (b := b) m (c - v) *
          flagConstant (b := b) m (fun t => ((Real.exp (gB t - go t) : ℝ) : ℂ))) *
      (flagMonomial (b := b) m v *
          flagConstant (b := b) m (fun t => ((Real.exp (-gB t) / A₀ : ℝ) : ℂ))) =
    flagMonomial (b := b) m c * flagConstant (b := b) m (fun t => ((Real.exp (-go t) : ℝ) : ℂ)) := by
  have hc : AnalyticAt ℝ (fun _ : Space n => (A₀ : ℂ)) b := analyticAt_const
  have he1 : AnalyticAt ℝ (fun t => ((Real.exp (gB t - go t) : ℝ) : ℂ)) b :=
    lf_analyticAt_exp (hB.sub ho)
  have he2 : AnalyticAt ℝ (fun t => ((Real.exp (-gB t) / A₀ : ℝ) : ℂ)) b :=
    lf_analyticAt_neg_div hB A₀
  have hkey : flagConstant (b := b) m (fun t => (A₀ : ℂ) * ((Real.exp (gB t - go t) : ℝ) : ℂ) *
      ((Real.exp (-gB t) / A₀ : ℝ) : ℂ)) = flagConstant (b := b) m (fun t => ((Real.exp (-go t) : ℝ) : ℂ)) := by
    apply lf_const_congr
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    have hr : A₀ * Real.exp (gB t - go t) * (Real.exp (-gB t) / A₀) = Real.exp (-go t) := by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]
      field_simp
    exact_mod_cast hr
  have hmon : flagMonomial (b := b) m (c - v) * flagMonomial (b := b) m v = flagMonomial (b := b) m c := by
    rw [lf_monomial_mul, sub_add_cancel]
  have h1 : flagConstant (b := b) m (fun t => (A₀ : ℂ) * ((Real.exp (gB t - go t) : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun _ => (A₀ : ℂ)) *
        flagConstant (b := b) m (fun t => ((Real.exp (gB t - go t) : ℝ) : ℂ)) :=
    lf_const_mul (b := b) m hc he1
  have h2 : flagConstant (b := b) m (fun t => (A₀ : ℂ) * ((Real.exp (gB t - go t) : ℝ) : ℂ) *
      ((Real.exp (-gB t) / A₀ : ℝ) : ℂ)) =
      flagConstant (b := b) m (fun t => (A₀ : ℂ) * ((Real.exp (gB t - go t) : ℝ) : ℂ)) *
        flagConstant (b := b) m (fun t => ((Real.exp (-gB t) / A₀ : ℝ) : ℂ)) :=
    lf_const_mul (b := b) m (hc.mul he1) he2
  have hsplit : flagConstant (b := b) m (fun _ => (A₀ : ℂ)) *
        (flagMonomial (b := b) m (c - v) *
          flagConstant (b := b) m (fun t => ((Real.exp (gB t - go t) : ℝ) : ℂ))) *
      (flagMonomial (b := b) m v *
          flagConstant (b := b) m (fun t => ((Real.exp (-gB t) / A₀ : ℝ) : ℂ))) =
      (flagConstant (b := b) m (fun _ => (A₀ : ℂ)) *
          flagConstant (b := b) m (fun t => ((Real.exp (gB t - go t) : ℝ) : ℂ)) *
          flagConstant (b := b) m (fun t => ((Real.exp (-gB t) / A₀ : ℝ) : ℂ))) *
        (flagMonomial (b := b) m (c - v) * flagMonomial (b := b) m v) := by
    ring
  rw [hsplit, hmon, ← h1, ← h2, hkey]
  ring

/-- The inverse leading factor `H = Z_i^{F_i} e^{-B_i}/A₀` of the flag evaluation of slot two is a unit. -/
private theorem lf_H_mul_inv (v : Space m) (A₀ : ℝ) (hA : A₀ ≠ 0) {gi : Space n → ℝ}
    (hgi : AnalyticAt ℝ gi b) :
    (flagMonomial (b := b) m v *
        flagConstant (b := b) m (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ))) *
      (flagMonomial (b := b) m (-v) *
        flagConstant (b := b) m (fun t => ((A₀ * Real.exp (gi t) : ℝ) : ℂ))) = 1 := by
  have heg : AnalyticAt ℝ (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ)) b :=
    lf_analyticAt_neg_div hgi A₀
  have hep : AnalyticAt ℝ (fun t => ((A₀ * Real.exp (gi t) : ℝ) : ℂ)) b :=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul hgi.rexp)
  have hprod : flagConstant (b := b) m (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ) *
      ((A₀ * Real.exp (gi t) : ℝ) : ℂ)) = flagConstant (b := b) m (fun _ => (1 : ℂ)) := by
    apply lf_const_congr
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    have hr : Real.exp (-gi t) / A₀ * (A₀ * Real.exp (gi t)) = 1 := by
      rw [Real.exp_neg]
      field_simp
    exact_mod_cast hr
  have hmul : flagConstant (b := b) m (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ)) *
      flagConstant (b := b) m (fun t => ((A₀ * Real.exp (gi t) : ℝ) : ℂ)) = 1 := by
    rw [← lf_const_mul (b := b) m heg hep, hprod, lf_const_one]
  calc (flagMonomial (b := b) m v *
        flagConstant (b := b) m (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ))) *
      (flagMonomial (b := b) m (-v) *
        flagConstant (b := b) m (fun t => ((A₀ * Real.exp (gi t) : ℝ) : ℂ)))
      = (flagMonomial (b := b) m v * flagMonomial (b := b) m (-v)) *
        (flagConstant (b := b) m (fun t => ((Real.exp (-gi t) / A₀ : ℝ) : ℂ)) *
          flagConstant (b := b) m (fun t => ((A₀ * Real.exp (gi t) : ℝ) : ℂ))) := by ring
    _ = 1 := by
          rw [lf_monomial_mul, add_neg_cancel, lf_monomial_zero, hmul, mul_one]

/-! ### The theta decomposition of the flag evaluation -/

private theorem lf_eval_one_add_theta (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) :
    (layerPresentation X C word Y 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + layerTheta Y y) =
      1 + (∑ l : Fin m, flagConstant m (fun _ => (layerRatioCoeff A l : ℂ)) *
          (layerPresentation X C word Y 0 0).flagEvaluation
            (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (layerRatioIndex l))) +
        flagConstant m (fun t => ((layerPrimary A).ordinary.value t : ℂ)) *
          (layerPresentation X C word Y 0 0).flagEvaluation
            (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) := by
  set P := layerPresentation X C word Y 0 0 with hP
  have hcb : complexify b ∈ Y.clock.domain :=
    Y.clock.ball_domain b (Metric.mem_ball_self E.radius_positive)
  have hsa : P.SmallAnalytic (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2) :=
    lf_sa_ordinary P _ Y.clock.domain_open hcb Y.clock.analytic
  have hZ : P.SmallAnalytic
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2 * y.1 2) :=
    lf_sa_mul P hsa (lf_sa_coord P (2 : Fin (m + 3)))
  have hR : ∀ l : Fin m, P.SmallAnalytic
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)) :=
    fun l => lf_sa_mul P (lf_sa_const P _) (lf_sa_coord P (layerRatioIndex l))
  have hS : P.SmallAnalytic
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => ∑ l : Fin m,
        (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)) :=
    lf_sa_sum P Finset.univ _ (fun l _ => hR l)
  have hA1 : P.SmallAnalytic
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + ∑ l : Fin m,
        (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)) :=
    lf_sa_add P (lf_sa_const P 1) hS
  have hfun : (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + layerTheta Y y) =
      fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (1 + ∑ l : Fin m,
        (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)) + Y.clock.value y.2 * y.1 2 := by
    funext y
    simp only [layerTheta]
    ring
  have e1 : P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (1 + ∑ l : Fin m,
        (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)) + Y.clock.value y.2 * y.1 2) =
      P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + ∑ l : Fin m,
        (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)) +
      P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2 * y.1 2) :=
    P.flagEvaluation_add hA1 hZ
  have e2 : P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + ∑ l : Fin m,
        (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)) =
      P.flagEvaluation (fun _ : (Fin (m + 3) → ℂ) × ComplexSpace n => (1 : ℂ)) +
      P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => ∑ l : Fin m,
        (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)) :=
    P.flagEvaluation_add (lf_sa_const P 1) hS
  have e3 : P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => ∑ l : Fin m,
        (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)) =
      ∑ l : Fin m, P.flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)) :=
    lf_eval_sum P Finset.univ _ (fun l _ => hR l)
  have e4 : P.flagEvaluation (fun _ : (Fin (m + 3) → ℂ) × ComplexSpace n => (1 : ℂ)) = 1 :=
    (lf_eval_const P 1).trans (lf_const_one m)
  have e5 : ∀ l : Fin m, P.flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (layerRatioCoeff A l : ℂ) * y.1 (layerRatioIndex l)) =
      flagConstant m (fun _ => (layerRatioCoeff A l : ℂ)) *
        P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (layerRatioIndex l)) :=
    fun l => lf_eval_mul_const P _ (lf_sa_coord P (layerRatioIndex l))
  have hZeval : P.flagEvaluation
      (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => Y.clock.value y.2 * y.1 2) =
      flagConstant m (fun t => ((layerPrimary A).ordinary.value t : ℂ)) *
        P.flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) :=
    lf_eval_clock X C word Y
  rw [hfun, e1, e2, e3, e4, Finset.sum_congr rfl (fun l _ => e5 l), hZeval]


/-! ### The formal clock and decay of a layer flag map -/

private theorem lf_formalClock_primary {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) :
    formalClock D (A.clockExpression 0) =
      (∑ j : Fin m, flagConstant (b := b) m (fun _ => ((layerPrimary A).coefficient j : ℂ)) *
          formalScale D j) +
        flagConstant (b := b) m (fun t => ((layerPrimary A).ordinary.value t : ℂ)) := by
  rw [(layer_clock_primary A).choose_spec]
  rfl

private theorem lf_formalDecay_primary {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D) :
    formalDecay D (A.clockExpression 0) =
      flagMonomial (b := b) m (layerPrimary A).coefficient *
        flagConstant (b := b) m (fun t => ((Real.exp (-(layerPrimary A).ordinary.value t) : ℝ) : ℂ)) := by
  rw [(layer_clock_primary A).choose_spec]
  rfl

/-- The leading term of the ratio sum is an exact zero. -/
private theorem lf_ratio_lead (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) :
    flagConstant (b := b) m (fun _ => (layerRatioCoeff A (layerLeadNode A) : ℂ)) *
        (layerPresentation X C word Y 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (layerRatioIndex (layerLeadNode A))) = 0 := by
  have h0 : layerRatioCoeff A (layerLeadNode A) = 0 := by
    unfold layerRatioCoeff
    rw [if_pos rfl]
  rw [h0, Complex.ofReal_zero, lf_const_zero, zero_mul]

/-- The leading term of the formal clock expansion, against the inverse leading factor, is one. -/
private theorem lf_Q_lead {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D)
    (hA : layerLeadCoeff A ≠ 0) :
    flagConstant (b := b) m (fun _ => ((layerLeadCoeff A / layerLeadCoeff A : ℝ) : ℂ)) *
        (flagMonomial (b := b) m (F.coefficient (layerLeadNode A) - F.coefficient (layerLeadNode A)) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t (layerLeadNode A) -
            D.background t (layerLeadNode A)) : ℝ) : ℂ))) = 1 := by
  rw [div_self hA, Complex.ofReal_one, sub_self, lf_monomial_zero]
  have hc : flagConstant (b := b) m (fun t => ((Real.exp (D.background t (layerLeadNode A) -
      D.background t (layerLeadNode A)) : ℝ) : ℂ)) = flagConstant (b := b) m (fun _ => (1 : ℂ)) := by
    apply lf_const_congr
    exact Filter.Eventually.of_forall fun t => by simp
  rw [hc, lf_const_one]
  ring

/-- For a ratio other than the leading one, the ratio term of the flag evaluation equals the
corresponding term of the formal clock expansion. -/
private theorem lf_ratio_term (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (j : Fin m) (hj : j ≠ layerLeadNode A) :
    flagConstant (b := b) m (fun _ => (layerRatioCoeff A j : ℂ)) *
        (layerPresentation X C word Y 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (layerRatioIndex j)) =
      flagConstant (b := b) m (fun _ => (((layerPrimary A).coefficient j / layerLeadCoeff A : ℝ) : ℂ)) *
        (flagMonomial (b := b) m (F.coefficient (layerLeadNode A) - F.coefficient j) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t j -
            D.background t (layerLeadNode A)) : ℝ) : ℂ))) := by
  have hrat : layerRatioCoeff A j = (layerPrimary A).coefficient j / layerLeadCoeff A := by
    unfold layerRatioCoeff
    rw [if_neg hj]
  rw [hrat]
  by_cases hc : (layerPrimary A).coefficient j = 0
  · simp only [hc, zero_div, Complex.ofReal_zero, lf_const_zero, zero_mul]
  · have hu : LayerRatioUsed A j := ⟨hj, hc⟩
    rw [lf_slot_ratio X C word Y j hu]

/-- The ratio sum, with the constant one, is the sum of the formal clock terms against the inverse
leading factor. -/
private theorem lf_ratio_sum (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (hA : layerLeadCoeff A ≠ 0) :
    1 + ∑ l : Fin m, flagConstant (b := b) m (fun _ => (layerRatioCoeff A l : ℂ)) *
        (layerPresentation X C word Y 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (layerRatioIndex l)) =
      ∑ j : Fin m, flagConstant (b := b) m (fun _ => (((layerPrimary A).coefficient j / layerLeadCoeff A : ℝ) : ℂ)) *
        (flagMonomial (b := b) m (F.coefficient (layerLeadNode A) - F.coefficient j) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t j -
            D.background t (layerLeadNode A)) : ℝ) : ℂ))) := by
  have hL : ∑ l : Fin m, flagConstant (b := b) m (fun _ => (layerRatioCoeff A l : ℂ)) *
        (layerPresentation X C word Y 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (layerRatioIndex l)) =
      ∑ l ∈ (Finset.univ : Finset (Fin m)).erase (layerLeadNode A),
        flagConstant (b := b) m (fun _ => (layerRatioCoeff A l : ℂ)) *
          (layerPresentation X C word Y 0 0).flagEvaluation
            (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (layerRatioIndex l)) :=
    (Finset.sum_erase (Finset.univ : Finset (Fin m))
      (f := fun l : Fin m => flagConstant (b := b) m (fun _ => (layerRatioCoeff A l : ℂ)) *
        (layerPresentation X C word Y 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 (layerRatioIndex l)))
      (a := layerLeadNode A) (lf_ratio_lead X C word Y)).symm
  have hR : ∑ j : Fin m, flagConstant (b := b) m (fun _ => (((layerPrimary A).coefficient j / layerLeadCoeff A : ℝ) : ℂ)) *
        (flagMonomial (b := b) m (F.coefficient (layerLeadNode A) - F.coefficient j) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t j -
            D.background t (layerLeadNode A)) : ℝ) : ℂ))) =
      flagConstant (b := b) m (fun _ => ((layerLeadCoeff A / layerLeadCoeff A : ℝ) : ℂ)) *
        (flagMonomial (b := b) m (F.coefficient (layerLeadNode A) - F.coefficient (layerLeadNode A)) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t (layerLeadNode A) -
            D.background t (layerLeadNode A)) : ℝ) : ℂ))) +
      ∑ j ∈ (Finset.univ : Finset (Fin m)).erase (layerLeadNode A),
        flagConstant (b := b) m (fun _ => (((layerPrimary A).coefficient j / layerLeadCoeff A : ℝ) : ℂ)) *
          (flagMonomial (b := b) m (F.coefficient (layerLeadNode A) - F.coefficient j) *
            flagConstant (b := b) m (fun t => ((Real.exp (D.background t j -
              D.background t (layerLeadNode A)) : ℝ) : ℂ))) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  rw [hL, hR, lf_Q_lead A hA, add_right_inj]
  exact Finset.sum_congr rfl fun j hj => lf_ratio_term X C word Y j (Finset.ne_of_mem_erase hj)

/-- The background of the flag chart is analytic at the base point in each coordinate. -/
private theorem lf_bg_analytic (j : Fin m) : AnalyticAt ℝ (fun t : Space n => D.background t j) b :=
  analyticAt_pi_iff.mp (D.background_analytic b D.ordinary_contains) j

/-- The flag evaluation of one plus the theta correction is the formal clock times the inverse
leading factor of slot two. -/
private theorem lf_U_eq (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (hA : layerLeadCoeff A ≠ 0) :
    (layerPresentation X C word Y 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + layerTheta Y y) =
      formalClock D (A.clockExpression 0) *
        (flagMonomial (b := b) m (F.coefficient (layerLeadNode A)) *
          flagConstant (b := b) m (fun t => ((Real.exp (-D.background t (layerLeadNode A)) /
            layerLeadCoeff A : ℝ) : ℂ))) := by
  rw [lf_eval_one_add_theta X C word Y, lf_slot_two X C word Y, lf_formalClock_primary A,
    add_mul, Finset.sum_mul]
  congr 1
  rw [lf_ratio_sum X C word Y hA]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold formalScale
  exact (lf_term_identity (b := b) ((layerPrimary A).coefficient j) (layerLeadCoeff A) hA
    (F.coefficient j) (F.coefficient (layerLeadNode A)) (lf_bg_analytic j)
    (lf_bg_analytic (layerLeadNode A))).symm


/-- The theta correction is invertible on a neighbourhood of the base point, so one plus it has a
small-analytic inverse. -/
private theorem lf_theta_inverse (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) :
    (layerPresentation X C word Y 0 0).SmallAnalytic
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + layerTheta Y y) ∧
      (layerPresentation X C word Y 0 0).SmallAnalytic
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (1 + layerTheta Y y)⁻¹) ∧
      ∃ (ρ : ℝ) (V : Set (ComplexSpace n)), 0 < ρ ∧ IsOpen V ∧ complexify b ∈ V ∧
        ∀ y ∈ Metric.ball (0 : Fin (m + 3) → ℂ) ρ ×ˢ V,
          (1 + layerTheta Y y) * (1 + layerTheta Y y)⁻¹ = 1 := by
  obtain ⟨ρ, V, hρ, hV, hb, hVdom, hΘ⟩ := lf_theta_small (C := C) Y
  have hanal : AnalyticOnNhd ℂ (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + layerTheta Y y)
      (Metric.ball (0 : Fin (m + 3) → ℂ) ρ ×ˢ V) :=
    fun y hy => analyticAt_const.add (lf_analyticAt_theta Y y (hVdom hy.2))
  have hne : ∀ y ∈ Metric.ball (0 : Fin (m + 3) → ℂ) ρ ×ˢ V, 1 + layerTheta Y y ≠ 0 := by
    intro y hy h
    have h' : layerTheta Y y = -1 := by linear_combination h
    have hn := hΘ y hy
    rw [h'] at hn
    norm_num at hn
  exact ⟨⟨ρ, V, hρ, hV, hb, hanal⟩,
    ⟨ρ, V, hρ, hV, hb, fun y hy => AnalyticAt.inv (hanal y hy) (hne y hy)⟩,
    ρ, V, hρ, hV, hb, fun y hy => mul_inv_cancel₀ (hne y hy)⟩

/-- The complexified bounded point at a real ordinary point near the base point is the bounded
arguments of the real kernel argument. -/
private theorem lf_bounded_point_real {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D}
    (Y : LayerChartData A E) {t : Space n} (ht : t ∈ Metric.ball b E.radius) :
    layerBoundedPointAt Y (complexify t) = layerBoundedArguments C (A.boundedArguments t) := by
  have hfun : (fun j : Fin a => (Y.bounded j).value (complexify t)) =
      complexify (A.boundedArguments t) :=
    funext fun j => (Y.bounded j).real_agreement t ht
  unfold layerBoundedPointAt
  rw [hfun, layerComplexLayout_real]

/-! ### Support of the formal arrays on the leading node -/

/-- Exponent coordinates are additive. -/
private theorem lfs_coords_add (m : ℕ) :
    ∀ x y : Hilbert16.Retest.FlagExponent m,
      exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => intro x y; exact Subsingleton.elim _ _
  | succ m ih =>
    intro x y
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun (ih (ofLex x).2 (ofLex y).2) j

/-- The zero exponent has zero coordinates. -/
private theorem lfs_coords_zero (m : ℕ) : exponentCoordinates m (0 : Hilbert16.Retest.FlagExponent m) = 0 := by
  have h := exponentCoordinates_ofCoordinates m 0
  rw [exponentOfCoordinates_zero] at h
  exact h

/-- Sums of arrays supported in `T` are supported in `T`. -/
private theorem lfs_add {R : Type*} [CommRing R] {T : Set (Hilbert16.Retest.FlagExponent m)}
    {x y : Hilbert16.Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ T) (hy : Function.support y.coeff ⊆ T) :
    Function.support (x + y).coeff ⊆ T := by
  intro ν hν
  rw [Hilbert16.Retest.CoefficientArray.coeff_add] at hν
  rcases Function.support_add _ _ hν with h | h
  · exact hx h
  · exact hy h

/-- Finite sums of arrays supported in `T` are supported in `T`. -/
private theorem lfs_sum {R : Type*} [CommRing R] {T : Set (Hilbert16.Retest.FlagExponent m)}
    {ι : Type*} (s : Finset ι) (f : ι → Hilbert16.Retest.CoefficientArray m R)
    (hf : ∀ i ∈ s, Function.support (f i).coeff ⊆ T) :
    Function.support (∑ i ∈ s, f i).coeff ⊆ T := by
  refine Finset.sum_induction f
    (fun x : Hilbert16.Retest.CoefficientArray m R => Function.support x.coeff ⊆ T)
    (fun a b ha hb => lfs_add ha hb) ?_ hf
  intro ν hν
  simp at hν

/-- Products of arrays supported in a set `T` whose elements are closed under addition. -/
private theorem lfs_mul {R : Type*} [CommRing R] {T : Set (Hilbert16.Retest.FlagExponent m)}
    (hadd : ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T) {x y : Hilbert16.Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ T) (hy : Function.support y.coeff ⊆ T) :
    Function.support (x * y).coeff ⊆ T := by
  intro ν hν
  obtain ⟨μ, hμ, η, hη, rfl⟩ := Hilbert16.Retest.CoefficientArray.support_mul_subset x y hν
  exact hadd μ (hx hμ) η (hy hη)

/-- If `x` is supported in `T`, `T` is closed under sums and cancellation, and `x * u = 1`,
then `u` is supported in `T`. -/
private theorem lfs_mul_eq_one {R : Type*} [CommRing R] {T : Set (Hilbert16.Retest.FlagExponent m)}
    (h0 : (0 : Hilbert16.Retest.FlagExponent m) ∈ T)
    (hadd : ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T)
    (hsub : ∀ a ∈ T, ∀ b, a + b ∈ T → b ∈ T)
    {x u : Hilbert16.Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ T) (hxu : x * u = 1) :
    Function.support u.coeff ⊆ T := by
  classical
  obtain ⟨u1, hu1⟩ : ∃ u1 : Hilbert16.Retest.CoefficientArray m R,
      u1.coeff = fun ν => if ν ∈ T then u.coeff ν else 0 := by
    refine ⟨⟨fun ν => if ν ∈ T then u.coeff ν else 0,
      Hilbert16.Retest.PrefixLeftFinite.mono u.prefixLeftFinite ?_⟩, rfl⟩
    intro ν hν
    rw [Function.mem_support] at hν ⊢
    intro h
    apply hν
    simp [h]
  obtain ⟨u2, hu2⟩ : ∃ u2 : Hilbert16.Retest.CoefficientArray m R,
      u2.coeff = fun ν => if ν ∈ T then 0 else u.coeff ν := by
    refine ⟨⟨fun ν => if ν ∈ T then 0 else u.coeff ν,
      Hilbert16.Retest.PrefixLeftFinite.mono u.prefixLeftFinite ?_⟩, rfl⟩
    intro ν hν
    rw [Function.mem_support] at hν ⊢
    intro h
    apply hν
    simp [h]
  have hu1c : ∀ ν, u1.coeff ν = if ν ∈ T then u.coeff ν else 0 := fun ν => by rw [hu1]
  have hu2c : ∀ ν, u2.coeff ν = if ν ∈ T then 0 else u.coeff ν := fun ν => by rw [hu2]
  have hsplit : u = u1 + u2 := by
    apply Hilbert16.Retest.CoefficientArray.ext
    funext ν
    by_cases hν : ν ∈ T
    · simp [hu1c, hu2c, Hilbert16.Retest.CoefficientArray.coeff_add, hν]
    · simp [hu1c, hu2c, Hilbert16.Retest.CoefficientArray.coeff_add, hν]
  have hsu1 : Function.support u1.coeff ⊆ T := by
    intro ν hν
    by_contra hT
    exact (Function.mem_support.1 hν) (by rw [hu1c, if_neg hT])
  have hsu2 : ∀ ν, ν ∈ Function.support u2.coeff → ν ∉ T := by
    intro ν hν hT
    exact (Function.mem_support.1 hν) (by rw [hu2c, if_pos hT])
  have hxu1 : Function.support (x * u1).coeff ⊆ T := lfs_mul hadd hx hsu1
  have hxu2 : ∀ ν, ν ∈ Function.support (x * u2).coeff → ν ∉ T := by
    intro ν hν hT
    obtain ⟨μ, hμ, η, hη, rfl⟩ := Hilbert16.Retest.CoefficientArray.support_mul_subset x u2 hν
    exact hsu2 η hη (hsub μ (hx hμ) η hT)
  have hsum : x * u1 + x * u2 = 1 := by
    rw [← mul_add, ← hsplit, hxu]
  have hpt : ∀ ν, (x * u1).coeff ν + (x * u2).coeff ν =
      (1 : Hilbert16.Retest.CoefficientArray m R).coeff ν := by
    intro ν
    have h := congrArg (fun a : Hilbert16.Retest.CoefficientArray m R => a.coeff ν) hsum
    simpa [Hilbert16.Retest.CoefficientArray.coeff_add] using h
  have hxu1one : x * u1 = 1 := by
    apply Hilbert16.Retest.CoefficientArray.ext
    funext ν
    by_cases hν : ν ∈ T
    · have h2 : (x * u2).coeff ν = 0 := by
        by_contra h
        exact hxu2 ν (Function.mem_support.2 h) hν
      have h3 := hpt ν
      rw [h2, add_zero] at h3
      exact h3
    · have h1 : (x * u1).coeff ν = 0 := by
        by_contra h
        exact hν (hxu1 (Function.mem_support.2 h))
      have hne : ν ≠ 0 := fun h => hν (by rw [h]; exact h0)
      rw [h1, Hilbert16.Retest.CoefficientArray.coeff_one, if_neg hne]
  have hxu2zero : x * u2 = 0 := by
    have h := hsum
    rw [hxu1one] at h
    simpa using h
  have hu2zero : u2 = 0 := by
    calc u2 = u2 * (x * u1) := by rw [hxu1one, mul_one]
      _ = (x * u2) * u1 := by ring
      _ = 0 := by rw [hxu2zero, zero_mul]
  have hcoeffsplit : ∀ ν, u.coeff ν = u1.coeff ν + u2.coeff ν := by
    intro ν
    rw [hsplit]
    simp [Hilbert16.Retest.CoefficientArray.coeff_add]
  intro ν hν
  by_contra hT
  apply Function.mem_support.1 hν
  rw [hcoeffsplit ν, hu1c, if_neg hT, hu2zero]
  simp
/-- The level set of exponents whose coordinate at the node `i` is `r`. -/
private def lfLevel (i : Fin m) (r : ℝ) : Set (Hilbert16.Retest.FlagExponent m) :=
  {e | exponentCoordinates m e i = r}

private theorem lfLevel_zero_mem (i : Fin m) : (0 : Hilbert16.Retest.FlagExponent m) ∈ lfLevel i 0 := by
  show exponentCoordinates m 0 i = 0
  rw [lfs_coords_zero]
  rfl

private theorem lfLevel_add (i : Fin m) {a b : Hilbert16.Retest.FlagExponent m} {r s : ℝ}
    (ha : a ∈ lfLevel i r) (hb : b ∈ lfLevel i s) : a + b ∈ lfLevel i (r + s) := by
  have ha' : exponentCoordinates m a i = r := ha
  have hb' : exponentCoordinates m b i = s := hb
  show exponentCoordinates m (a + b) i = r + s
  rw [lfs_coords_add, Pi.add_apply, ha', hb']

private theorem lfLevel_sub_mem (i : Fin m) {a b : Hilbert16.Retest.FlagExponent m}
    (ha : a ∈ lfLevel i 0) (hab : a + b ∈ lfLevel i 0) : b ∈ lfLevel i 0 := by
  have ha' : exponentCoordinates m a i = 0 := ha
  have hab' : exponentCoordinates m (a + b) i = 0 := hab
  show exponentCoordinates m b i = 0
  rw [lfs_coords_add, Pi.add_apply, ha'] at hab'
  simpa using hab'

/-- Products of arrays on the levels `r` and `s` lie on the level `r + s`. -/
private theorem lf_level_mul {R : Type*} [CommRing R] {i : Fin m} {r s : ℝ}
    {x y : Hilbert16.Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ lfLevel i r) (hy : Function.support y.coeff ⊆ lfLevel i s) :
    Function.support (x * y).coeff ⊆ lfLevel i (r + s) := by
  intro e he
  obtain ⟨μ, hμ, η, hη, rfl⟩ := Hilbert16.Retest.CoefficientArray.support_mul_subset x y he
  exact lfLevel_add i (hx hμ) (hy hη)

/-- Powers of an array on the level `r` lie on the level `k r`. -/
private theorem lf_level_pow {R : Type*} [CommRing R] {i : Fin m} {r : ℝ}
    {x : Hilbert16.Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ lfLevel i r) (k : ℕ) :
    Function.support (x ^ k).coeff ⊆ lfLevel i ((k : ℝ) * r) := by
  induction k with
  | zero =>
    rw [pow_zero]
    intro e he
    have hz : e = 0 := by
      by_contra h
      rw [Function.mem_support, Hilbert16.Retest.CoefficientArray.coeff_one, if_neg h] at he
      exact he rfl
    subst hz
    have h0 : ((0 : ℕ) : ℝ) * r = 0 := by simp
    rw [h0]
    exact lfLevel_zero_mem i
  | succ k ih =>
    rw [pow_succ]
    have e : ((k + 1 : ℕ) : ℝ) * r = (k : ℝ) * r + r := by push_cast; ring
    rw [e]
    exact lf_level_mul ih hx

/-- The inverse of a unit on the level zero lies on the level zero. -/
private theorem lf_level_inv {R : Type*} [CommRing R] {i : Fin m}
    {x : Hilbert16.Retest.CoefficientArray m R}
    (hx : Function.support x.coeff ⊆ lfLevel i 0) :
    Function.support (Ring.inverse x).coeff ⊆ lfLevel i 0 := by
  by_cases hu : IsUnit x
  · refine lfs_mul_eq_one (T := lfLevel i 0) (lfLevel_zero_mem i) ?_ ?_ hx (Ring.mul_inverse_cancel x hu)
    · intro a ha b hb
      have h := lfLevel_add i ha hb
      rwa [add_zero] at h
    · exact fun a ha b hab => lfLevel_sub_mem i ha hab
  · rw [Ring.inverse_non_unit x hu]
    intro e he
    simp at he

/-- A monomial times a constant array is supported at the monomial exponent. -/
private theorem lf_monomial_const_support {n : ℕ} {b : Space n} (ν : Space m) (g : Space n → ℂ) :
    Function.support (flagMonomial (b := b) m ν * flagConstant (b := b) m g).coeff ⊆
      {exponentOfCoordinates m ν} := by
  intro e he
  obtain ⟨μ, hμ, η, hη, rfl⟩ := Hilbert16.Retest.CoefficientArray.support_mul_subset _ _ he
  have hμ' : μ ∈ Function.support
      (Hilbert16.Retest.CoefficientArray.single (exponentOfCoordinates m ν)
        (1 : ComplexOrdinaryGerm b)).coeff := hμ
  have hη' : η ∈ Function.support
      (Hilbert16.Retest.CoefficientArray.single (0 : Hilbert16.Retest.FlagExponent m)
        (ordinaryGermAt b g)).coeff := hη
  have h1 := Hilbert16.Retest.CoefficientArray.support_single_subset _ _ hμ'
  have h2 := Hilbert16.Retest.CoefficientArray.support_single_subset _ _ hη'
  rw [Set.mem_singleton_iff] at h1 h2 ⊢
  simp only [h1, h2, add_zero]

/-- A monomial times a constant array lies on the level of its exponent's leading coordinate. -/
private theorem lf_monomial_level {n : ℕ} {b : Space n} (i : Fin m) (ν : Space m) (g : Space n → ℂ) :
    Function.support (flagMonomial (b := b) m ν * flagConstant (b := b) m g).coeff ⊆
      lfLevel i (ν i) := by
  intro e he
  have h := lf_monomial_const_support ν g he
  rw [Set.mem_singleton_iff] at h
  rw [h]
  show exponentCoordinates m (exponentOfCoordinates m ν) i = ν i
  rw [exponentCoordinates_ofCoordinates]

/-- A constant array lies on the zero level. -/
private theorem lf_const_level {n : ℕ} {b : Space n} (i : Fin m) (g : Space n → ℂ) :
    Function.support (flagConstant (b := b) m g).coeff ⊆ lfLevel i 0 := by
  intro e he
  have h : e ∈ ({0} : Set (Hilbert16.Retest.FlagExponent m)) := by
    have h1 : e ∈ Function.support
        (Hilbert16.Retest.CoefficientArray.single (0 : Hilbert16.Retest.FlagExponent m)
          (ordinaryGermAt b g)).coeff := he
    exact Hilbert16.Retest.CoefficientArray.support_single_subset _ _ h1
  rw [Set.mem_singleton_iff] at h
  rw [h]
  exact lfLevel_zero_mem i

/-- The formal layer exponential lies on the level of the leading coefficient. -/
private theorem lf_formalDecay_level {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) :
    Function.support (formalDecay D (A.clockExpression 0)).coeff ⊆
      lfLevel (layerLeadNode A) (layerLeadCoeff A) := by
  rw [lf_formalDecay_primary A]
  exact lf_monomial_level (b := b) (layerLeadNode A) (layerPrimary A).coefficient _

/-- The formal clock lies on the zero level of the leading coordinate, because every clock node
at or after the leading node has zero coefficient at the leading node (triangularity). -/
private theorem lf_formalClock_level {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) :
    Function.support (formalClock D (A.clockExpression 0)).coeff ⊆
      lfLevel (layerLeadNode A) 0 := by
  rw [lf_formalClock_primary A]
  refine lfs_add ?_ (lf_const_level (b := b) (layerLeadNode A) _)
  refine lfs_sum Finset.univ _ fun j _ => ?_
  by_cases hc : (layerPrimary A).coefficient j = 0
  · simp only [hc, Complex.ofReal_zero, lf_const_zero, zero_mul]
    intro e he
    simp at he
  · have hj : layerLeadNode A ≤ j :=
      not_lt.1 fun h => hc ((layerPrimary A).positive_leading.choose_spec.2 j h)
    have hF : F.coefficient j (layerLeadNode A) = 0 := F.triangular j (layerLeadNode A) hj
    have hz : (0 : ℝ) + (-(F.coefficient j)) (layerLeadNode A) = 0 := by simp [hF]
    have hx := lf_const_level (b := b) (layerLeadNode A) (fun _ => ((layerPrimary A).coefficient j : ℂ))
    have hy : Function.support (formalScale D j).coeff ⊆
        lfLevel (layerLeadNode A) ((-(F.coefficient j)) (layerLeadNode A)) := by
      unfold formalScale
      exact lf_monomial_level (b := b) (layerLeadNode A) _ _
    have h := lf_level_mul hx hy
    rw [hz] at h
    exact h


/- Proof sketch. Write `P := layerPresentation X C word (layerChartData A) 0 0`, `Y := layerChartData A`,
`i := layerLeadNode A`, `c := (layerPrimary A).coefficient`, `o := Y.clock.value`, `B_l := E.background · l` (chart
backgrounds, real on the real ball: `FlagChartExtension` agreement with `D.background`; `Y.clock.real_agreement`,
`(Y.bounded j).real_agreement`); the clock expression is primary with coefficients `c` (`layer_clock_primary`,
`layerPrimary`). Germs of functions agreeing on a real neighbourhood of `b` are equal (`ordinaryGermAt`,
`ComplexOrdinaryGerm.ofFun_eq_iff`). (1) `flagEvaluation_coordinate` for slot `0`: `monomial c * constant (e^{-o})` is
`formalDecay`. (2) `A₀ y₁ (1 + Θ)`: by `flagEvaluation_mul`/`_add`/`_ordinary`/`_coordinate`, `Θ ↦ ∑_l (c_l/A₀) R_l + (o/A₀) h`
with `R_l := monomial (F_i - F_l) e^{B_l - B_i}` (used ratios; unused slots have coefficient `0`) and
`h := monomial F_i e^{-B_i}/A₀`; with `formalScale D l = monomial (-F_l) e^{B_l}` one checks
`A₀ (monomial (c - F_i) e^{B_i - o}) (1 + Θ) = (∑_l c_l formalScale l + o) * monomial c e^{-o}` (`monomial_mul`: exponents add;
constants multiply; `formalScale i * h = 1/A₀`; `formalScale i * R_l = formalScale l`), i.e. `formalClock * formalDecay`.
(3) `y₂ (1 + Θ)⁻¹`: `flagEvaluation_inverse` with `f := 1 + Θ` (unit: constant term `1`, positive exponents elsewhere) and (2)
give `h * Ring.inverse (1 + Θ̂) = Ring.inverse (A₀ formalScale i (1 + Θ̂)) = Ring.inverse formalClock`. (4) The derived
coefficient at the bounded point is a function of the ordinary inputs (`flagEvaluation_ordinary`); at real points the complex
bounded point is the complexified real one (`layerBoundedPointAt`, `layerComplexLayout`, real agreement). (5) Exponents of
`ζ^a Q^ℓ y^d` lie in the monoid of the presentation exponents with node-`i` coordinate `A₀ (a + ℓ)` (`ζ`, `Q` have node-`i`
coordinate `A₀`, `y` and the ratio and `h` monomials `0`), so other coordinates give coefficient `0`. -/
/-- The flag evaluations of the layer exponential, the clock-weighted layer exponential and the inverse clock are the
formal arrays of the extracted layer array, those of the derived coefficients are their germs, and the coefficients of
products of the formal arrays vanish off the charge. Source: `07-regular.tex:433–503`. -/
theorem layer_flagEvaluation (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.layer S C) D) :
    (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 0) =
        formalDecay D (A.clockExpression 0) ∧
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) =
        formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0) ∧
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) =
        Ring.inverse (formalClock D (A.clockExpression 0)) ∧
      (∀ κ ℓ d, (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y => layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt (layerChartData A) y.2)) =
        flagConstant m fun t => layerJetCoefficient C word X.coefficient κ ℓ d
          (layerBoundedArguments C (A.boundedArguments t))) ∧
      ∀ (a₀ ℓ d : ℕ) (ν : Space m), ν (layerLeadNode A) ≠ layerLeadCoeff A * (a₀ + ℓ) →
        (formalDecay D (A.clockExpression 0) ^ a₀ *
            (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0)) ^ ℓ *
              Ring.inverse (formalClock D (A.clockExpression 0)) ^ d).coeff (exponentOfCoordinates m ν) = 0 := by
  have hA : layerLeadCoeff A ≠ 0 := (layerLeadCoeff_pos A).ne'
  obtain ⟨hS1, hSinv, hfg⟩ := lf_theta_inverse X C word (layerChartData A)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lf_slot_zero X C word (layerChartData A), lf_formalDecay_primary A]
  · have hmul : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (layerLeadCoeff A : ℂ) * y.1 1 * (1 + layerTheta (layerChartData A) y)) =
        (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (layerLeadCoeff A : ℂ) * y.1 1) *
        (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + layerTheta (layerChartData A) y) :=
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation_mul
        (lf_sa_const_mul_coord (layerPresentation X C word (layerChartData A) 0 0) _ (1 : Fin (m + 3))) hS1
    have hEA : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (layerLeadCoeff A : ℂ) * y.1 1) =
        flagConstant (b := b) m (fun _ => (layerLeadCoeff A : ℂ)) *
          (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
            (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 1) :=
      lf_eval_mul_const (layerPresentation X C word (layerChartData A) 0 0) _
        (lf_sa_coord (layerPresentation X C word (layerChartData A) 0 0) (1 : Fin (m + 3)))
    have hWH : flagConstant (b := b) m (fun _ => (layerLeadCoeff A : ℂ)) *
        (flagMonomial (b := b) m ((layerPrimary A).coefficient - F.coefficient (layerLeadNode A)) *
          flagConstant (b := b) m (fun t => ((Real.exp (D.background t (layerLeadNode A) -
            (layerPrimary A).ordinary.value t) : ℝ) : ℂ))) *
        (flagMonomial (b := b) m (F.coefficient (layerLeadNode A)) *
          flagConstant (b := b) m (fun t => ((Real.exp (-D.background t (layerLeadNode A)) /
            layerLeadCoeff A : ℝ) : ℂ))) =
        flagMonomial (b := b) m (layerPrimary A).coefficient *
          flagConstant (b := b) m (fun t => ((Real.exp (-(layerPrimary A).ordinary.value t) : ℝ) : ℂ)) :=
      lf_W_H (b := b) _ _ _ hA (lf_bg_analytic (layerLeadNode A))
        ((layerPrimary A).ordinary.analytic b D.ordinary_contains)
    rw [hmul, hEA, lf_slot_one X C word (layerChartData A), lf_U_eq X C word (layerChartData A) hA,
      lf_formalDecay_primary A, ← hWH]
    ring
  · have hm3 : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2 * (1 + layerTheta (layerChartData A) y)⁻¹) =
        (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => y.1 2) *
        (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (1 + layerTheta (layerChartData A) y)⁻¹) :=
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation_mul
        (lf_sa_coord (layerPresentation X C word (layerChartData A) 0 0) (2 : Fin (m + 3))) hSinv
    have hinv3 : (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
        (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => (1 + layerTheta (layerChartData A) y)⁻¹) =
        Ring.inverse ((layerPresentation X C word (layerChartData A) 0 0).flagEvaluation
          (fun y : (Fin (m + 3) → ℂ) × ComplexSpace n => 1 + layerTheta (layerChartData A) y)) :=
      (layerPresentation X C word (layerChartData A) 0 0).flagEvaluation_inverse hS1 hSinv hfg
    have hHu : IsUnit (flagMonomial (b := b) m (F.coefficient (layerLeadNode A)) *
        flagConstant (b := b) m (fun t => ((Real.exp (-D.background t (layerLeadNode A)) /
          layerLeadCoeff A : ℝ) : ℂ))) :=
      IsUnit.of_mul_eq_one _ (lf_H_mul_inv (b := b) (F.coefficient (layerLeadNode A))
        (layerLeadCoeff A) hA (lf_bg_analytic (layerLeadNode A)))
    rw [hm3, hinv3, lf_U_eq X C word (layerChartData A) hA, lf_slot_two X C word (layerChartData A),
      Ring.inverse_mul (Or.inr hHu), ← mul_assoc, Ring.mul_inverse_cancel _ hHu, one_mul]
  · intro κ ℓ d
    have e := lf_eval_ordinary (layerPresentation X C word (layerChartData A) 0 0)
      (fun w => layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt (layerChartData A) w))
    refine e.trans ?_
    apply lf_const_congr
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds b (layerChartExtension A).radius_positive)
      fun t ht => ?_
    dsimp only
    rw [lf_bounded_point_real (layerChartData A) ht]
  · intro a₀ ℓ d ν hν
    have hD := lf_formalDecay_level A
    have hCl := lf_formalClock_level A
    have hP1 := lf_level_pow hD a₀
    have hQ := lf_level_mul hCl hD
    have hP2 := lf_level_pow hQ ℓ
    have hIv := lf_level_inv (i := layerLeadNode A) hCl
    have hP3 := lf_level_pow hIv d
    have hprod := lf_level_mul (lf_level_mul hP1 hP2) hP3
    by_contra hne
    have hmem := Function.mem_support.2 hne
    have hval : exponentOfCoordinates m ν ∈ lfLevel (layerLeadNode A)
        ((a₀ : ℝ) * layerLeadCoeff A + (ℓ : ℝ) * (0 + layerLeadCoeff A) + (d : ℝ) * 0) :=
      hprod hmem
    have hc2 : exponentCoordinates m (exponentOfCoordinates m ν) (layerLeadNode A) =
        (a₀ : ℝ) * layerLeadCoeff A + (ℓ : ℝ) * (0 + layerLeadCoeff A) + (d : ℝ) * 0 := hval
    rw [exponentCoordinates_ofCoordinates] at hc2
    apply hν
    rw [hc2]
    ring

end Hilbert16.OneRateLayers

import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralGraphCongr
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.TransformZero
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The lateral fiber changes of two inner moduli seeing the same profiles -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Topology Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-! ### Geometry of the extended lateral polygon -/

/-- The extended lateral domain is open. -/
private lemma lat_domain_isOpen (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) :
    IsOpen (G.domain upper q R) := by
  have hif : Continuous fun w : ℂ => (if upper then w.im else -w.im) := by
    cases upper <;> simp <;> fun_prop
  have hP : IsOpen {w : ℂ | -G.factor * R < w.re ∧ w.re < G.factor * R ∧
      |w.im| < G.slope * (G.factor * R - |w.re|) ∧
      G.obstacle * q - G.tilt * |w.re| < (if upper then w.im else -w.im)} := by
    simp only [setOf_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter
        ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) hif)))
  exact (hP.union Metric.isOpen_ball).union Metric.isOpen_ball

/-- The lateral domain shrinks as the inner modulus grows. -/
private lemma lat_domain_mono (G : AdditiveLateralGeometry) (upper : Bool) {q₁ q₂ R : ℝ}
    (hq : q₁ ≤ q₂) : G.domain upper q₂ R ⊆ G.domain upper q₁ R := by
  intro w hw
  rcases hw with (⟨h1, h2, h3, h4⟩ | h1) | h1
  · refine Or.inl (Or.inl ⟨h1, h2, h3, ?_⟩)
    have hob : G.obstacle * q₁ ≤ G.obstacle * q₂ :=
      mul_le_mul_of_nonneg_left hq G.obstacle_positive.le
    linarith
  · exact Or.inl (Or.inr h1)
  · exact Or.inr h1

/-- The origin lies outside the lateral domain. -/
private lemma lat_zero_not_mem (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ}
    (hq : G.threshold < q) (hR : 4 * q < R) : (0 : ℂ) ∉ G.domain upper q R := by
  intro h
  have hR4 : 4 < R := by linarith [G.threshold_large]
  have hq1 : 1 < q := by linarith [G.threshold_large]
  have hfR : 0 < G.factor * R := by nlinarith [G.factor_large]
  rcases h with (⟨h1, h2, h3, h4⟩ | h1) | h1
  · simp at h4
    nlinarith [G.obstacle_positive]
  · rw [Metric.mem_ball, dist_zero_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hfR] at h1
    nlinarith [G.vertexRadius_small, G.factor_large]
  · rw [Metric.mem_ball, dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hfR] at h1
    nlinarith [G.vertexRadius_small, G.factor_large]

/-- The two real vertices `± factor · R` lie in the lateral domain. -/
private lemma lat_vertex_mem (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ}
    (hq : G.threshold < q) (hR : 4 * q < R) :
    ((G.factor * R : ℝ) : ℂ) ∈ G.domain upper q R ∧
      ((-(G.factor * R : ℝ) : ℝ) : ℂ) ∈ G.domain upper q R := by
  have hR4 : 4 < R := by linarith [G.threshold_large]
  have hfR : 0 < G.factor * R := by nlinarith [G.factor_large]
  constructor
  · exact Or.inr (Metric.mem_ball_self G.vertexRadius_positive)
  · rw [Complex.ofReal_neg]
    exact Or.inl (Or.inr (Metric.mem_ball_self G.vertexRadius_positive))

/-- A convex combination of two positive numbers is positive. -/
private lemma lat_convex_pos {a b P Q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hP : 0 < P) (hQ : 0 < Q) : 0 < a * P + b * Q := by
  have ha' : a = 1 - b := by linarith
  subst ha'
  rcases hb.eq_or_lt with h | h
  · subst h
    simp only [sub_zero, zero_mul, add_zero, one_mul]
    exact hP
  · nlinarith [mul_pos h hQ, mul_nonneg ha hP.le]

/-- A convex combination of two numbers below `c` is below `c`. -/
private lemma lat_convex_lt {a b p q c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : p < c) (hq : q < c) : a * p + b * q < c := by
  have := lat_convex_pos ha hb hab (sub_pos.mpr hp) (sub_pos.mpr hq)
  have e : a * (c - p) + b * (c - q) = c - (a * p + b * q) := by linear_combination c * hab
  linarith

/-- The polygonal part of the extended lateral domain is star-shaped about a point on the
symmetry axis, hence preconnected. -/
private lemma lat_polygon_preconnected (f s o t q R : ℝ) (upper : Bool)
    (hf : 8 < f) (hs : 2 < s) (ht0 : 0 < t) (ht1 : t < 1 / 8) (ho0 : 0 < o) (ho1 : o < t / 4)
    (hq : 1 < q) (hR : 4 * q < R) :
    IsPreconnected (additivePolygon f s o t q R upper) := by
  have hR0 : 0 < R := by linarith
  have hfR : 0 < f * R := by nlinarith
  have hfR8 : 8 * R < f * R := by nlinarith
  obtain ⟨σ, hσ2, hσabs, hEσ⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ |σ| = 1 ∧
      ∀ w : ℂ, (if upper then w.im else -w.im) = σ * w.im := by
    cases upper
    · exact ⟨-1, by norm_num, by norm_num, fun w => by simp⟩
    · exact ⟨1, by norm_num, by norm_num, fun w => by simp⟩
  have hEσr : ∀ X : ℝ, (if upper then X else -X) = σ * X := by
    intro X
    have := hEσ ⟨0, X⟩
    simpa using this
  have ho1' : o < 1 / 32 := by linarith
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = s * (f * R) / 2 := ⟨_, rfl⟩
  have hsfR : 0 < s * (f * R) := by nlinarith
  have hYpos : 0 < Y := by rw [hYdef]; positivity
  have hYA : Y < s * (f * R) := by rw [hYdef]; linarith
  have hoY : o * q < Y := by
    rw [hYdef]
    have h1 : o * q < (1 / 32) * q := mul_lt_mul_of_pos_right ho1' (by linarith)
    nlinarith
  have hpP : (⟨0, σ * Y⟩ : ℂ) ∈ additivePolygon f s o t q R upper := by
    simp only [additivePolygon, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show -f * R < 0
      nlinarith
    · show (0 : ℝ) < f * R
      exact hfR
    · show |σ * Y| < s * (f * R - |(0 : ℝ)|)
      rw [abs_zero, sub_zero, abs_mul, hσabs, abs_of_pos hYpos]
      linarith
    · show o * q - t * |(0 : ℝ)| < (if upper then σ * Y else -(σ * Y))
      rw [hEσr, ← mul_assoc, hσ2, one_mul, abs_zero, mul_zero, sub_zero]
      linarith
  have hstar : ∀ y ∈ additivePolygon f s o t q R upper,
      ∀ z ∈ segment ℝ (⟨0, σ * Y⟩ : ℂ) y, z ∈ additivePolygon f s o t q R upper := by
    intro y hy z hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have ha' : a = 1 - b := by linarith
    subst ha'
    simp only [additivePolygon, Set.mem_setOf_eq] at hy ⊢
    obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
    rw [hEσ] at hy4
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    try dsimp only
    simp only [mul_zero, zero_add]
    have hx1 : -f * R < b * y.re := by
      rcases hb.eq_or_lt with hb0 | hbpos
      · rw [← hb0]; linarith
      · nlinarith [mul_pos hbpos (show 0 < y.re + f * R by linarith), mul_nonneg ha hfR.le]
    have hx2 : b * y.re < f * R := by
      rcases hb.eq_or_lt with hb0 | hbpos
      · rw [← hb0]; linarith
      · nlinarith [mul_pos hbpos (show 0 < f * R - y.re by linarith), mul_nonneg ha hfR.le]
    have habs1 : |(1 - b) * (σ * Y) + b * y.im| ≤ (1 - b) * Y + b * |y.im| := by
      calc _ ≤ |(1 - b) * (σ * Y)| + |b * y.im| := abs_add_le _ _
        _ = (1 - b) * Y + b * |y.im| := by
          rw [abs_mul, abs_mul, abs_mul, hσabs, abs_of_nonneg ha, abs_of_pos hYpos,
            abs_of_nonneg hb]
          ring
    have hX : |y.im| + s * |y.re| < s * (f * R) := by nlinarith
    have hXY := lat_convex_lt (a := 1 - b) (b := b) ha hb (by ring) hYA hX
    have hbabs : |b * y.re| = b * |y.re| := by rw [abs_mul, abs_of_nonneg hb]
    refine ⟨hx1, hx2, ?_, ?_⟩
    · rw [hbabs]
      have : s * (f * R - b * |y.re|) = s * (f * R) - s * (b * |y.re|) := by ring
      rw [this]
      nlinarith
    · have e : σ * ((1 - b) * (σ * Y) + b * y.im) = (1 - b) * Y + b * (σ * y.im) := by
        linear_combination ((1 - b) * Y) * hσ2
      rw [hEσr, e, hbabs]
      have hP : 0 < Y - o * q := by linarith
      have hQ : 0 < σ * y.im - (o * q - t * |y.re|) := by linarith
      have := lat_convex_pos ha hb (by ring) hP hQ
      nlinarith
  have hconv : IsPreconnected (additivePolygon f s o t q R upper) := by
    refine isPreconnected_of_forall (⟨0, σ * Y⟩ : ℂ) ?_
    intro y hy
    exact ⟨segment ℝ (⟨0, σ * Y⟩ : ℂ) y, fun z hz => hstar y hy z hz,
      left_mem_segment ℝ _ _, right_mem_segment ℝ _ _, (convex_segment _ _).isPreconnected⟩
  exact hconv

/-- The lateral domain is preconnected. -/
private lemma lat_domain_preconnected (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ}
    (hq : G.threshold < q) (hR : 4 * q < R) : IsPreconnected (G.domain upper q R) := by
  have hq1 : 1 < q := by linarith [G.threshold_large]
  have hR0 : 0 < R := by linarith
  have hfR8 : 8 * R < G.factor * R := by nlinarith [G.factor_large]
  have hfR0 : 0 < G.factor * R := by linarith
  have hPc := lat_polygon_preconnected G.factor G.slope G.obstacle G.tilt q R upper G.factor_large
    G.slope_large G.tilt_positive (by linarith [G.tilt_small]) G.obstacle_positive G.obstacle_small
    hq1 hR
  have hvr0 := G.vertexRadius_positive
  have hvr1 := G.vertexRadius_small
  have hpos : 0 < G.factor * R - G.vertexRadius / 2 := by linarith
  have hoq : G.obstacle * q < G.tilt * (G.factor * R - G.vertexRadius / 2) := by
    have h1 : G.obstacle * q < G.tilt / 4 * q :=
      mul_lt_mul_of_pos_right G.obstacle_small (by linarith)
    have h2 : G.tilt / 4 * q < G.tilt * (G.factor * R - G.vertexRadius / 2) := by
      nlinarith [G.tilt_positive]
    linarith
  have hpolyR : ((G.factor * R - G.vertexRadius / 2 : ℝ) : ℂ) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    simp only [additivePolygon, Set.mem_setOf_eq, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [abs_zero, abs_of_pos hpos]
      have : 0 < G.slope * (G.vertexRadius / 2) :=
        mul_pos (by linarith [G.slope_large]) (by linarith)
      nlinarith
    · rw [abs_of_pos hpos]
      split_ifs <;> linarith
  have hpolyL : ((-(G.factor * R - G.vertexRadius / 2) : ℝ) : ℂ) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    simp only [additivePolygon, Set.mem_setOf_eq, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [abs_zero, abs_neg, abs_of_pos hpos]
      have : 0 < G.slope * (G.vertexRadius / 2) :=
        mul_pos (by linarith [G.slope_large]) (by linarith)
      nlinarith
    · rw [abs_neg, abs_of_pos hpos]
      split_ifs <;> linarith
  have hbR : ((G.factor * R - G.vertexRadius / 2 : ℝ) : ℂ) ∈
      Metric.ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hbL : ((-(G.factor * R - G.vertexRadius / 2) : ℝ) : ℂ) ∈
      Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_neg, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hPB : IsPreconnected (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∪
      Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius) :=
    IsPreconnected.union _ hpolyL hbL hPc (convex_ball _ _).isPreconnected
  exact IsPreconnected.union _ (Or.inl hpolyR) hbR hPB (convex_ball _ _).isPreconnected

/-! ### Scalar and vector ODE facts on a segment -/

/-- Uniqueness for an ODE on `[0, 1]` with a Lipschitz right-hand side on a fixed ball. -/
private lemma lat_seg_uniq {Φ : ℝ → ℂ → ℂ} {K : NNReal} {ρ : ℝ}
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzOnWith K (Φ t) (Metric.closedBall (0 : ℂ) ρ))
    {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hf' : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (Φ t (f t)) (Ici t) t)
    (hg' : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt g (Φ t (g t)) (Ici t) t)
    (hfs : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ Metric.closedBall (0 : ℂ) ρ)
    (hgs : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Metric.closedBall (0 : ℂ) ρ) (h0 : f 0 = g 0) :
    f 1 = g 1 := by
  have key := ODE_solution_unique_of_mem_Icc_right (v := Φ) (s := fun _ => Metric.closedBall (0 : ℂ) ρ)
    (K := K) (a := 0) (b := 1) (f := f) (g := g)
    (fun t ht => hΦ t (Ico_subset_Icc_self ht)) hf
    (fun t ht => hf' t ht) (fun t ht => hfs t (Ico_subset_Icc_self ht))
    hg (fun t ht => hg' t ht) (fun t ht => hgs t (Ico_subset_Icc_self ht)) h0
  exact key ⟨zero_le_one, le_rfl⟩

/-- The equation right-hand side is Lipschitz in the state variable on the state ball,
uniformly over points whose inner clock has modulus at least `δ`. -/
private lemma lat_eq_lipschitz {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q R δ : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R) (hδ : 0 < δ)
    (c : ℂ) {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    (hδx : δ ≤ ‖x.2.1‖) :
    LipschitzOnWith (Real.toNNReal (‖c‖ * (|S.sign| * (5 / 4) + 2 * S.field.bound / (S.stateRadius * δ))))
      (fun v => c * additiveAEquation L.geometry S upper q R x v)
      (Metric.closedBall (0 : ℂ) L.stateRadius) := by
  have hLS : L.stateRadius < S.stateRadius / 4 := L.stateRadius_small
  have hSr := S.stateRadius_positive
  have hLpos := L.stateRadius_positive
  have hBpos := S.field.bound_positive
  have hargs_diff : ∀ y : ℂ,
      DifferentiableAt ℂ (fun v => additiveAArguments L.geometry S upper q R x v) y := by
    intro y
    apply differentiableAt_pi.2
    intro i
    unfold additiveAArguments
    refine Fin.addCases (fun k => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      refine Fin.addCases (fun k' => ?_) (fun j' => ?_) k
      · simp only [Fin.append_left]
        exact differentiableAt_const _
      · simp only [Fin.append_right]
        exact differentiableAt_id
    · simp only [Fin.append_right]
      exact differentiableAt_const _
  have hΦd : ∀ z : ℂ, ‖z‖ < S.stateRadius →
      DifferentiableAt ℂ (fun v => S.field.value (additiveAArguments L.geometry S upper q R x v)) z := by
    intro z hz
    exact DifferentiableAt.comp (g := S.field.value) z
      ((S.field.analytic _ (L.field_room upper q R x z hq hR hx hz)).differentiableAt)
      (hargs_diff z)
  have hball : ∀ y : ℂ, ‖y‖ ≤ L.stateRadius → ∀ z : ℂ, ‖z - y‖ ≤ S.stateRadius / 2 →
      ‖z‖ < S.stateRadius := by
    intro y hy z hz
    have := norm_le_insert' z y
    linarith
  have hderiv : ∀ y : ℂ, ‖y‖ ≤ L.stateRadius →
      ‖deriv (fun v => S.field.value (additiveAArguments L.geometry S upper q R x v)) y‖ ≤
        S.field.bound / (S.stateRadius / 2) := by
    intro y hy
    have hRc : (0 : ℝ) < S.stateRadius / 2 := by positivity
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hRc
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball y hRc.ne']
      intro z hz
      have hzn : ‖z - y‖ ≤ S.stateRadius / 2 := by
        have := Metric.mem_closedBall.mp hz
        rwa [dist_eq_norm] at this
      exact (hΦd z (hball y hy z hzn)).differentiableWithinAt
    · intro z hz
      have hzn : ‖z - y‖ ≤ S.stateRadius / 2 := by
        have := Metric.mem_sphere.mp hz
        rw [dist_eq_norm] at this
        linarith
      exact S.field.bounded _ (L.field_room upper q R x z hq hR hx (hball y hy z hzn))
  have hΦlip : ∀ v ∈ Metric.closedBall (0 : ℂ) L.stateRadius,
      ∀ w ∈ Metric.closedBall (0 : ℂ) L.stateRadius,
      ‖S.field.value (additiveAArguments L.geometry S upper q R x v) -
          S.field.value (additiveAArguments L.geometry S upper q R x w)‖ ≤
        S.field.bound / (S.stateRadius / 2) * ‖v - w‖ := by
    intro v hv w hw
    have hf : ∀ y ∈ Metric.closedBall (0 : ℂ) L.stateRadius,
        DifferentiableAt ℂ (fun v => S.field.value (additiveAArguments L.geometry S upper q R x v)) y :=
      fun y hy => hΦd y (by have := mem_closedBall_zero_iff.mp hy; linarith)
    have hb : ∀ y ∈ Metric.closedBall (0 : ℂ) L.stateRadius,
        ‖deriv (fun v => S.field.value (additiveAArguments L.geometry S upper q R x v)) y‖ ≤
          S.field.bound / (S.stateRadius / 2) :=
      fun y hy => hderiv y (mem_closedBall_zero_iff.mp hy)
    exact Convex.norm_image_sub_le_of_norm_deriv_le hf hb (convex_closedBall _ _) hw hv
  have hZ : ‖lateralSlowProfiles L.geometry S.slow upper q R x (Fin.last S.slow.count)‖ ≤ 1 / 4 := by
    have h0 := L.profile_room upper q R x hq hR hx
    have h1 := norm_le_pi_norm (lateralSlowProfiles L.geometry S.slow upper q R x) (Fin.last S.slow.count)
    have h2 : min S.profileRadius (1 / 4) ≤ 1 / 4 := min_le_right _ _
    linarith
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  have hK : (0 : ℝ) ≤ ‖c‖ * (|S.sign| * (5 / 4) + 2 * S.field.bound / (S.stateRadius * δ)) := by
    have : 0 ≤ 2 * S.field.bound / (S.stateRadius * δ) := by positivity
    positivity
  rw [Real.coe_toNNReal _ hK, dist_eq_norm, dist_eq_norm]
  have hEsplit : additiveAEquation L.geometry S upper q R x v - additiveAEquation L.geometry S upper q R x w =
      (S.sign : ℂ) * (1 + lateralSlowProfiles L.geometry S.slow upper q R x (Fin.last S.slow.count)) * (v - w) +
        (S.field.value (additiveAArguments L.geometry S upper q R x v) -
          S.field.value (additiveAArguments L.geometry S upper q R x w)) / x.2.1 := by
    unfold additiveAEquation additiveAFieldValue
    ring
  have hA : ‖(S.sign : ℂ) * (1 + lateralSlowProfiles L.geometry S.slow upper q R x (Fin.last S.slow.count)) * (v - w)‖ ≤
      |S.sign| * (5 / 4) * ‖v - w‖ := by
    have h1Z : ‖1 + lateralSlowProfiles L.geometry S.slow upper q R x (Fin.last S.slow.count)‖ ≤ 5 / 4 := by
      calc _ ≤ ‖(1 : ℂ)‖ + ‖lateralSlowProfiles L.geometry S.slow upper q R x (Fin.last S.slow.count)‖ :=
            norm_add_le _ _
        _ ≤ 5 / 4 := by rw [norm_one]; linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hn : 0 ≤ ‖v - w‖ := norm_nonneg _
    have hs : 0 ≤ |S.sign| := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h1Z hs, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1Z hs) hn]
  have hB' : ‖(S.field.value (additiveAArguments L.geometry S upper q R x v) -
          S.field.value (additiveAArguments L.geometry S upper q R x w)) / x.2.1‖ ≤
      S.field.bound / (S.stateRadius / 2) * ‖v - w‖ / δ := by
    rw [norm_div]
    exact div_le_div₀ (by positivity) (hΦlip v hv w hw) hδ hδx
  rw [← mul_sub, hEsplit, norm_mul]
  calc ‖c‖ * ‖(S.sign : ℂ) * (1 + lateralSlowProfiles L.geometry S.slow upper q R x (Fin.last S.slow.count)) * (v - w) +
          (S.field.value (additiveAArguments L.geometry S upper q R x v) -
            S.field.value (additiveAArguments L.geometry S upper q R x w)) / x.2.1‖
      ≤ ‖c‖ * (|S.sign| * (5 / 4) * ‖v - w‖ + S.field.bound / (S.stateRadius / 2) * ‖v - w‖ / δ) :=
        mul_le_mul_of_nonneg_left (le_trans (norm_add_le _ _) (add_le_add hA hB')) (norm_nonneg _)
    _ = ‖c‖ * (|S.sign| * (5 / 4) + 2 * S.field.bound / (S.stateRadius * δ)) * ‖v - w‖ := by
        field_simp

/-- The argument vector of the field depends only on the profiles and the ordinary parameters. -/
private lemma lat_args_congr {S : AdditiveASpec} (G : AdditiveLateralGeometry) (upper : Bool)
    {q₁ q₂ R : ℝ} {x₁ x₂ : AdditiveLateralPoint S}
    (hp : lateralSlowProfiles G S.slow upper q₁ R x₁ = lateralSlowProfiles G S.slow upper q₂ R x₂)
    (ho : ∀ i : Fin S.ordinaryDimension,
      x₁.2.2 (Fin.natAdd (S.slow.count + 1) i) = x₂.2.2 (Fin.natAdd (S.slow.count + 1) i))
    (v : ℂ) :
    additiveAArguments G S upper q₁ R x₁ v = additiveAArguments G S upper q₂ R x₂ v := by
  unfold additiveAArguments
  have hn : (fun i : Fin S.ordinaryDimension => x₁.2.2 (Fin.natAdd (S.slow.count + 1) i)) =
      (fun i : Fin S.ordinaryDimension => x₂.2.2 (Fin.natAdd (S.slow.count + 1) i)) :=
    funext ho
  rw [hp, hn]

/-- The equation depends only on the profiles, the clock and the ordinary parameters. -/
private lemma lat_eq_congr {S : AdditiveASpec} (G : AdditiveLateralGeometry) (upper : Bool)
    {q₁ q₂ R : ℝ} {x₁ x₂ : AdditiveLateralPoint S} (hx : x₁.2.1 = x₂.2.1)
    (hp : lateralSlowProfiles G S.slow upper q₁ R x₁ = lateralSlowProfiles G S.slow upper q₂ R x₂)
    (ho : ∀ i : Fin S.ordinaryDimension,
      x₁.2.2 (Fin.natAdd (S.slow.count + 1) i) = x₂.2.2 (Fin.natAdd (S.slow.count + 1) i))
    (v : ℂ) :
    additiveAEquation G S upper q₁ R x₁ v = additiveAEquation G S upper q₂ R x₂ v := by
  unfold additiveAEquation additiveAFieldValue
  rw [lat_args_congr G upper hp ho v, hp, hx]

/-- The linear slope depends only on the same data as the equation. -/
private lemma lat_linSlope_congr {S : AdditiveASpec} (G : AdditiveLateralGeometry) (upper : Bool)
    {q₁ q₂ R : ℝ} {x₁ x₂ : AdditiveLateralPoint S} (hx : x₁.2.1 = x₂.2.1)
    (hp : lateralSlowProfiles G S.slow upper q₁ R x₁ = lateralSlowProfiles G S.slow upper q₂ R x₂)
    (ho : ∀ i : Fin S.ordinaryDimension,
      x₁.2.2 (Fin.natAdd (S.slow.count + 1) i) = x₂.2.2 (Fin.natAdd (S.slow.count + 1) i))
    {v₁ v₂ : ℂ} (hv : v₁ = v₂) :
    additiveALinearSlope G S upper q₁ R x₁ v₁ = additiveALinearSlope G S upper q₂ R x₂ v₂ := by
  have hF : additiveAFieldValue G S upper q₁ R x₁ = additiveAFieldValue G S upper q₂ R x₂ := by
    funext w
    exact congrArg S.field.value (lat_args_congr G upper hp ho w)
  unfold additiveALinearSlope additiveAStateSlope
  rw [hF, hp, hx, hv]

/-- The graph is continuous in the inner-clock variable on the lateral domain. -/
private lemma lat_graph_contOn {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {z : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : z ∈ L.geometry.innerRoom upper q R)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius R) :
    ContinuousOn (fun ζ : ℂ => L.graph upper q R (z, ζ, a)) (L.geometry.domain upper q R) := by
  have hmap : MapsTo (fun ζ : ℂ => (z, ζ, a)) (L.geometry.domain upper q R)
      (additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R) :=
    fun ζ hζ => ⟨hz, hζ, ha⟩
  exact (L.graph_analytic upper q R hq hR).continuousOn.comp (Continuous.continuousOn (by fun_prop)) hmap

/-- The coordinate change is continuous in the inner-clock variable for a fixed fiber point. -/
private lemma lat_transform_contOn {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {z : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : z ∈ L.geometry.innerRoom upper q R)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius R)
    {u : ℂ} (hu : ‖u‖ < L.stateRadius) :
    ContinuousOn (fun ζ : ℂ => L.transform upper q R (z, ζ, a) u) (L.geometry.domain upper q R) := by
  have hmap : MapsTo (fun ζ : ℂ => ((z, ζ, a), u)) (L.geometry.domain upper q R)
      {y : AdditiveLateralPoint S × ℂ | y.1 ∈ additiveAParameterDomain L.geometry S L.profileRadius
        L.parameterRadius upper q R ∧ ‖y.2‖ < L.stateRadius} :=
    fun ζ hζ => ⟨⟨hz, hζ, ha⟩, hu⟩
  exact (L.transform_analytic upper q R hq hR).continuousOn.comp
    (Continuous.continuousOn (by fun_prop)) hmap

/-- The linear slope of the equation is continuous along the lateral domain. -/
private lemma lat_lambda_continuousOn {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {z : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : z ∈ L.geometry.innerRoom upper q R)
    (ha : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius R) :
    ContinuousOn (fun ζ : ℂ => additiveALinearSlope L.geometry S upper q R (z, ζ, a)
      (L.graph upper q R (z, ζ, a))) (L.geometry.domain upper q R) := by
  have hUo := lat_domain_isOpen L.geometry upper q R
  have hLog : ContDiffOn ℂ 1 (fun ζ : ℂ => L.geometry.logarithm upper q R ζ)
      (L.geometry.domain upper q R) :=
    (L.geometry.analytic upper q R hq hR).contDiffOn hUo.uniqueDiffOn
  have hprofC : ∀ i : Fin (S.slow.count + 1), ContDiffOn ℂ 1
      (fun ζ : ℂ => lateralSlowProfiles L.geometry S.slow upper q R (z, ζ, a) i)
      (L.geometry.domain upper q R) := by
    intro i
    show ContDiffOn ℂ 1 (fun ζ : ℂ => a (Fin.castAdd S.ordinaryDimension i) *
      Complex.exp ((additiveSlowWeight S.slow i : ℂ) *
        (if 0 < additiveSlowWeight S.slow i then L.geometry.logarithm upper q R ζ else
          L.geometry.logarithm upper q R ζ - L.geometry.logarithm upper q R z))) _
    by_cases h : 0 < additiveSlowWeight S.slow i
    · simp only [if_pos h]
      exact contDiffOn_const.mul (ContDiffOn.cexp (contDiffOn_const.mul hLog))
    · simp only [if_neg h]
      exact contDiffOn_const.mul
        (ContDiffOn.cexp (contDiffOn_const.mul (hLog.sub contDiffOn_const)))
  set W : Set (ℂ × ℂ) := {p | p.1 ∈ L.geometry.domain upper q R ∧ ‖p.2‖ < S.stateRadius} with hWdef
  have hW : IsOpen W :=
    (hUo.preimage continuous_fst).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hArgs : ContDiffOn ℂ 1
      (fun p : ℂ × ℂ => additiveAArguments L.geometry S upper q R (z, p.1, a) p.2) W := by
    rw [contDiffOn_pi]
    intro i
    unfold additiveAArguments
    refine Fin.addCases (fun k => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      refine Fin.addCases (fun k' => ?_) (fun j' => ?_) k
      · simp only [Fin.append_left]
        exact (hprofC (Fin.castAdd 1 k')).comp contDiffOn_fst (fun p hp => hp.1)
      · simp only [Fin.append_right]
        exact contDiffOn_snd
    · simp only [Fin.append_right]
      exact contDiffOn_const
  have hΦ : ContDiffOn ℂ 1 (fun p : ℂ × ℂ => S.field.value
      (additiveAArguments L.geometry S upper q R (z, p.1, a) p.2)) W :=
    (S.field.analytic.contDiffOn S.field.domain_open.uniqueDiffOn).comp hArgs (fun p hp =>
      L.field_room upper q R (z, p.1, a) p.2 hq hR ⟨hz, hp.1, ha⟩ hp.2)
  have hΨc : ContinuousOn (fun p : ℂ × ℂ => fderiv ℂ (fun p : ℂ × ℂ => S.field.value
      (additiveAArguments L.geometry S upper q R (z, p.1, a) p.2)) p) W :=
    hΦ.continuousOn_fderiv_of_isOpen hW le_rfl
  have hgr : ContinuousOn (fun ζ : ℂ => L.graph upper q R (z, ζ, a)) (L.geometry.domain upper q R) :=
    lat_graph_contOn L upper hq hR hz ha
  have hgsmall : ∀ ζ ∈ L.geometry.domain upper q R, ‖L.graph upper q R (z, ζ, a)‖ < S.stateRadius := by
    intro ζ hζ
    have hx : (z, ζ, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius
        upper q R := ⟨hz, hζ, ha⟩
    have h1 := L.graph_small upper q R (z, ζ, a) hq hR hx
    have h2 := L.stateRadius_small
    have h3 := L.stateRadius_positive
    linarith
  have hpairC : ContinuousOn (fun ζ : ℂ => (ζ, L.graph upper q R (z, ζ, a)))
      (L.geometry.domain upper q R) :=
    continuousOn_id.prodMk hgr
  have hmapW : Set.MapsTo (fun ζ : ℂ => (ζ, L.graph upper q R (z, ζ, a)))
      (L.geometry.domain upper q R) W :=
    fun ζ hζ => ⟨hζ, hgsmall ζ hζ⟩
  have hΨline : ContinuousOn (fun ζ : ℂ => fderiv ℂ (fun p : ℂ × ℂ => S.field.value
      (additiveAArguments L.geometry S upper q R (z, p.1, a) p.2)) (ζ, L.graph upper q R (z, ζ, a))
      (0, 1)) (L.geometry.domain upper q R) :=
    ContinuousOn.clm_apply (hΨc.comp hpairC hmapW) continuousOn_const
  have hZc : ContinuousOn (fun ζ : ℂ => 1 + lateralSlowProfiles L.geometry S.slow upper q R (z, ζ, a)
      (Fin.last S.slow.count)) (L.geometry.domain upper q R) :=
    continuousOn_const.add (hprofC (Fin.last S.slow.count)).continuousOn
  have hnz : ∀ ζ ∈ L.geometry.domain upper q R, ζ ≠ 0 := fun ζ hζ h0 =>
    lat_zero_not_mem L.geometry upper hq hR (h0 ▸ hζ)
  have hdiv : ContinuousOn (fun ζ : ℂ => fderiv ℂ (fun p : ℂ × ℂ => S.field.value
      (additiveAArguments L.geometry S upper q R (z, p.1, a) p.2)) (ζ, L.graph upper q R (z, ζ, a))
      (0, 1) / ζ) (L.geometry.domain upper q R) :=
    hΨline.div continuousOn_id hnz
  have hRHS : ContinuousOn (fun ζ : ℂ => (S.sign : ℂ) * (1 + lateralSlowProfiles L.geometry S.slow upper q R
      (z, ζ, a) (Fin.last S.slow.count)) + fderiv ℂ (fun p : ℂ × ℂ => S.field.value
      (additiveAArguments L.geometry S upper q R (z, p.1, a) p.2)) (ζ, L.graph upper q R (z, ζ, a))
      (0, 1) / ζ) (L.geometry.domain upper q R) :=
    (continuousOn_const.mul hZc).add hdiv
  refine hRHS.congr (fun ζ hζ => ?_)
  have hd : HasFDerivAt (fun p : ℂ × ℂ => S.field.value
      (additiveAArguments L.geometry S upper q R (z, p.1, a) p.2))
      (fderiv ℂ (fun p : ℂ × ℂ => S.field.value
        (additiveAArguments L.geometry S upper q R (z, p.1, a) p.2)) (ζ, L.graph upper q R (z, ζ, a)))
      (ζ, L.graph upper q R (z, ζ, a)) :=
    ((hΦ.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hmapW hζ))).hasFDerivAt
  have hcurve : HasDerivAt (fun w : ℂ => (ζ, w)) ((0 : ℂ), (1 : ℂ)) (L.graph upper q R (z, ζ, a)) :=
    (hasDerivAt_const _ ζ).prodMk (hasDerivAt_id _)
  have hder := (HasFDerivAt.comp_hasDerivAt (L.graph upper q R (z, ζ, a)) hd hcurve).deriv
  dsimp only
  unfold additiveALinearSlope additiveAStateSlope additiveAFieldValue
  rw [← hder]
  rfl

/-! ### Coordinate change: bounds, vertex values, chain rule, identity theorem -/

/-- The coordinate change is analytic in the fiber variable on the state disk. -/
private lemma lat_transform_fiber_analytic {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R) :
    AnalyticOnNhd ℂ (fun w => L.transform upper q R x w) (Metric.ball (0 : ℂ) L.stateRadius) := by
  intro w hw
  have hA := L.transform_analytic upper q R hq hR (x, w) ⟨hx, mem_ball_zero_iff.mp hw⟩
  exact hA.comp (analyticAt_const.prod analyticAt_id)

/-- The coordinate change is bounded by the graph plus a multiple of the fiber variable. -/
private lemma lat_transform_bound {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {u : ℂ} (hu : ‖u‖ < L.stateRadius) :
    ‖L.transform upper q R x u‖ ≤ ‖L.graph upper q R x‖ + 5 / 4 * ‖u‖ := by
  have hb : ∀ w ∈ Metric.ball (0 : ℂ) L.stateRadius,
      ‖deriv (fun w => L.transform upper q R x w - w) w‖ ≤ 1 / 4 := by
    intro w hw
    have hwL : ‖w‖ < L.stateRadius := mem_ball_zero_iff.mp hw
    have hd1 : DifferentiableAt ℂ (fun w => L.transform upper q R x w) w :=
      (lat_transform_fiber_analytic L upper hq hR hx w hw).differentiableAt
    have hD : HasDerivAt (fun w => L.transform upper q R x w - w)
        (deriv (fun w => L.transform upper q R x w) w - 1) w :=
      hd1.hasDerivAt.sub (hasDerivAt_id w)
    rw [hD.deriv]
    exact L.regular upper q R x w hq hR hx hwL
  have hF : ∀ w ∈ Metric.ball (0 : ℂ) L.stateRadius,
      DifferentiableAt ℂ (fun w => L.transform upper q R x w - w) w := fun w hw =>
    (lat_transform_fiber_analytic L upper hq hR hx w hw).differentiableAt.sub differentiableAt_id
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hF hb (convex_ball (0 : ℂ) L.stateRadius)
    (Metric.mem_ball_self L.stateRadius_positive) (mem_ball_zero_iff.mpr hu)
  rw [L.transform_zero upper q R x hq hR hx] at hmv
  simp only [sub_zero] at hmv
  have e : L.transform upper q R x u =
      (L.transform upper q R x u - u - L.graph upper q R x) + L.graph upper q R x + u := by ring
  have h3 := norm_add_le ((L.transform upper q R x u - u - L.graph upper q R x) + L.graph upper q R x) u
  have h2 := norm_add_le (L.transform upper q R x u - u - L.graph upper q R x) (L.graph upper q R x)
  rw [← e] at h3
  linarith

/-- At the opposite vertex all fiber coefficients beyond the linear one vanish. -/
private lemma lat_transform_linear {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    (hfib : ∀ m : ℕ, 2 ≤ m → L.coefficient upper q R x m = 0)
    {u : ℂ} (hu : ‖u‖ < L.stateRadius) :
    L.transform upper q R x u = L.graph upper q R x + u := by
  have hsum := L.converges upper q R x u hq hR hx hu
  have hfin : ∀ m ∉ Finset.range 2, L.coefficient upper q R x m * u ^ m = 0 := by
    intro m hm
    simp only [Finset.mem_range, not_lt] at hm
    rw [hfib m hm, zero_mul]
  have h2 : HasSum (fun m => L.coefficient upper q R x m * u ^ m)
      (∑ m ∈ Finset.range 2, L.coefficient upper q R x m * u ^ m) :=
    hasSum_sum_of_ne_finset_zero hfin
  have heq := hsum.unique h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, L.zero_coefficient,
    L.linear_coefficient, pow_zero, pow_one, mul_one, one_mul] at heq
  exact heq

/-- Chain rule along a path for the coordinate change, with the characteristic relation. -/
private lemma lat_transform_deriv {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {z : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    {s c : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (hs : HasDerivAt s d t)
    (hc : HasDerivAt c (c t * (d * additiveALinearSlope L.geometry S upper q R (z, s t, a)
      (L.graph upper q R (z, s t, a)))) t)
    (hx : (z, s t, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius
      upper q R)
    (hct : ‖c t‖ < L.stateRadius) :
    HasDerivAt (fun τ => L.transform upper q R (z, s τ, a) (c τ))
      (d * additiveAEquation L.geometry S upper q R (z, s t, a)
        (L.transform upper q R (z, s t, a) (c t))) t := by
  have hA := L.transform_analytic upper q R hq hR ((z, s t, a), c t) ⟨hx, hct⟩
  have hφ : DifferentiableAt ℂ (fun p : ℂ × ℂ => ((z, p.1, a), p.2)) (s t, c t) := by
    fun_prop
  have hG : DifferentiableAt ℂ (fun p : ℂ × ℂ => L.transform upper q R (z, p.1, a) p.2)
      (s t, c t) :=
    DifferentiableAt.comp (s t, c t)
      (g := fun y : AdditiveLateralPoint S × ℂ => L.transform upper q R y.1 y.2) hA.differentiableAt hφ
  have hγ : HasDerivAt (fun τ => (s τ, c τ)) (d, c t * (d * additiveALinearSlope L.geometry S upper q R
      (z, s t, a) (L.graph upper q R (z, s t, a)))) t := hs.prodMk hc
  have hR' := hG.hasFDerivAt.restrictScalars ℝ
  have key := HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ => (s τ, c τ)) t hR' hγ
  have hcurveS : HasDerivAt (fun w : ℂ => (w, c t)) ((1 : ℂ), (0 : ℂ)) (s t) :=
    (hasDerivAt_id (s t)).prodMk (hasDerivAt_const (s t) (c t))
  have hcurveC : HasDerivAt (fun u : ℂ => (s t, u)) ((0 : ℂ), (1 : ℂ)) (c t) :=
    (hasDerivAt_const (c t) (s t)).prodMk (hasDerivAt_id (c t))
  have hP : deriv (fun w => L.transform upper q R (z, w, a) (c t)) (s t) =
      fderiv ℂ (fun p : ℂ × ℂ => L.transform upper q R (z, p.1, a) p.2) (s t, c t) (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun w : ℂ => (w, c t)) (s t) hG.hasFDerivAt hcurveS).deriv
  have hQ : deriv (L.transform upper q R (z, s t, a)) (c t) =
      fderiv ℂ (fun p : ℂ × ℂ => L.transform upper q R (z, p.1, a) p.2) (s t, c t) (0, 1) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun u : ℂ => (s t, u)) (c t) hG.hasFDerivAt hcurveC).deriv
  have hlin : deriv (fun w => L.transform upper q R (z, w, a) (c t)) (s t) +
      additiveALinearSlope L.geometry S upper q R (z, s t, a) (L.graph upper q R (z, s t, a)) *
        c t * deriv (L.transform upper q R (z, s t, a)) (c t) =
      additiveAEquation L.geometry S upper q R (z, s t, a)
        (L.transform upper q R (z, s t, a) (c t)) :=
    L.linearization upper q R (z, s t, a) (c t) hq hR hx hct
  have hdec : ((d, c t * (d * additiveALinearSlope L.geometry S upper q R (z, s t, a)
      (L.graph upper q R (z, s t, a)))) : ℂ × ℂ) =
      d • ((1 : ℂ), (0 : ℂ)) + (c t * (d * additiveALinearSlope L.geometry S upper q R (z, s t, a)
        (L.graph upper q R (z, s t, a)))) • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  have hval : (fderiv ℂ (fun p : ℂ × ℂ => L.transform upper q R (z, p.1, a) p.2) (s t, c t))
      (d, c t * (d * additiveALinearSlope L.geometry S upper q R (z, s t, a)
        (L.graph upper q R (z, s t, a)))) =
      d * additiveAEquation L.geometry S upper q R (z, s t, a)
        (L.transform upper q R (z, s t, a) (c t)) := by
    rw [hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hP, ← hQ, ← hlin]
    ring
  rw [← hval]
  exact key

/-- The characteristic `u · exp (∫₁ᵗ g)` solves `c' = g c`. -/
private lemma lat_char_deriv {g : ℝ → ℂ} {a b : ℝ} (ha : a < 1) (hb : 1 < b)
    (hg : ContinuousOn g (Ioo a b)) (u : ℂ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun τ : ℝ => u * Complex.exp (∫ r in (1 : ℝ)..τ, g r))
      (u * Complex.exp (∫ r in (1 : ℝ)..t, g r) * g t) t := by
  have hcont : ContinuousAt g t := hg.continuousAt (Ioo_mem_nhds ht.1 ht.2)
  have hmeas : StronglyMeasurableAtFilter g (nhds t) MeasureTheory.volume :=
    hg.stronglyMeasurableAtFilter isOpen_Ioo t ht
  have h1 : (1 : ℝ) ∈ Ioo a b := ⟨ha, hb⟩
  have hII : IntervalIntegrable g MeasureTheory.volume 1 t := by
    apply ContinuousOn.intervalIntegrable
    apply hg.mono
    intro r hr
    rcases Set.mem_uIcc.mp hr with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
      exact ⟨by linarith [ht.1, h1.1], by linarith [ht.2, h1.2]⟩
  have hI : HasDerivAt (fun τ : ℝ => ∫ r in (1 : ℝ)..τ, g r) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right hII hmeas hcont
  have h2 := (hI.cexp).const_mul u
  convert h2 using 1
  ring

/-- The identity theorem in the fiber variable, from agreement on a smaller disk. -/
private lemma lat_transform_ident {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q₁ q₂ R : ℝ} (h₁ : L.geometry.threshold < q₁) (h₁R : 4 * q₁ < R)
    (h₂ : L.geometry.threshold < q₂) (h₂R : 4 * q₂ < R) {x₁ x₂ : AdditiveLateralPoint S}
    (hx₁ : x₁ ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₁ R)
    (hx₂ : x₂ ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₂ R)
    (h : ∀ u : ℂ, ‖u‖ < L.stateRadius / 4 → L.transform upper q₁ R x₁ u = L.transform upper q₂ R x₂ u) :
    ∀ u : ℂ, ‖u‖ < L.stateRadius → L.transform upper q₁ R x₁ u = L.transform upper q₂ R x₂ u := by
  have hA1 := lat_transform_fiber_analytic L upper h₁ h₁R hx₁
  have hA2 := lat_transform_fiber_analytic L upper h₂ h₂R hx₂
  have hpos : (0 : ℝ) < L.stateRadius / 4 := by have := L.stateRadius_positive; positivity
  have hev : (fun w => L.transform upper q₁ R x₁ w) =ᶠ[nhds 0]
      (fun w => L.transform upper q₂ R x₂ w) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hpos] with w hw
    exact h w (mem_ball_zero_iff.mp hw)
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hA1 hA2
    (convex_ball (0 : ℂ) L.stateRadius).isPreconnected (Metric.mem_ball_self L.stateRadius_positive) hev
  exact fun u hu => hEq (mem_ball_zero_iff.mpr hu)

/-! ### Topology -/

/-- Two continuous functions agreeing on a set agree on its closure inside the ambient set. -/
private lemma lat_closure_eq {f g : ℂ → ℂ} {U E : Set ℂ} (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (hEU : E ⊆ U) (hE : ∀ x ∈ E, f x = g x) {x : ℂ} (hx : x ∈ U)
    (hcl : x ∈ closure E) : f x = g x := by
  have hNE : (𝓝[E] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hle : 𝓝[E] x ≤ 𝓝[U] x := nhdsWithin_mono x hEU
  have tf : Tendsto f (𝓝[E] x) (𝓝 (f x)) := (hf x hx).tendsto.mono_left hle
  have tg : Tendsto g (𝓝[E] x) (𝓝 (g x)) := (hg x hx).tendsto.mono_left hle
  exact tendsto_nhds_unique_of_eventuallyEq tf tg (eventually_nhdsWithin_of_forall hE)

/-- A preconnected set containing an open-and-closed-in-itself point set is covered. -/
private lemma lat_clopen_all {U E : Set ℂ} (hUc : IsPreconnected U) (hEU : E ⊆ U)
    (hEo : ∀ x ∈ E, ∃ ε > 0, Metric.ball x ε ⊆ E) (hcl : ∀ x ∈ U, x ∈ closure E → x ∈ E)
    {x₀ : ℂ} (hx₀ : x₀ ∈ E) : U ⊆ E := by
  have hEopen : IsOpen E := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨ε, hε, h⟩ := hEo x hx
    exact ⟨Metric.ball x ε, h, Metric.isOpen_ball, Metric.mem_ball_self hε⟩
  exact hUc.subset_of_closure_inter_subset hEopen ⟨x₀, hEU hx₀, hx₀⟩
    (fun x hx => hcl x hx.2 hx.1)

/-! ### Local steps -/

/-- Graph agreement propagates from a point to a ball, along segments in the lateral domain. -/
private lemma lat_graph_open {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q₁ q₂ R₀ : ℝ} (h₁ : L.geometry.threshold < q₁) (h₁R : 4 * q₁ < R₀)
    (h₂ : L.geometry.threshold < q₂) (h₂R : 4 * q₂ < R₀)
    (hq : q₁ ≤ q₂)
    {z₁ z₂ : ℂ} {a₁ a₂ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz₁ : z₁ ∈ L.geometry.innerRoom upper q₁ R₀) (hz₂ : z₂ ∈ L.geometry.innerRoom upper q₂ R₀)
    (ha₁ : a₁ ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius R₀)
    (ha₂ : a₂ ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius R₀)
    (hprof : ∀ ζ ∈ L.geometry.domain upper q₂ R₀,
      lateralSlowProfiles L.geometry S.slow upper q₁ R₀ (z₁, ζ, a₁) =
        lateralSlowProfiles L.geometry S.slow upper q₂ R₀ (z₂, ζ, a₂))
    (hord : ∀ i : Fin S.ordinaryDimension,
      a₁ (Fin.natAdd (S.slow.count + 1) i) = a₂ (Fin.natAdd (S.slow.count + 1) i))
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ L.geometry.domain upper q₂ R₀)
    (hE : L.graph upper q₁ R₀ (z₁, ζ₀, a₁) = L.graph upper q₂ R₀ (z₂, ζ₀, a₂)) :
    ∃ ε > 0, ∀ ζ ∈ Metric.ball ζ₀ ε, ζ ∈ L.geometry.domain upper q₂ R₀ ∧
      L.graph upper q₁ R₀ (z₁, ζ, a₁) = L.graph upper q₂ R₀ (z₂, ζ, a₂) := by
  obtain ⟨r, hr, hballU⟩ := Metric.isOpen_iff.mp (lat_domain_isOpen L.geometry upper q₂ R₀) ζ₀ hζ₀
  have hζ0 : ζ₀ ≠ 0 := fun h => lat_zero_not_mem L.geometry upper h₂ h₂R (h ▸ hζ₀)
  have hnorm : 0 < ‖ζ₀‖ := norm_pos_iff.mpr hζ0
  refine ⟨min r (‖ζ₀‖ / 2), lt_min hr (by positivity), fun ζ hζ => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hζ
  have hζr : ‖ζ - ζ₀‖ < min r (‖ζ₀‖ / 2) := hζ
  have hζU : ζ ∈ L.geometry.domain upper q₂ R₀ :=
    hballU (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hζr (min_le_left _ _))
  refine ⟨hζU, ?_⟩
  have hmin1 : min r (‖ζ₀‖ / 2) ≤ r := min_le_left _ _
  have hmin2 : min r (‖ζ₀‖ / 2) ≤ ‖ζ₀‖ / 2 := min_le_right _ _
  set c := ζ - ζ₀ with hc
  set s : ℝ → ℂ := fun τ => ζ₀ + (τ : ℂ) * c with hs
  have hsd : ∀ τ : ℝ, HasDerivAt s c τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ)) ((1 : ℝ) : ℂ) τ := (hasDerivAt_id τ).ofReal_comp
    have h2 : HasDerivAt (fun τ : ℝ => ζ₀ + (τ : ℂ) * c) c τ := by
      have := (h1.mul_const c).const_add ζ₀
      simpa using this
    exact h2
  have hsn : ∀ τ ∈ Icc (0 : ℝ) 1, ‖s τ - ζ₀‖ ≤ ‖c‖ := by
    intro τ hτ
    have e : s τ - ζ₀ = (τ : ℂ) * c := by simp [hs]
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
    nlinarith [hτ.2, norm_nonneg c]
  have hsU : ∀ τ ∈ Icc (0 : ℝ) 1, s τ ∈ L.geometry.domain upper q₂ R₀ := by
    intro τ hτ
    apply hballU
    rw [Metric.mem_ball, dist_eq_norm]
    have := hsn τ hτ
    linarith
  have hsnorm : ∀ τ ∈ Icc (0 : ℝ) 1, ‖ζ₀‖ / 2 ≤ ‖s τ‖ := by
    intro τ hτ
    have h := norm_sub_norm_le ζ₀ (s τ)
    rw [norm_sub_rev] at h
    have := hsn τ hτ
    linarith
  have hmono := lat_domain_mono L.geometry upper (R := R₀) hq
  have hpar₁ : ∀ τ ∈ Icc (0 : ℝ) 1,
      (z₁, s τ, a₁) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₁ R₀ :=
    fun τ hτ => ⟨hz₁, hmono (hsU τ hτ), ha₁⟩
  have hpar₂ : ∀ τ ∈ Icc (0 : ℝ) 1,
      (z₂, s τ, a₂) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₂ R₀ :=
    fun τ hτ => ⟨hz₂, hsU τ hτ, ha₂⟩
  have hgd : ∀ (q : ℝ) (z : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
      (hq' : L.geometry.threshold < q) (hR' : 4 * q < R₀) (τ : ℝ),
      (z, s τ, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R₀ →
      HasDerivAt (fun τ => L.graph upper q R₀ (z, s τ, a))
        (c * additiveAEquation L.geometry S upper q R₀ (z, s τ, a) (L.graph upper q R₀ (z, s τ, a))) τ := by
    intro q z a hq' hR' τ hx
    have h1 := L.graph_equation upper q R₀ (z, s τ, a) hq' hR' hx
    have h2 := HasDerivAt.scomp τ h1 (hsd τ)
    rw [smul_eq_mul] at h2
    exact h2
  have hF₂ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => L.graph upper q₂ R₀ (z₂, s τ, a₂))
      (c * additiveAEquation L.geometry S upper q₂ R₀ (z₂, s τ, a₂) (L.graph upper q₂ R₀ (z₂, s τ, a₂))) τ :=
    fun τ hτ => hgd q₂ z₂ a₂ h₂ h₂R τ (hpar₂ τ hτ)
  have hF₁ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => L.graph upper q₁ R₀ (z₁, s τ, a₁))
      (c * additiveAEquation L.geometry S upper q₂ R₀ (z₂, s τ, a₂) (L.graph upper q₁ R₀ (z₁, s τ, a₁))) τ := by
    intro τ hτ
    have h := hgd q₁ z₁ a₁ h₁ h₁R τ (hpar₁ τ hτ)
    rw [lat_eq_congr (x₁ := (z₁, s τ, a₁)) (x₂ := (z₂, s τ, a₂)) L.geometry upper rfl
      (hprof (s τ) (hsU τ hτ)) (fun i => hord i)] at h
    exact h
  have hLip : ∀ τ ∈ Icc (0 : ℝ) 1, LipschitzOnWith
      (Real.toNNReal (‖c‖ * (|S.sign| * (5 / 4) + 2 * S.field.bound / (S.stateRadius * (‖ζ₀‖ / 2)))))
      (fun v => c * additiveAEquation L.geometry S upper q₂ R₀ (z₂, s τ, a₂) v)
      (Metric.closedBall (0 : ℂ) L.stateRadius) :=
    fun τ hτ => lat_eq_lipschitz L upper h₂ h₂R (by positivity) c (hpar₂ τ hτ) (hsnorm τ hτ)
  have hcont₁ : ContinuousOn (fun τ => L.graph upper q₁ R₀ (z₁, s τ, a₁)) (Icc 0 1) :=
    fun τ hτ => (hF₁ τ hτ).continuousAt.continuousWithinAt
  have hcont₂ : ContinuousOn (fun τ => L.graph upper q₂ R₀ (z₂, s τ, a₂)) (Icc 0 1) :=
    fun τ hτ => (hF₂ τ hτ).continuousAt.continuousWithinAt
  have hfs₁ : ∀ τ ∈ Icc (0 : ℝ) 1, L.graph upper q₁ R₀ (z₁, s τ, a₁) ∈
      Metric.closedBall (0 : ℂ) L.stateRadius := by
    intro τ hτ
    rw [mem_closedBall_zero_iff]
    have := L.graph_small upper q₁ R₀ (z₁, s τ, a₁) h₁ h₁R (hpar₁ τ hτ)
    linarith [L.stateRadius_positive]
  have hfs₂ : ∀ τ ∈ Icc (0 : ℝ) 1, L.graph upper q₂ R₀ (z₂, s τ, a₂) ∈
      Metric.closedBall (0 : ℂ) L.stateRadius := by
    intro τ hτ
    rw [mem_closedBall_zero_iff]
    have := L.graph_small upper q₂ R₀ (z₂, s τ, a₂) h₂ h₂R (hpar₂ τ hτ)
    linarith [L.stateRadius_positive]
  have hs0 : s 0 = ζ₀ := by simp [hs]
  have hs1 : s 1 = ζ := by simp [hs, hc]
  have key := lat_seg_uniq (Φ := fun τ v => c * additiveAEquation L.geometry S upper q₂ R₀ (z₂, s τ, a₂) v)
    hLip hcont₁ hcont₂
    (fun τ hτ => (hF₁ τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
    (fun τ hτ => (hF₂ τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
    hfs₁ hfs₂ (by simp only [hs0]; exact hE)
  simp only [hs1] at key
  exact key

/-- Agreement of the coordinate changes at a point propagates to a ball, for fiber values
of modulus below a quarter of the state radius. -/
private lemma lat_T_seg {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q₁ q₂ R₀ : ℝ} (h₁ : L.geometry.threshold < q₁) (h₁R : 4 * q₁ < R₀)
    (h₂ : L.geometry.threshold < q₂) (h₂R : 4 * q₂ < R₀) (hq : q₁ ≤ q₂)
    {z₁ z₂ : ℂ} {a₁ a₂ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz₁ : z₁ ∈ L.geometry.innerRoom upper q₁ R₀) (hz₂ : z₂ ∈ L.geometry.innerRoom upper q₂ R₀)
    (ha₁ : a₁ ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius R₀)
    (ha₂ : a₂ ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius R₀)
    (hprof : ∀ ζ ∈ L.geometry.domain upper q₂ R₀,
      lateralSlowProfiles L.geometry S.slow upper q₁ R₀ (z₁, ζ, a₁) =
        lateralSlowProfiles L.geometry S.slow upper q₂ R₀ (z₂, ζ, a₂))
    (hord : ∀ i : Fin S.ordinaryDimension,
      a₁ (Fin.natAdd (S.slow.count + 1) i) = a₂ (Fin.natAdd (S.slow.count + 1) i))
    (hgraph : ∀ ζ ∈ L.geometry.domain upper q₂ R₀,
      L.graph upper q₁ R₀ (z₁, ζ, a₁) = L.graph upper q₂ R₀ (z₂, ζ, a₂))
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ L.geometry.domain upper q₂ R₀)
    (hE : ∀ u : ℂ, ‖u‖ < L.stateRadius →
      L.transform upper q₁ R₀ (z₁, ζ₀, a₁) u = L.transform upper q₂ R₀ (z₂, ζ₀, a₂) u) :
    ∃ ε > 0, ∀ ζ ∈ Metric.ball ζ₀ ε, ζ ∈ L.geometry.domain upper q₂ R₀ ∧
      ∀ u : ℂ, ‖u‖ < L.stateRadius / 4 →
        L.transform upper q₁ R₀ (z₁, ζ, a₁) u = L.transform upper q₂ R₀ (z₂, ζ, a₂) u := by
  obtain ⟨r₀, hr₀, hballU⟩ := Metric.isOpen_iff.mp (lat_domain_isOpen L.geometry upper q₂ R₀) ζ₀ hζ₀
  have hζ0 : ζ₀ ≠ 0 := fun h => lat_zero_not_mem L.geometry upper h₂ h₂R (h ▸ hζ₀)
  have hnorm : 0 < ‖ζ₀‖ := norm_pos_iff.mpr hζ0
  have hmono := lat_domain_mono L.geometry upper (R := R₀) hq
  have hLpos := L.stateRadius_positive
  set ρ : ℝ := min r₀ (‖ζ₀‖ / 2) / 2 with hρ
  have hρpos : 0 < ρ := div_pos (lt_min hr₀ (by positivity)) two_pos
  have hρr : ρ < r₀ := by
    have := min_le_left r₀ (‖ζ₀‖ / 2)
    rw [hρ]; linarith
  have hρn : ρ ≤ ‖ζ₀‖ / 4 := by
    have := min_le_right r₀ (‖ζ₀‖ / 2)
    rw [hρ]; linarith
  have hρ2 : 2 * ρ ≤ r₀ := by
    have := min_le_left r₀ (‖ζ₀‖ / 2)
    rw [hρ]; linarith
  have hcl : Metric.closedBall ζ₀ ρ ⊆ L.geometry.domain upper q₂ R₀ :=
    fun z hz => hballU (Metric.closedBall_subset_ball hρr hz)
  have hcontL : ContinuousOn (fun ζ : ℂ => additiveALinearSlope L.geometry S upper q₂ R₀ (z₂, ζ, a₂)
      (L.graph upper q₂ R₀ (z₂, ζ, a₂))) (Metric.closedBall ζ₀ ρ) :=
    (lat_lambda_continuousOn L upper h₂ h₂R hz₂ ha₂).mono hcl
  obtain ⟨M, hM⟩ := (isCompact_closedBall ζ₀ ρ).exists_bound_of_continuousOn hcontL
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM ζ₀ (Metric.mem_closedBall_self hρpos.le))
  set ε : ℝ := min ρ (Real.log 2 / (M + 1)) with hε
  have hεpos : 0 < ε := lt_min hρpos (div_pos (Real.log_pos one_lt_two) (by linarith))
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεM : ε * M ≤ Real.log 2 := by
    have h1 : ε ≤ Real.log 2 / (M + 1) := min_le_right _ _
    have h2 : ε * (M + 1) ≤ Real.log 2 := (le_div_iff₀ (by linarith)).mp h1
    nlinarith
  refine ⟨ε, hεpos, fun ζ hζ => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hζ
  have hcε : ‖ζ - ζ₀‖ < ε := hζ
  set c := ζ - ζ₀ with hc
  have hcρ : ‖c‖ ≤ ρ := le_of_lt (lt_of_lt_of_le hcε hερ)
  have hζU : ζ ∈ L.geometry.domain upper q₂ R₀ := hballU (by
    rw [Metric.mem_ball, dist_eq_norm]; linarith)
  refine ⟨hζU, fun u hu => ?_⟩
  set s : ℝ → ℂ := fun τ => ζ₀ + (τ : ℂ) * c with hs
  have hsd : ∀ τ : ℝ, HasDerivAt s c τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ)) ((1 : ℝ) : ℂ) τ := (hasDerivAt_id τ).ofReal_comp
    have h2 : HasDerivAt (fun τ : ℝ => ζ₀ + (τ : ℂ) * c) c τ := by
      have := (h1.mul_const c).const_add ζ₀
      simpa using this
    exact h2
  have hscont : Continuous s := by
    rw [hs]; fun_prop
  have hsdist : ∀ τ : ℝ, |τ| ≤ 1 → ‖s τ - ζ₀‖ ≤ ‖c‖ := by
    intro τ hτ
    have e : s τ - ζ₀ = (τ : ℂ) * c := by simp [hs]
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg c]
  have hsdist2 : ∀ τ : ℝ, |τ| < 2 → ‖s τ - ζ₀‖ < 2 * ε := by
    intro τ hτ
    have e : s τ - ζ₀ = (τ : ℂ) * c := by simp [hs]
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg c, mul_le_mul_of_nonneg_right (le_of_lt hτ) (norm_nonneg c)]
  have hsU1 : ∀ τ ∈ Icc (0 : ℝ) 1, s τ ∈ Metric.closedBall ζ₀ ρ := by
    intro τ hτ
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := hsdist τ (by rw [abs_of_nonneg hτ.1]; exact hτ.2)
    linarith
  have hsnorm : ∀ τ ∈ Icc (0 : ℝ) 1, ‖ζ₀‖ / 2 ≤ ‖s τ‖ := by
    intro τ hτ
    have h := norm_sub_norm_le ζ₀ (s τ)
    rw [norm_sub_rev] at h
    have := hsdist τ (by rw [abs_of_nonneg hτ.1]; exact hτ.2)
    linarith
  have hsU : ∀ τ ∈ Icc (0 : ℝ) 1, s τ ∈ L.geometry.domain upper q₂ R₀ :=
    fun τ hτ => hcl (hsU1 τ hτ)
  have hsU2 : ∀ τ ∈ Ioo (-1 : ℝ) 2, s τ ∈ L.geometry.domain upper q₂ R₀ := by
    intro τ hτ
    apply hballU
    rw [Metric.mem_ball, dist_eq_norm]
    have hτ' : |τ| < 2 := abs_lt.mpr ⟨by linarith [hτ.1], hτ.2⟩
    have := hsdist2 τ hτ'
    linarith
  have hpar₁ : ∀ τ ∈ Icc (0 : ℝ) 1,
      (z₁, s τ, a₁) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₁ R₀ :=
    fun τ hτ => ⟨hz₁, hmono (hsU τ hτ), ha₁⟩
  have hpar₂ : ∀ τ ∈ Icc (0 : ℝ) 1,
      (z₂, s τ, a₂) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₂ R₀ :=
    fun τ hτ => ⟨hz₂, hsU τ hτ, ha₂⟩
  set g : ℝ → ℂ := fun r => c * additiveALinearSlope L.geometry S upper q₂ R₀ (z₂, s r, a₂)
    (L.graph upper q₂ R₀ (z₂, s r, a₂)) with hg
  have hgcont : ContinuousOn g (Ioo (-1 : ℝ) 2) := by
    apply ContinuousOn.mul continuousOn_const
    exact (lat_lambda_continuousOn L upper h₂ h₂R hz₂ ha₂).comp hscont.continuousOn
      (fun τ hτ => hsU2 τ hτ)
  set C : ℝ → ℂ := fun τ => u * Complex.exp (∫ r in (1 : ℝ)..τ, g r) with hC
  have hCd : ∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt C (C t * g t) t :=
    fun t ht => lat_char_deriv (by norm_num) (by norm_num) hgcont u ht
  have hCbd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖C τ‖ ≤ 2 * ‖u‖ := by
    intro τ hτ
    have hint : ‖∫ r in (1 : ℝ)..τ, g r‖ ≤ ε * M * |τ - 1| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      have hr01 : r ∈ Icc (0 : ℝ) 1 := by
        rcases Set.mem_uIoc.mp hr with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
          constructor <;> linarith [hτ.1, hτ.2]
      have hb := hM (s r) (hsU1 r hr01)
      have hcle : ‖c‖ ≤ ε := le_of_lt hcε
      have hgn : ‖g r‖ = ‖c‖ * ‖additiveALinearSlope L.geometry S upper q₂ R₀ (z₂, s r, a₂)
          (L.graph upper q₂ R₀ (z₂, s r, a₂))‖ := norm_mul _ _
      rw [hgn]
      exact mul_le_mul hcle hb (norm_nonneg _) hεpos.le
    have h1 : |τ - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    have hεM1 : ε * M * |τ - 1| ≤ Real.log 2 := by
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hεpos.le hM0)
      linarith
    have hre : (∫ r in (1 : ℝ)..τ, g r).re ≤ Real.log 2 :=
      le_trans (Complex.re_le_norm _) (le_trans hint hεM1)
    have hexp : Real.exp (∫ r in (1 : ℝ)..τ, g r).re ≤ 2 := by
      calc Real.exp _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hre
        _ = 2 := Real.exp_log two_pos
    have hn : ‖C τ‖ = ‖u‖ * Real.exp (∫ r in (1 : ℝ)..τ, g r).re := by
      rw [hC]
      simp only []
      rw [norm_mul, Complex.norm_exp]
    rw [hn]
    have := mul_le_mul_of_nonneg_left hexp (norm_nonneg u)
    linarith
  have hCnorm : ∀ τ ∈ Icc (0 : ℝ) 1, ‖C τ‖ < L.stateRadius := fun τ hτ => by
    have := hCbd τ hτ
    linarith
  have hC1 : C 1 = u := by simp [hC]
  have hs1 : s 1 = ζ := by simp [hs, hc]
  have hs0 : s 0 = ζ₀ := by simp [hs]
  have hlamEq : ∀ τ ∈ Icc (0 : ℝ) 1,
      additiveALinearSlope L.geometry S upper q₁ R₀ (z₁, s τ, a₁) (L.graph upper q₁ R₀ (z₁, s τ, a₁)) =
        additiveALinearSlope L.geometry S upper q₂ R₀ (z₂, s τ, a₂) (L.graph upper q₂ R₀ (z₂, s τ, a₂)) :=
    fun τ hτ => lat_linSlope_congr (x₁ := (z₁, s τ, a₁)) (x₂ := (z₂, s τ, a₂)) L.geometry upper rfl
        (hprof (s τ) (hsU τ hτ)) (fun i => hord i)
      (hgraph (s τ) (hsU τ hτ))
  have hCt : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt C (C t * g t) t :=
    fun t ht => hCd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hCq₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt C (C t * (c *
      additiveALinearSlope L.geometry S upper q₁ R₀ (z₁, s t, a₁) (L.graph upper q₁ R₀ (z₁, s t, a₁)))) t := by
    intro t ht
    have h := hCt t ht
    have e : g t = c * additiveALinearSlope L.geometry S upper q₁ R₀ (z₁, s t, a₁)
        (L.graph upper q₁ R₀ (z₁, s t, a₁)) := by
      show c * additiveALinearSlope L.geometry S upper q₂ R₀ (z₂, s t, a₂)
        (L.graph upper q₂ R₀ (z₂, s t, a₂)) = _
      rw [hlamEq t ht]
    rw [e] at h
    exact h
  have hD₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => L.transform upper q₁ R₀ (z₁, s τ, a₁) (C τ))
      (c * additiveAEquation L.geometry S upper q₁ R₀ (z₁, s t, a₁)
        (L.transform upper q₁ R₀ (z₁, s t, a₁) (C t))) t :=
    fun t ht => lat_transform_deriv L upper h₁ h₁R (hsd t) (hCq₁ t ht) (hpar₁ t ht) (hCnorm t ht)
  have hD₂ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => L.transform upper q₂ R₀ (z₂, s τ, a₂) (C τ))
      (c * additiveAEquation L.geometry S upper q₂ R₀ (z₂, s t, a₂)
        (L.transform upper q₂ R₀ (z₂, s t, a₂) (C t))) t :=
    fun t ht => lat_transform_deriv L upper h₂ h₂R (hsd t) (hCt t ht) (hpar₂ t ht) (hCnorm t ht)
  have hF₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => L.transform upper q₁ R₀ (z₁, s τ, a₁) (C τ))
      (c * additiveAEquation L.geometry S upper q₂ R₀ (z₂, s t, a₂)
        (L.transform upper q₁ R₀ (z₁, s t, a₁) (C t))) t := by
    intro t ht
    have h := hD₁ t ht
    rw [lat_eq_congr (x₁ := (z₁, s t, a₁)) (x₂ := (z₂, s t, a₂)) L.geometry upper rfl
      (hprof (s t) (hsU t ht)) (fun i => hord i)] at h
    exact h
  have hbd₁ : ∀ t ∈ Icc (0 : ℝ) 1,
      L.transform upper q₁ R₀ (z₁, s t, a₁) (C t) ∈ Metric.closedBall (0 : ℂ) L.stateRadius := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    have h1 := lat_transform_bound L upper h₁ h₁R (hpar₁ t ht) (hCnorm t ht)
    have h2 := L.graph_small upper q₁ R₀ (z₁, s t, a₁) h₁ h₁R (hpar₁ t ht)
    have h3 := hCbd t ht
    linarith
  have hbd₂ : ∀ t ∈ Icc (0 : ℝ) 1,
      L.transform upper q₂ R₀ (z₂, s t, a₂) (C t) ∈ Metric.closedBall (0 : ℂ) L.stateRadius := by
    intro t ht
    rw [mem_closedBall_zero_iff]
    have h1 := lat_transform_bound L upper h₂ h₂R (hpar₂ t ht) (hCnorm t ht)
    have h2 := L.graph_small upper q₂ R₀ (z₂, s t, a₂) h₂ h₂R (hpar₂ t ht)
    have h3 := hCbd t ht
    linarith
  have hLip : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzOnWith
      (Real.toNNReal (‖c‖ * (|S.sign| * (5 / 4) + 2 * S.field.bound / (S.stateRadius * (‖ζ₀‖ / 2)))))
      (fun v => c * additiveAEquation L.geometry S upper q₂ R₀ (z₂, s t, a₂) v)
      (Metric.closedBall (0 : ℂ) L.stateRadius) :=
    fun t ht => lat_eq_lipschitz L upper h₂ h₂R (by positivity) c (hpar₂ t ht) (hsnorm t ht)
  have hcont₁ : ContinuousOn (fun τ => L.transform upper q₁ R₀ (z₁, s τ, a₁) (C τ)) (Icc 0 1) :=
    fun t ht => (hF₁ t ht).continuousAt.continuousWithinAt
  have hcont₂ : ContinuousOn (fun τ => L.transform upper q₂ R₀ (z₂, s τ, a₂) (C τ)) (Icc 0 1) :=
    fun t ht => (hD₂ t ht).continuousAt.continuousWithinAt
  have key := lat_seg_uniq
    (Φ := fun t v => c * additiveAEquation L.geometry S upper q₂ R₀ (z₂, s t, a₂) v)
    hLip hcont₁ hcont₂
    (fun t ht => (hF₁ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hD₂ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hbd₁ t ht) (fun t ht => hbd₂ t ht)
    (by
      show L.transform upper q₁ R₀ (z₁, s 0, a₁) (C 0) = L.transform upper q₂ R₀ (z₂, s 0, a₂) (C 0)
      rw [hs0]
      exact hE (C 0) (hCnorm 0 ⟨le_rfl, zero_le_one⟩))
  simp only [hs1, hC1] at key
  exact key

/-- Two lateral fiber changes (inner moduli `q₁ ≤ q₂`, same outer modulus) that see the same slow profiles and ordinary
parameters agree on the smaller domain and the fiber disk.
Proof sketch. By `lateral_graph_congr` the graphs agree on `U := G.domain upper q₂ R₀`, hence so do the linear slopes
`λ(ζ) := additiveALinearSlope … (graph)`. `E := {ζ ∈ U | ∀ u, ‖u‖ < stateRadius → T₁(ζ, u) = T₂(ζ, u)}` with
`T_i(ζ, u) := L.transform upper q_i R₀ (z_i, ζ, a_i) u`. Closed in `U` (continuity, `transform_analytic`). Open: at `ζ₀ ∈ E`,
for `ζ` near `ζ₀` and `‖u‖ < stateRadius / 4` let `Λ` be a local primitive of `λ` and `c(s) := u exp (Λ(ζ) - Λ(s))` on the segment
`[ζ₀, ζ]` (stays in `‖c‖ < stateRadius / 2` for `ζ` close); `s ↦ T_i(s, c(s))` solve the same ODE `v' = additiveAEquation(s, v)`
(chain rule with `linearization`: `∂_s T + λ c ∂_u T = additiveAEquation(T)` and `c' = -λ c`), with the same value at `s = ζ₀`,
so they agree at `s = ζ` (`ODE_solution_unique_of_mem_Icc_right`); this gives `T₁(ζ, ·) = T₂(ζ, ·)` near `0`, hence on the disk
(identity theorem in `u`, `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`). Contains the opposite vertex
(`if sign = -1 then factor R₀ else -(factor R₀)`): there `T_i(·, u) = graph + u` (`converges`, `zero_coefficient`,
`linear_coefficient`, `fiber_boundary`). Hence `E = U`. Source: `06-additive.tex:351–364`. -/
theorem lateral_transform_congr {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (upper : Bool) {q₁ q₂ R₀ : ℝ}
    (h₁ : L.geometry.threshold < q₁) (h₁R : 4 * q₁ < R₀) (h₂ : L.geometry.threshold < q₂) (h₂R : 4 * q₂ < R₀)
    (hq : q₁ ≤ q₂)
    {z₁ z₂ : ℂ} {a₁ a₂ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz₁ : z₁ ∈ L.geometry.innerRoom upper q₁ R₀) (hz₂ : z₂ ∈ L.geometry.innerRoom upper q₂ R₀)
    (ha₁ : a₁ ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₀)
    (ha₂ : a₂ ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₀)
    (hprof : ∀ ζ ∈ L.geometry.domain upper q₂ R₀,
      lateralSlowProfiles L.geometry S.slow upper q₁ R₀ (z₁, ζ, a₁) =
        lateralSlowProfiles L.geometry S.slow upper q₂ R₀ (z₂, ζ, a₂))
    (hord : ∀ i : Fin S.ordinaryDimension,
      a₁ (Fin.natAdd (S.slow.count + 1) i) = a₂ (Fin.natAdd (S.slow.count + 1) i)) :
    ∀ ζ ∈ L.geometry.domain upper q₂ R₀, ∀ u : ℂ, ‖u‖ < L.stateRadius →
      L.transform upper q₁ R₀ (z₁, ζ, a₁) u = L.transform upper q₂ R₀ (z₂, ζ, a₂) u := by
  have hU_conn := lat_domain_preconnected L.geometry upper h₂ h₂R
  have hmono := lat_domain_mono L.geometry upper (R := R₀) hq
  have hpar₁ : ∀ ζ ∈ L.geometry.domain upper q₂ R₀,
      (z₁, ζ, a₁) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius
        upper q₁ R₀ :=
    fun ζ hζ => ⟨hz₁, hmono hζ, ha₁⟩
  have hpar₂ : ∀ ζ ∈ L.geometry.domain upper q₂ R₀,
      (z₂, ζ, a₂) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius
        upper q₂ R₀ :=
    fun ζ hζ => ⟨hz₂, hζ, ha₂⟩
  obtain ⟨hVp, hVm⟩ := lat_vertex_mem L.geometry upper h₂ h₂R
  -- the vertex where the graphs vanish, and the opposite vertex
  have hVg : ((if S.sign = -1 then -(L.geometry.factor * R₀ : ℝ) else L.geometry.factor * R₀ : ℝ) : ℂ)
      ∈ L.geometry.domain upper q₂ R₀ := by
    split_ifs <;> assumption
  have hVc : ((if S.sign = -1 then L.geometry.factor * R₀ else -(L.geometry.factor * R₀) : ℝ) : ℂ)
      ∈ L.geometry.domain upper q₂ R₀ := by
    split_ifs <;> assumption
  -- Step 1: the graphs agree on the whole lateral domain.
  have hgraph : ∀ ζ ∈ L.geometry.domain upper q₂ R₀,
      L.graph upper q₁ R₀ (z₁, ζ, a₁) = L.graph upper q₂ R₀ (z₂, ζ, a₂) := by
    have hEo : ∀ ζ₀ ∈ {ζ : ℂ | ζ ∈ L.geometry.domain upper q₂ R₀ ∧
        L.graph upper q₁ R₀ (z₁, ζ, a₁) = L.graph upper q₂ R₀ (z₂, ζ, a₂)},
        ∃ ε > 0, Metric.ball ζ₀ ε ⊆ {ζ : ℂ | ζ ∈ L.geometry.domain upper q₂ R₀ ∧
          L.graph upper q₁ R₀ (z₁, ζ, a₁) = L.graph upper q₂ R₀ (z₂, ζ, a₂)} := by
      rintro ζ₀ ⟨hζ₀U, hζ₀E⟩
      obtain ⟨ε, hε, hball⟩ := lat_graph_open L upper h₁ h₁R h₂ h₂R hq hz₁ hz₂ ha₁ ha₂ hprof hord
        hζ₀U hζ₀E
      exact ⟨ε, hε, fun ζ hζ => hball ζ hζ⟩
    have hcl : ∀ ζ ∈ L.geometry.domain upper q₂ R₀,
        ζ ∈ closure {ζ : ℂ | ζ ∈ L.geometry.domain upper q₂ R₀ ∧
          L.graph upper q₁ R₀ (z₁, ζ, a₁) = L.graph upper q₂ R₀ (z₂, ζ, a₂)} →
        ζ ∈ {ζ : ℂ | ζ ∈ L.geometry.domain upper q₂ R₀ ∧
          L.graph upper q₁ R₀ (z₁, ζ, a₁) = L.graph upper q₂ R₀ (z₂, ζ, a₂)} := by
      intro ζ hζU hcl
      exact ⟨hζU, lat_closure_eq
        (f := fun ζ => L.graph upper q₁ R₀ (z₁, ζ, a₁))
        (g := fun ζ => L.graph upper q₂ R₀ (z₂, ζ, a₂))
        ((lat_graph_contOn L upper h₁ h₁R hz₁ ha₁).mono hmono)
        (lat_graph_contOn L upper h₂ h₂R hz₂ ha₂)
        (fun ζ hζ => hζ.1) (fun ζ hζ => hζ.2) hζU hcl⟩
    have hx₀ : ((if S.sign = -1 then -(L.geometry.factor * R₀ : ℝ) else L.geometry.factor * R₀ : ℝ)
        : ℂ) ∈ {ζ : ℂ | ζ ∈ L.geometry.domain upper q₂ R₀ ∧
          L.graph upper q₁ R₀ (z₁, ζ, a₁) = L.graph upper q₂ R₀ (z₂, ζ, a₂)} :=
      ⟨hVg, (L.graph_boundary upper q₁ R₀ z₁ a₁ h₁ h₁R hz₁ ha₁).trans
        (L.graph_boundary upper q₂ R₀ z₂ a₂ h₂ h₂R hz₂ ha₂).symm⟩
    exact fun ζ hζ => (lat_clopen_all hU_conn (fun ζ hζ => hζ.1) hEo hcl hx₀ hζ).2
  -- Step 2: the coordinate changes agree on the whole lateral domain.
  have hT : ∀ ζ ∈ L.geometry.domain upper q₂ R₀, ∀ u : ℂ, ‖u‖ < L.stateRadius →
      L.transform upper q₁ R₀ (z₁, ζ, a₁) u = L.transform upper q₂ R₀ (z₂, ζ, a₂) u := by
    have hEo : ∀ ζ₀ ∈ {ζ : ℂ | ζ ∈ L.geometry.domain upper q₂ R₀ ∧ ∀ u : ℂ, ‖u‖ < L.stateRadius →
        L.transform upper q₁ R₀ (z₁, ζ, a₁) u = L.transform upper q₂ R₀ (z₂, ζ, a₂) u},
        ∃ ε > 0, Metric.ball ζ₀ ε ⊆ {ζ : ℂ | ζ ∈ L.geometry.domain upper q₂ R₀ ∧
          ∀ u : ℂ, ‖u‖ < L.stateRadius →
            L.transform upper q₁ R₀ (z₁, ζ, a₁) u = L.transform upper q₂ R₀ (z₂, ζ, a₂) u} := by
      rintro ζ₀ ⟨hζ₀U, hζ₀E⟩
      obtain ⟨ε, hε, hball⟩ := lat_T_seg L upper h₁ h₁R h₂ h₂R hq hz₁ hz₂ ha₁ ha₂ hprof hord
        hgraph hζ₀U hζ₀E
      refine ⟨ε, hε, fun ζ hζ => ?_⟩
      obtain ⟨hζU, hA⟩ := hball ζ hζ
      exact ⟨hζU, lat_transform_ident L upper h₁ h₁R h₂ h₂R (hpar₁ ζ hζU) (hpar₂ ζ hζU) hA⟩
    have hcl : ∀ ζ ∈ L.geometry.domain upper q₂ R₀,
        ζ ∈ closure {ζ : ℂ | ζ ∈ L.geometry.domain upper q₂ R₀ ∧ ∀ u : ℂ, ‖u‖ < L.stateRadius →
          L.transform upper q₁ R₀ (z₁, ζ, a₁) u = L.transform upper q₂ R₀ (z₂, ζ, a₂) u} →
        ζ ∈ {ζ : ℂ | ζ ∈ L.geometry.domain upper q₂ R₀ ∧ ∀ u : ℂ, ‖u‖ < L.stateRadius →
          L.transform upper q₁ R₀ (z₁, ζ, a₁) u = L.transform upper q₂ R₀ (z₂, ζ, a₂) u} := by
      intro ζ hζU hcl
      refine ⟨hζU, fun u hu => lat_closure_eq
        (f := fun ζ => L.transform upper q₁ R₀ (z₁, ζ, a₁) u)
        (g := fun ζ => L.transform upper q₂ R₀ (z₂, ζ, a₂) u)
        ((lat_transform_contOn L upper h₁ h₁R hz₁ ha₁ hu).mono hmono)
        (lat_transform_contOn L upper h₂ h₂R hz₂ ha₂ hu)
        (fun ζ hζ => hζ.1) (fun ζ hζ => hζ.2 u hu) hζU hcl⟩
    have hx₀ : ((if S.sign = -1 then L.geometry.factor * R₀ else -(L.geometry.factor * R₀) : ℝ) : ℂ)
        ∈ {ζ : ℂ | ζ ∈ L.geometry.domain upper q₂ R₀ ∧ ∀ u : ℂ, ‖u‖ < L.stateRadius →
          L.transform upper q₁ R₀ (z₁, ζ, a₁) u = L.transform upper q₂ R₀ (z₂, ζ, a₂) u} := by
      refine ⟨hVc, fun u hu => ?_⟩
      rw [lat_transform_linear L upper h₁ h₁R (hpar₁ _ hVc)
          (fun m hm => L.fiber_boundary upper q₁ R₀ z₁ a₁ m h₁ h₁R hz₁ ha₁ hm) hu,
        lat_transform_linear L upper h₂ h₂R (hpar₂ _ hVc)
          (fun m hm => L.fiber_boundary upper q₂ R₀ z₂ a₂ m h₂ h₂R hz₂ ha₂ hm) hu,
        hgraph _ hVc]
    exact fun ζ hζ => (lat_clopen_all hU_conn (fun ζ hζ => hζ.1) hEo hcl hx₀ hζ).2
  exact hT

end Hilbert16.AdditiveA

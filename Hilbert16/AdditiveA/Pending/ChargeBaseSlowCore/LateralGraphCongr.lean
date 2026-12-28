import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralDomainConnected
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralDomainMono
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The lateral graphs of two inner moduli seeing the same profiles -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The polygon cut out by `additivePolygon` is open: each defining condition is a strict
inequality between continuous functions of the point. -/
private theorem graphCongr_polygon_isOpen (factor slope obstacle tilt q R : ℝ) (upper : Bool) :
    IsOpen (additivePolygon factor slope obstacle tilt q R upper) := by
  unfold additivePolygon
  have h1 : IsOpen {w : ℂ | -factor * R < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {w : ℂ | w.re < factor * R} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {w : ℂ | |w.im| < slope * (factor * R - |w.re|)} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im)
      (continuous_const.mul (continuous_const.sub (continuous_abs.comp Complex.continuous_re)))
  have h4 : IsOpen {w : ℂ | obstacle * q - tilt * |w.re| < (if upper then w.im else -w.im)} := by
    cases upper
    · exact isOpen_lt
        (continuous_const.sub (continuous_const.mul (continuous_abs.comp Complex.continuous_re)))
        (continuous_neg.comp Complex.continuous_im)
    · exact isOpen_lt
        (continuous_const.sub (continuous_const.mul (continuous_abs.comp Complex.continuous_re)))
        Complex.continuous_im
  exact h1.inter (h2.inter (h3.inter h4))

/-- The extended lateral domain is open: the polygon and the two vertex disks are open. -/
private theorem graphCongr_domain_isOpen (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) :
    IsOpen (G.domain upper q R) := by
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
  exact ((graphCongr_polygon_isOpen _ _ _ _ _ _ _).union Metric.isOpen_ball).union Metric.isOpen_ball

/-- The origin is not in the extended lateral domain: the polygon needs `obstacle * q < 0`
there, and the vertex disks lie at distance `factor * R > 32` from it. -/
private theorem graphCongr_domain_ne_zero (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ}
    (hq : G.threshold < q) (hR : 4 * q < R) {w : ℂ} (hw : w ∈ G.domain upper q R) : w ≠ 0 := by
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hR4 : 4 < R := by linarith
  have hFR : 8 * 4 < G.factor * R := mul_lt_mul'' G.factor_large hR4 (by norm_num) (by norm_num)
  intro hw0
  subst hw0
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon at hw
  rcases hw with (hP | hB) | hB
  · have h := hP.2.2.2
    simp only [Complex.zero_re, Complex.zero_im, abs_zero, mul_zero, sub_zero, neg_zero,
      ite_self] at h
    nlinarith [G.obstacle_positive, mul_pos G.obstacle_positive (show (0 : ℝ) < q by linarith)]
  · rw [Metric.mem_ball, dist_zero_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < G.factor * R by linarith)] at hB
    linarith [G.vertexRadius_small]
  · rw [Metric.mem_ball, dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < G.factor * R by linarith)] at hB
    linarith [G.vertexRadius_small]

/-- The vertex where the graph vanishes lies in the extended lateral domain. -/
private theorem graphCongr_vertex_mem (G : AdditiveLateralGeometry) (sgn : ℝ) (upper : Bool)
    (q R : ℝ) :
    ((if sgn = -1 then -(G.factor * R) else G.factor * R : ℝ) : ℂ) ∈ G.domain upper q R := by
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
  split_ifs
  · rw [Complex.ofReal_neg]
    exact Or.inl (Or.inr (Metric.mem_ball_self G.vertexRadius_positive))
  · exact Or.inr (Metric.mem_ball_self G.vertexRadius_positive)

/-- Two lateral points with the same slow profiles and the same ordinary inputs have the same
ODE coefficient for every state value. The field depends on the point only through these data. -/
private theorem graphCongr_equation_congr (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    (upper : Bool) {q₁ q₂ R₀ : ℝ} {z₁ z₂ ζ : ℂ}
    {a₁ a₂ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hprof : lateralSlowProfiles G S.slow upper q₁ R₀ (z₁, ζ, a₁) =
      lateralSlowProfiles G S.slow upper q₂ R₀ (z₂, ζ, a₂))
    (hord : ∀ i : Fin S.ordinaryDimension,
      a₁ (Fin.natAdd (S.slow.count + 1) i) = a₂ (Fin.natAdd (S.slow.count + 1) i))
    (v : ℂ) :
    additiveAEquation G S upper q₁ R₀ (z₁, ζ, a₁) v =
      additiveAEquation G S upper q₂ R₀ (z₂, ζ, a₂) v := by
  have hA : additiveAArguments G S upper q₁ R₀ (z₁, ζ, a₁) v =
      additiveAArguments G S upper q₂ R₀ (z₂, ζ, a₂) v := by
    unfold additiveAArguments
    congr 1
    · congr 1
      funext i
      exact congrFun hprof (Fin.castAdd 1 i)
    · funext i
      exact hord i
  unfold additiveAEquation additiveAFieldValue
  rw [congrFun hprof (Fin.last S.slow.count), hA]

/-- The argument vector depends affinely on one coordinate, so it is differentiable there. -/
private theorem graphCongr_append_differentiable {m n : ℕ} (A : Fin m → ℂ) (B : Fin n → ℂ)
    (w : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => Fin.append (Fin.append A (fun _ : Fin 1 => w)) B) w := by
  have key : (fun w : ℂ => Fin.append (Fin.append A (fun _ : Fin 1 => w)) B) =
      fun w : ℂ => Fin.append (Fin.append A (fun _ : Fin 1 => (0 : ℂ))) B +
        w • Fin.append (Fin.append (fun _ : Fin m => (0 : ℂ)) (fun _ : Fin 1 => (1 : ℂ)))
          (fun _ : Fin n => (0 : ℂ)) := by
    funext w
    funext j
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp [Fin.append_left]
      · simp [Fin.append_left, Fin.append_right]
    · simp [Fin.append_right]
  rw [key]
  exact (differentiableAt_const _).add (differentiableAt_id.smul_const _)

/-- Cauchy estimate in the state variable: on the disk of radius `stateRadius / 16`, the field
value along the state variable is `2 * bound / stateRadius`-Lipschitz. -/
private theorem graphCongr_field_lipschitz {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {x : AdditiveLateralPoint S}
    (hx : x ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {u v : ℂ} (hu : ‖u‖ ≤ L.stateRadius / 16) (hv : ‖v‖ ≤ L.stateRadius / 16) :
    ‖additiveAFieldValue L.geometry S upper q R x u - additiveAFieldValue L.geometry S upper q R x v‖ ≤
      (2 * S.field.bound / S.stateRadius) * ‖u - v‖ := by
  have hS := S.stateRadius_positive
  have hL := L.stateRadius_small
  have hB := S.field.bound_positive
  have hdom : ∀ w : ℂ, ‖w‖ < S.stateRadius →
      additiveAArguments L.geometry S upper q R x w ∈ S.field.domain :=
    fun w hw => L.field_room upper q R x w hq hR hx hw
  have hdiff : ∀ w : ℂ, ‖w‖ < S.stateRadius →
      DifferentiableAt ℂ (fun w => additiveAFieldValue L.geometry S upper q R x w) w := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun w => additiveAArguments L.geometry S upper q R x w) w :=
      graphCongr_append_differentiable (fun i : Fin S.slow.count =>
        lateralSlowProfiles L.geometry S.slow upper q R x (Fin.castAdd 1 i))
        (fun i : Fin S.ordinaryDimension => x.2.2 (Fin.natAdd (S.slow.count + 1) i)) w
    exact ((S.field.analytic _ (hdom w hw)).differentiableAt).comp w h1
  have hbd : ∀ w : ℂ, ‖w‖ < S.stateRadius →
      ‖additiveAFieldValue L.geometry S upper q R x w‖ ≤ S.field.bound :=
    fun w hw => S.field.bounded _ (hdom w hw)
  have hnorm : ∀ a b : ℂ, ‖a‖ ≤ ‖a - b‖ + ‖b‖ := fun a b => by
    have := norm_add_le (a - b) b
    rwa [sub_add_cancel] at this
  have hder : ∀ c : ℂ, ‖c‖ ≤ L.stateRadius / 16 →
      ‖deriv (fun w => additiveAFieldValue L.geometry S upper q R x w) c‖ ≤
        2 * S.field.bound / S.stateRadius := by
    intro c hc
    have hR2 : (0 : ℝ) < S.stateRadius / 2 := by linarith
    have hκ : ∀ w : ℂ, ‖w - c‖ ≤ S.stateRadius / 2 → ‖w‖ < S.stateRadius := by
      intro w hw
      have := hnorm w c
      linarith
    have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (F := ℂ) (c := c)
      (f := fun w => additiveAFieldValue L.geometry S upper q R x w)
      (R := S.stateRadius / 2) (C := S.field.bound) hR2 ?_ ?_
    · have e : S.field.bound / (S.stateRadius / 2) = 2 * S.field.bound / S.stateRadius := by
        rw [div_div_eq_mul_div]
        ring
      exact key.trans e.le
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball c hR2.ne']
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      exact (hdiff w (hκ w hw)).differentiableWithinAt
    · intro z hz
      rw [mem_sphere_iff_norm] at hz
      exact hbd z (hκ z hz.le)
  have hρ : ∀ w ∈ Metric.closedBall (0 : ℂ) (L.stateRadius / 16), ‖w‖ ≤ L.stateRadius / 16 := by
    intro w hw
    simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hconv := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun w => additiveAFieldValue L.geometry S upper q R x w)
    (s := Metric.closedBall (0 : ℂ) (L.stateRadius / 16))
    (C := 2 * S.field.bound / S.stateRadius)
    (fun w hw => hdiff w (by linarith [hρ w hw]))
    (fun w hw => hder w (hρ w hw))
    (convex_closedBall _ _)
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact hv)
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact hu)
  exact hconv

/-- The ODE coefficient is Lipschitz in the state variable on the disk of radius
`stateRadius / 16`, with constant `5 / 4 + (2 * bound / stateRadius) / c` when the clock
variable satisfies `c ≤ ‖ζ‖`. -/
private theorem graphCongr_equation_lipschitz {S : AdditiveASpec}
    (L : AdditiveALateralLinearization S) (upper : Bool) {q R : ℝ}
    (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {z ζ : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hx : (z, ζ, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    {c : ℝ} (hc : 0 < c) (hζ : c ≤ ‖ζ‖) {u v : ℂ} (hu : ‖u‖ ≤ L.stateRadius / 16)
    (hv : ‖v‖ ≤ L.stateRadius / 16) :
    ‖additiveAEquation L.geometry S upper q R (z, ζ, a) u -
        additiveAEquation L.geometry S upper q R (z, ζ, a) v‖ ≤
      (5 / 4 + (2 * S.field.bound / S.stateRadius) / c) * ‖u - v‖ := by
  have hp := L.profile_room upper q R (z, ζ, a) hq hR hx
  have hp4 : ‖lateralSlowProfiles L.geometry S.slow upper q R (z, ζ, a) (Fin.last S.slow.count)‖ ≤
      1 / 4 :=
    (norm_le_pi_norm _ _).trans (hp.le.trans (min_le_right _ _))
  have hsign : ‖(S.sign : ℂ)‖ = 1 := by
    rcases S.sign_choice with h | h <;> simp [h]
  have hF := graphCongr_field_lipschitz L upper hq hR hx hu hv
  have key : additiveAEquation L.geometry S upper q R (z, ζ, a) u -
      additiveAEquation L.geometry S upper q R (z, ζ, a) v =
      (S.sign : ℂ) * (1 + lateralSlowProfiles L.geometry S.slow upper q R (z, ζ, a)
        (Fin.last S.slow.count)) * (u - v) +
        (additiveAFieldValue L.geometry S upper q R (z, ζ, a) u -
          additiveAFieldValue L.geometry S upper q R (z, ζ, a) v) / ζ := by
    unfold additiveAEquation
    dsimp only
    ring
  rw [key]
  have h1 : ‖(S.sign : ℂ) * (1 + lateralSlowProfiles L.geometry S.slow upper q R (z, ζ, a)
      (Fin.last S.slow.count)) * (u - v)‖ ≤ 5 / 4 * ‖u - v‖ := by
    rw [norm_mul, norm_mul, hsign, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖1 + lateralSlowProfiles L.geometry S.slow upper q R (z, ζ, a) (Fin.last S.slow.count)‖
        ≤ ‖(1 : ℂ)‖ + ‖lateralSlowProfiles L.geometry S.slow upper q R (z, ζ, a)
            (Fin.last S.slow.count)‖ := norm_add_le _ _
      _ ≤ 5 / 4 := by rw [norm_one]; linarith
  have hζpos : 0 < ‖ζ‖ := lt_of_lt_of_le hc hζ
  have h2 : ‖(additiveAFieldValue L.geometry S upper q R (z, ζ, a) u -
      additiveAFieldValue L.geometry S upper q R (z, ζ, a) v) / ζ‖ ≤
      ((2 * S.field.bound / S.stateRadius) * ‖u - v‖) / c := by
    have hB := S.field.bound_positive
    have hS := S.stateRadius_positive
    rw [norm_div]
    gcongr
  calc ‖(S.sign : ℂ) * (1 + lateralSlowProfiles L.geometry S.slow upper q R (z, ζ, a)
        (Fin.last S.slow.count)) * (u - v) +
        (additiveAFieldValue L.geometry S upper q R (z, ζ, a) u -
          additiveAFieldValue L.geometry S upper q R (z, ζ, a) v) / ζ‖
      ≤ ‖(S.sign : ℂ) * (1 + lateralSlowProfiles L.geometry S.slow upper q R (z, ζ, a)
          (Fin.last S.slow.count)) * (u - v)‖ +
        ‖(additiveAFieldValue L.geometry S upper q R (z, ζ, a) u -
          additiveAFieldValue L.geometry S upper q R (z, ζ, a) v) / ζ‖ := norm_add_le _ _
    _ ≤ 5 / 4 * ‖u - v‖ + ((2 * S.field.bound / S.stateRadius) * ‖u - v‖) / c :=
        add_le_add h1 h2
    _ = (5 / 4 + (2 * S.field.bound / S.stateRadius) / c) * ‖u - v‖ := by ring

/-- A larger inner modulus gives a smaller extended lateral domain: only the obstacle condition
depends on the modulus, and it becomes stronger. -/
private theorem graphCongr_domain_mono (G : AdditiveLateralGeometry) (upper : Bool) {q₁ q₂ R₀ : ℝ}
    (hq : q₁ ≤ q₂) : G.domain upper q₂ R₀ ⊆ G.domain upper q₁ R₀ := by
  intro w hw
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon at hw ⊢
  unfold additivePolygon at hw ⊢
  rcases hw with (⟨h1, h2, h3, h4⟩ | h) | h
  · have hob : G.obstacle * q₁ ≤ G.obstacle * q₂ :=
      mul_le_mul_of_nonneg_left hq G.obstacle_positive.le
    exact Or.inl (Or.inl ⟨h1, h2, h3, by linarith⟩)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- The polygon `additivePolygon` is preconnected. Its vertical slices are intervals `(a x, b x)`
in the reflected coordinate, and the polygon is the image of a rectangle under a continuous map
that moves along these intervals. -/
private theorem graphCongr_polygon_preconnected (G : AdditiveLateralGeometry) (upper : Bool)
    {q R : ℝ} (hq : G.threshold < q) (hR : 4 * q < R) :
    IsPreconnected (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) := by
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hq0 : 0 < q := by linarith
  have hRpos : 0 < R := by linarith
  have hqR : q < G.factor * R := by nlinarith [mul_lt_mul_of_pos_right G.factor_large hRpos]
  have ht := G.tilt_positive
  have hs := G.slope_large
  have hst : G.tilt < G.slope := by linarith [G.tilt_small]
  have hoq : G.obstacle * q < G.tilt * (G.factor * R) := by
    nlinarith [mul_lt_mul_of_pos_right G.obstacle_small hq0, mul_lt_mul_of_pos_left hqR ht,
      mul_pos ht hq0]
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = if upper then 1 else -1 := ⟨_, rfl⟩
  have hεsq : ε * ε = 1 := by cases upper <;> simp [hε]
  have hcond : ∀ y : ℝ, (if upper then y else -y) = ε * y := by
    intro y
    cases upper <;> simp [hε]
  have hεabs : ∀ y : ℝ, |ε * y| = |y| := by
    intro y
    rw [abs_mul]
    cases upper <;> simp [hε]
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, ∀ x, a x = max (G.obstacle * q - G.tilt * |x|)
      (-(G.slope * (G.factor * R - |x|))) := ⟨_, fun x => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, ∀ x, b x = G.slope * (G.factor * R - |x|) :=
    ⟨_, fun x => rfl⟩
  have hkey : ∀ x : ℝ, |x| < G.factor * R → G.obstacle * q - G.tilt * |x| < b x := by
    intro x hx
    rw [hb]
    nlinarith [mul_pos (sub_pos.2 hst) (sub_pos.2 hx)]
  have hab : ∀ x : ℝ, |x| < G.factor * R → a x < b x := by
    intro x hx
    have hbpos : 0 < b x := by
      rw [hb]
      exact mul_pos (by linarith) (by linarith)
    rw [ha]
    refine max_lt (hkey x hx) ?_
    rw [← hb x]
    linarith
  have ha_c : Continuous a := by
    have h : a = fun x => max (G.obstacle * q - G.tilt * |x|) (-(G.slope * (G.factor * R - |x|))) :=
      funext ha
    rw [h]
    fun_prop
  have hb_c : Continuous b := by
    have h : b = fun x => G.slope * (G.factor * R - |x|) := funext hb
    rw [h]
    fun_prop
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → ℂ, ∀ p, g p =
      (p.1 : ℂ) + ((ε * (a p.1 + p.2 * (b p.1 - a p.1)) : ℝ) : ℂ) * Complex.I :=
    ⟨_, fun p => rfl⟩
  have hgc : Continuous g := by
    have h : g = fun p : ℝ × ℝ =>
        (p.1 : ℂ) + ((ε * (a p.1 + p.2 * (b p.1 - a p.1)) : ℝ) : ℂ) * Complex.I :=
      funext hg
    rw [h]
    fun_prop
  have hgre : ∀ p, (g p).re = p.1 := fun p => by rw [hg]; simp
  have hgim : ∀ p, (g p).im = ε * (a p.1 + p.2 * (b p.1 - a p.1)) := fun p => by
    rw [hg]
    simp
  have hS : IsPreconnected (Set.Ioo (-(G.factor * R)) (G.factor * R) ×ˢ Set.Ioo (0 : ℝ) 1) :=
    isPreconnected_Ioo.prod isPreconnected_Ioo
  have heq : g '' (Set.Ioo (-(G.factor * R)) (G.factor * R) ×ˢ Set.Ioo (0 : ℝ) 1) =
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    unfold additivePolygon
    apply Set.Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨hp1, hp2⟩ := hp
      obtain ⟨hx1, hx2⟩ := hp1
      obtain ⟨ht0, ht1⟩ := hp2
      have hxabs : |p.1| < G.factor * R := abs_lt.mpr ⟨by linarith, hx2⟩
      have hab' := hab p.1 hxabs
      have hy1 : a p.1 < a p.1 + p.2 * (b p.1 - a p.1) := by nlinarith
      have hy2 : a p.1 + p.2 * (b p.1 - a p.1) < b p.1 := by nlinarith
      have hlow : -(b p.1) < a p.1 + p.2 * (b p.1 - a p.1) := by
        have hle : -(b p.1) ≤ a p.1 := by
          rw [ha, ← hb p.1]
          exact le_max_right _ _
        linarith
      have hyb : |a p.1 + p.2 * (b p.1 - a p.1)| < b p.1 := abs_lt.mpr ⟨hlow, hy2⟩
      have hA1 : G.obstacle * q - G.tilt * |p.1| ≤ a p.1 := by
        rw [ha]
        exact le_max_left _ _
      simp only [Set.mem_ofPred_eq, hgre, hgim]
      refine ⟨by linarith, hx2, ?_, ?_⟩
      · rw [hεabs, ← hb p.1]
        exact hyb
      · rw [hcond, show ε * (ε * (a p.1 + p.2 * (b p.1 - a p.1))) =
          a p.1 + p.2 * (b p.1 - a p.1) by rw [← mul_assoc, hεsq, one_mul]]
        linarith
    · rintro w ⟨hw1, hw2, hw3, hw4⟩
      rw [hcond] at hw4
      have hyabs : |ε * w.im| < b w.re := by
        rw [hεabs, hb]
        exact hw3
      have hygt : -(b w.re) < ε * w.im := (abs_lt.mp hyabs).1
      have hxabs : |w.re| < G.factor * R := abs_lt.mpr ⟨by linarith, hw2⟩
      have hab' := hab w.re hxabs
      have hA : a w.re < ε * w.im := by
        rw [ha]
        refine max_lt hw4 ?_
        rw [← hb w.re]
        exact hygt
      have hτ0 : 0 < (ε * w.im - a w.re) / (b w.re - a w.re) :=
        div_pos (sub_pos.2 hA) (sub_pos.2 hab')
      have hτ1 : (ε * w.im - a w.re) / (b w.re - a w.re) < 1 :=
        (div_lt_one (sub_pos.2 hab')).mpr (by linarith [(abs_lt.mp hyabs).2])
      refine ⟨(w.re, (ε * w.im - a w.re) / (b w.re - a w.re)),
        Set.mk_mem_prod ⟨by linarith, hw2⟩ ⟨hτ0, hτ1⟩, ?_⟩
      apply Complex.ext
      · rw [hgre]
      · rw [hgim]
        dsimp only
        have hid : a w.re + (ε * w.im - a w.re) / (b w.re - a w.re) * (b w.re - a w.re) =
            ε * w.im := by
          rw [div_mul_cancel₀ _ (sub_pos.2 hab').ne']
          ring
        rw [hid, ← mul_assoc, hεsq, one_mul]
  rw [← heq]
  exact hS.image g hgc.continuousOn

/-- The extended lateral domain is preconnected: the polygon is preconnected, and each vertex
disk is convex and meets the polygon. -/
private theorem graphCongr_domain_preconnected (G : AdditiveLateralGeometry) (upper : Bool)
    {q R : ℝ} (hq : G.threshold < q) (hR : 4 * q < R) : IsPreconnected (G.domain upper q R) := by
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hq0 : 0 < q := by linarith
  have hRpos : 0 < R := by linarith
  have hF8 : 8 * R < G.factor * R := mul_lt_mul_of_pos_right G.factor_large hRpos
  have hFpos : 0 < G.factor * R := by linarith
  have hq32 : 32 * q < G.factor * R := by linarith
  have ht := G.tilt_positive
  have hoq2 : G.obstacle * q < G.tilt * (G.factor * R) / 2 := by
    nlinarith [mul_lt_mul_of_pos_right G.obstacle_small hq0, mul_lt_mul_of_pos_left hq32 ht,
      mul_pos ht hFpos]
  have hr := G.vertexRadius_positive
  have hr8 := G.vertexRadius_small
  have hδ : 0 < G.vertexRadius / 2 := by linarith
  have hδF : G.vertexRadius / 2 ≤ G.factor * R / 2 := by linarith
  -- a point on the real axis, with `|x| < F` and `o q < t |x|`, lies in the polygon
  have hreal : ∀ x : ℝ, |x| < G.factor * R → G.obstacle * q < G.tilt * |x| →
      ((x : ℝ) : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    intro x hx hox
    have hsl := G.slope_large
    have hx' := abs_lt.mp hx
    have hz : ∀ w : ℂ, w.im = 0 → (if upper then w.im else -w.im) = 0 := by
      intro w hw
      cases upper <;> simp [hw]
    unfold additivePolygon
    simp only [Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Complex.ofReal_re]
      linarith [hx'.1]
    · rw [Complex.ofReal_re]
      linarith [hx'.2]
    · rw [Complex.ofReal_im, abs_zero, Complex.ofReal_re]
      exact mul_pos (by linarith) (by linarith)
    · rw [Complex.ofReal_re, hz _ (Complex.ofReal_im x)]
      linarith
  have habsL : |-(G.factor * R) + G.vertexRadius / 2| = G.factor * R - G.vertexRadius / 2 := by
    rw [abs_of_neg (by linarith)]
    ring
  have habsR : |G.factor * R - G.vertexRadius / 2| = G.factor * R - G.vertexRadius / 2 :=
    abs_of_pos (by linarith)
  have hL : ((-(G.factor * R) + G.vertexRadius / 2 : ℝ) : ℂ) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    refine hreal _ ?_ ?_
    · rw [abs_lt]
      constructor <;> linarith
    · rw [habsL]
      nlinarith [mul_le_mul_of_nonneg_left
        (show G.factor * R / 2 ≤ G.factor * R - G.vertexRadius / 2 by linarith) ht.le]
  have hR' : ((G.factor * R - G.vertexRadius / 2 : ℝ) : ℂ) ∈
      additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
    refine hreal _ ?_ ?_
    · rw [abs_lt]
      constructor <;> linarith
    · rw [habsR]
      nlinarith [mul_le_mul_of_nonneg_left
        (show G.factor * R / 2 ≤ G.factor * R - G.vertexRadius / 2 by linarith) ht.le]
  have hBL : ((-(G.factor * R) + G.vertexRadius / 2 : ℝ) : ℂ) ∈
      Metric.ball (-((G.factor * R : ℝ) : ℂ)) G.vertexRadius := by
    rw [Metric.mem_ball, dist_eq_norm]
    have e : ((-(G.factor * R) + G.vertexRadius / 2 : ℝ) : ℂ) -
        (-((G.factor * R : ℝ) : ℂ)) = ((G.vertexRadius / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    linarith
  have hBR : ((G.factor * R - G.vertexRadius / 2 : ℝ) : ℂ) ∈
      Metric.ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius := by
    rw [Metric.mem_ball, dist_eq_norm]
    have e : ((G.factor * R - G.vertexRadius / 2 : ℝ) : ℂ) - ((G.factor * R : ℝ) : ℂ) =
        -((G.vertexRadius / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    linarith
  have hP := graphCongr_polygon_preconnected G upper hq hR
  have hcvL := (convex_ball (-((G.factor * R : ℝ) : ℂ)) G.vertexRadius).isPreconnected
  have hcvR := (convex_ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius).isPreconnected
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
  have hA : IsPreconnected (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ∪
      Metric.ball (-((G.factor * R : ℝ) : ℂ)) G.vertexRadius) :=
    IsPreconnected.union' ⟨((-(G.factor * R) + G.vertexRadius / 2 : ℝ) : ℂ), hL, hBL⟩ hP hcvL
  exact IsPreconnected.union' ⟨((G.factor * R - G.vertexRadius / 2 : ℝ) : ℂ), Or.inl hR', hBR⟩
    hA hcvR

/-- Two lateral graphs (inner moduli `q₁ ≤ q₂`, same outer modulus) that see the same slow profiles and ordinary parameters
agree on the smaller domain.
Proof sketch. `g_i ζ := L.graph upper q_i R₀ (z_i, ζ, a_i)` on `U := G.domain upper q₂ R₀` (open, preconnected:
`isPreconnected_lateralDomain`; `⊆` the domain of `q₁`: `lateralDomain_mono`). Both solve `g' = F(ζ, g)` with the same
`F(ζ, v) = additiveAEquation …` (`graph_equation`; `additiveAEquation` reads only the profiles, the state and the ordinary
parameters: `hprof`, `hord`), and `‖g_i‖ ≤ stateRadius / 16` (`graph_small`). `F` is Lipschitz in `v` on `‖v‖ ≤ stateRadius/2`,
locally uniformly in `ζ` (field Lipschitz bound as in `principalEquation_lipschitz`, Pending/PrincipalEquation.lean, or Cauchy for
the analytic field on the larger state disk `S.stateRadius > 4 stateRadius`). The set `E := {ζ ∈ U | g₁ ζ = g₂ ζ}` is closed in `U`
(continuity, `graph_analytic`) and open: if `g₁ ζ₀ = g₂ ζ₀`, for `ζ` in a ball around `ζ₀` inside `U` the functions
`t ↦ g_i (ζ₀ + t (ζ - ζ₀))` solve the same ODE on `[0, 1]` with the same initial value, so they agree
(`ODE_solution_unique_of_mem_Icc_right`, as in `framedPassage_congr`, PassageFlow.lean:347). It contains the vertex
`(if sign = -1 then -(factor R₀) else factor R₀)`, where both graphs are `0` (`graph_boundary`). Hence `E = U`
(`IsPreconnected` and clopen). Source: `06-additive.tex:230–245`. -/
theorem lateral_graph_congr {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (upper : Bool) {q₁ q₂ R₀ : ℝ}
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
    ∀ ζ ∈ L.geometry.domain upper q₂ R₀,
      L.graph upper q₁ R₀ (z₁, ζ, a₁) = L.graph upper q₂ R₀ (z₂, ζ, a₂) := by
  set U := L.geometry.domain upper q₂ R₀ with hUdef
  have hU_open : IsOpen U := graphCongr_domain_isOpen L.geometry upper q₂ R₀
  have hU_pre : IsPreconnected U := graphCongr_domain_preconnected L.geometry upper h₂ h₂R
  have hmem₁ : ∀ ζ ∈ U, (z₁, ζ, a₁) ∈
      additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₁ R₀ :=
    fun ζ hζ => ⟨hz₁, graphCongr_domain_mono L.geometry upper hq hζ, ha₁⟩
  have hmem₂ : ∀ ζ ∈ U, (z₂, ζ, a₂) ∈
      additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₂ R₀ :=
    fun ζ hζ => ⟨hz₂, hζ, ha₂⟩
  have hd₁ : ∀ ζ ∈ U, HasDerivAt (fun w => L.graph upper q₁ R₀ (z₁, w, a₁))
      (additiveAEquation L.geometry S upper q₁ R₀ (z₁, ζ, a₁) (L.graph upper q₁ R₀ (z₁, ζ, a₁))) ζ :=
    fun ζ hζ => L.graph_equation upper q₁ R₀ (z₁, ζ, a₁) h₁ h₁R (hmem₁ ζ hζ)
  have hd₂ : ∀ ζ ∈ U, HasDerivAt (fun w => L.graph upper q₂ R₀ (z₂, w, a₂))
      (additiveAEquation L.geometry S upper q₂ R₀ (z₂, ζ, a₂) (L.graph upper q₂ R₀ (z₂, ζ, a₂))) ζ :=
    fun ζ hζ => L.graph_equation upper q₂ R₀ (z₂, ζ, a₂) h₂ h₂R (hmem₂ ζ hζ)
  have hAE : ∀ ζ ∈ U, ∀ v : ℂ, additiveAEquation L.geometry S upper q₁ R₀ (z₁, ζ, a₁) v =
      additiveAEquation L.geometry S upper q₂ R₀ (z₂, ζ, a₂) v :=
    fun ζ hζ v => graphCongr_equation_congr L.geometry S upper (hprof ζ hζ) hord v
  set E : Set ℂ := {ζ | ζ ∈ U ∧
    L.graph upper q₁ R₀ (z₁, ζ, a₁) = L.graph upper q₂ R₀ (z₂, ζ, a₂)} with hEdef
  have hEmem : ∀ ζ, ζ ∈ E ↔ (ζ ∈ U ∧
      L.graph upper q₁ R₀ (z₁, ζ, a₁) = L.graph upper q₂ R₀ (z₂, ζ, a₂)) :=
    fun ζ => Iff.rfl
  set vert : ℂ := ((if S.sign = -1 then -(L.geometry.factor * R₀) else L.geometry.factor * R₀ : ℝ) :
    ℂ) with hvert
  have hvertU : vert ∈ U := graphCongr_vertex_mem L.geometry S.sign upper q₂ R₀
  have hvert₁ : L.graph upper q₁ R₀ (z₁, vert, a₁) = 0 :=
    L.graph_boundary upper q₁ R₀ z₁ a₁ h₁ h₁R hz₁ ha₁
  have hvert₂ : L.graph upper q₂ R₀ (z₂, vert, a₂) = 0 :=
    L.graph_boundary upper q₂ R₀ z₂ a₂ h₂ h₂R hz₂ ha₂
  have hvertE : vert ∈ E := (hEmem vert).2 ⟨hvertU, by rw [hvert₁, hvert₂]⟩
  -- Local uniqueness: near a point of agreement, the two graphs agree on a whole ball.
  have hlocal : ∀ ζ₀ ∈ E, ∃ ε > 0, Metric.ball ζ₀ ε ⊆ E := by
    intro ζ₀ hζ₀
    obtain ⟨hζ₀U, hζ₀eq⟩ := (hEmem ζ₀).1 hζ₀
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hU_open ζ₀ hζ₀U
    have hn : 0 < ‖ζ₀‖ := norm_pos_iff.mpr (graphCongr_domain_ne_zero L.geometry upper h₂ h₂R hζ₀U)
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ‖ζ₀‖ / 2 := ⟨_, rfl⟩
    have hc : 0 < c := by rw [hcdef]; linarith
    refine ⟨min ε₀ c, lt_min hε₀ hc, ?_⟩
    intro ζ hζ
    rw [Metric.mem_ball, dist_eq_norm] at hζ
    obtain ⟨d, hd⟩ : ∃ d : ℂ, d = ζ - ζ₀ := ⟨_, rfl⟩
    have hdε₀ : ‖d‖ < ε₀ := by rw [hd]; exact lt_of_lt_of_le hζ (min_le_left _ _)
    have hdc : ‖d‖ < c := by rw [hd]; exact lt_of_lt_of_le hζ (min_le_right _ _)
    have hζU : ζ ∈ U := hball (by rw [Metric.mem_ball, dist_eq_norm, ← hd]; exact hdε₀)
    -- the segment from ζ₀ to ζ
    obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ → ℂ, ∀ t : ℝ, γ t = ζ₀ + (t : ℂ) * d :=
      ⟨fun t => ζ₀ + (t : ℂ) * d, fun t => rfl⟩
    have hγd : ∀ t : ℝ, HasDerivAt γ d t := by
      intro t
      have hfun : γ = fun t : ℝ => ζ₀ + (t : ℂ) * d := funext hγdef
      rw [hfun]
      have h := ((hasDerivAt_id t).ofReal_comp.mul_const d).const_add ζ₀
      simpa using h
    have hγU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := by
      intro t ht
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, hγdef t,
        show ζ₀ + (t : ℂ) * d - ζ₀ = (t : ℂ) * d by ring, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (norm_nonneg d)]
    have hγn : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ ‖γ t‖ := by
      intro t ht
      have h1 : ‖γ t - ζ₀‖ ≤ ‖d‖ := by
        rw [hγdef t, show ζ₀ + (t : ℂ) * d - ζ₀ = (t : ℂ) * d by ring, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg ht.1]
        nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (norm_nonneg d)]
      have h2 := norm_sub_norm_le ζ₀ (γ t)
      rw [norm_sub_rev] at h2
      linarith
    have hγ0 : γ 0 = ζ₀ := by
      rw [hγdef 0, Complex.ofReal_zero, zero_mul, add_zero]
    have hγ1 : γ 1 = ζ := by
      have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
      rw [hγdef 1, hd, h1]
      ring
    -- both graphs solve the same ODE along the segment
    have hF₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => L.graph upper q₁ R₀ (z₁, γ t, a₁))
        (additiveAEquation L.geometry S upper q₁ R₀ (z₁, γ t, a₁)
          (L.graph upper q₁ R₀ (z₁, γ t, a₁)) * d) t :=
      fun t ht => (hd₁ (γ t) (hγU t ht)).comp t (hγd t)
    have hF₂ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => L.graph upper q₂ R₀ (z₂, γ t, a₂))
        (additiveAEquation L.geometry S upper q₂ R₀ (z₂, γ t, a₂)
          (L.graph upper q₂ R₀ (z₂, γ t, a₂)) * d) t :=
      fun t ht => (hd₂ (γ t) (hγU t ht)).comp t (hγd t)
    have hV₁ : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun t => L.graph upper q₁ R₀ (z₁, γ t, a₁))
        ((fun x => d * additiveAEquation L.geometry S upper q₂ R₀ (z₂, γ t, a₂) x)
          (L.graph upper q₁ R₀ (z₁, γ t, a₁))) (Ici t) t := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
      refine HasDerivAt.hasDerivWithinAt ((hF₁ t ht').congr_deriv ?_)
      dsimp only
      rw [hAE (γ t) (hγU t ht')]
      ring
    have hV₂ : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun t => L.graph upper q₂ R₀ (z₂, γ t, a₂))
        ((fun x => d * additiveAEquation L.geometry S upper q₂ R₀ (z₂, γ t, a₂) x)
          (L.graph upper q₂ R₀ (z₂, γ t, a₂))) (Ici t) t := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
      refine HasDerivAt.hasDerivWithinAt ((hF₂ t ht').congr_deriv ?_)
      dsimp only
      ring
    have hcont₁ : ContinuousOn (fun t => L.graph upper q₁ R₀ (z₁, γ t, a₁)) (Icc 0 1) :=
      fun t ht => (hF₁ t ht).continuousAt.continuousWithinAt
    have hcont₂ : ContinuousOn (fun t => L.graph upper q₂ R₀ (z₂, γ t, a₂)) (Icc 0 1) :=
      fun t ht => (hF₂ t ht).continuousAt.continuousWithinAt
    have hfs₁ : ∀ t ∈ Ico (0 : ℝ) 1,
        (fun t => L.graph upper q₁ R₀ (z₁, γ t, a₁)) t ∈
          Metric.closedBall (0 : ℂ) (L.stateRadius / 16) := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      exact L.graph_small upper q₁ R₀ (z₁, γ t, a₁) h₁ h₁R
        (hmem₁ _ (hγU t (Ico_subset_Icc_self ht)))
    have hfs₂ : ∀ t ∈ Ico (0 : ℝ) 1,
        (fun t => L.graph upper q₂ R₀ (z₂, γ t, a₂)) t ∈
          Metric.closedBall (0 : ℂ) (L.stateRadius / 16) := by
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      exact L.graph_small upper q₂ R₀ (z₂, γ t, a₂) h₂ h₂R
        (hmem₂ _ (hγU t (Ico_subset_Icc_self ht)))
    -- the uniform Lipschitz constant along the segment
    have hB := S.field.bound_positive
    have hS := S.stateRadius_positive
    have hMnn : 0 ≤ 5 / 4 + (2 * S.field.bound / S.stateRadius) / c :=
      add_nonneg (by norm_num) (div_nonneg (div_nonneg (by linarith) hS.le) hc.le)
    have hKnn : 0 ≤ ‖d‖ * (5 / 4 + (2 * S.field.bound / S.stateRadius) / c) :=
      mul_nonneg (norm_nonneg d) hMnn
    obtain ⟨Kc, hKc⟩ : ∃ K : NNReal, (K : ℝ) = ‖d‖ * (5 / 4 + (2 * S.field.bound / S.stateRadius) / c) :=
      ⟨⟨_, hKnn⟩, rfl⟩
    have hLip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith Kc
        (fun x => d * additiveAEquation L.geometry S upper q₂ R₀ (z₂, γ t, a₂) x)
        (Metric.closedBall (0 : ℂ) (L.stateRadius / 16)) := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have hx' : ‖x‖ ≤ L.stateRadius / 16 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hy' : ‖y‖ ≤ L.stateRadius / 16 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hE := graphCongr_equation_lipschitz L upper h₂ h₂R (hmem₂ _ (hγU t ht')) hc
        (hγn t ht') hx' hy'
      rw [dist_eq_norm, dist_eq_norm, hKc, ← mul_sub, norm_mul]
      calc ‖d‖ * ‖additiveAEquation L.geometry S upper q₂ R₀ (z₂, γ t, a₂) x -
            additiveAEquation L.geometry S upper q₂ R₀ (z₂, γ t, a₂) y‖
          ≤ ‖d‖ * ((5 / 4 + (2 * S.field.bound / S.stateRadius) / c) * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left hE (norm_nonneg _)
        _ = ‖d‖ * (5 / 4 + (2 * S.field.bound / S.stateRadius) / c) * ‖x - y‖ := by ring
    have hstart : L.graph upper q₁ R₀ (z₁, γ 0, a₁) = L.graph upper q₂ R₀ (z₂, γ 0, a₂) := by
      rw [hγ0]
      exact hζ₀eq
    have hode := ODE_solution_unique_of_mem_Icc_right (E := ℂ)
      (v := fun t x => d * additiveAEquation L.geometry S upper q₂ R₀ (z₂, γ t, a₂) x)
      (s := fun _ => Metric.closedBall (0 : ℂ) (L.stateRadius / 16)) (K := Kc)
      (f := fun t => L.graph upper q₁ R₀ (z₁, γ t, a₁))
      (g := fun t => L.graph upper q₂ R₀ (z₂, γ t, a₂)) (a := 0) (b := 1)
      hLip hcont₁ hV₁ hfs₁ hcont₂ hV₂ hfs₂ hstart
    have hmem1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hfinal : L.graph upper q₁ R₀ (z₁, γ 1, a₁) = L.graph upper q₂ R₀ (z₂, γ 1, a₂) :=
      hode hmem1
    rw [hγ1] at hfinal
    exact (hEmem ζ).2 ⟨hζU, hfinal⟩
  -- Agreement is an open condition on E, and E is closed in U.
  have hE_sub : E ⊆ interior E := by
    intro ζ₀ hζ₀
    obtain ⟨ε, hε, hball⟩ := hlocal ζ₀ hζ₀
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds ζ₀ hε) hball
  have hcl : ∀ x ∈ closure E, x ∈ U → x ∈ E := by
    intro x hxcl hxU
    have hcx : ContinuousAt
        (fun ζ => L.graph upper q₁ R₀ (z₁, ζ, a₁) - L.graph upper q₂ R₀ (z₂, ζ, a₂)) x :=
      (hd₁ x hxU).continuousAt.sub (hd₂ x hxU).continuousAt
    have hsub0 : (fun ζ => L.graph upper q₁ R₀ (z₁, ζ, a₁) - L.graph upper q₂ R₀ (z₂, ζ, a₂)) ''
        E ⊆ {0} := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [Set.mem_singleton_iff, sub_eq_zero]
      exact ((hEmem y).1 hy).2
    have h0 := closure_minimal hsub0 isClosed_singleton (mem_closure_image hcx hxcl)
    simp only [Set.mem_singleton_iff, sub_eq_zero] at h0
    exact (hEmem x).2 ⟨hxU, h0⟩
  have hsubU : U ⊆ interior E := by
    refine hU_pre.subset_of_closure_inter_subset isOpen_interior ⟨vert, hvertU, hE_sub hvertE⟩ ?_
    rintro x ⟨hxcl, hxU⟩
    exact hE_sub (hcl x (closure_mono interior_subset hxcl) hxU)
  intro ζ hζ
  exact ((hEmem ζ).1 (interior_subset (hsubU hζ))).2

end Hilbert16.AdditiveA

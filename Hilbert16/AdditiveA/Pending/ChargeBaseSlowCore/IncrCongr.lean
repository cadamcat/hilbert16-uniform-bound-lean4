import Hilbert16.AdditiveA.ChargeSeries
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralGraphCongr
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralProfileCongr
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Independence of the slow increment from the frozen inner modulus -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The polygon shrinks as the inner modulus grows, because the obstacle term is nonnegative. -/
private theorem additivePolygon_antitone_modulus (f s o t : ℝ) (upper : Bool) {qa qb R : ℝ}
    (ho : 0 ≤ o) (hq : qa ≤ qb) :
    additivePolygon f s o t qb R upper ⊆ additivePolygon f s o t qa R upper := by
  intro w hw
  unfold additivePolygon at hw ⊢
  simp only [Set.mem_setOf_eq] at hw ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hm := mul_le_mul_of_nonneg_left hq ho
  exact ⟨h1, h2, h3, lt_of_le_of_lt (by linarith) h4⟩

/-- A convex combination with weights `a`, `b` preserves strict inequalities between the terms. -/
private theorem comb_lt_of_le {a b u v p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u < p) (hv : v < q) : a * u + b * v < a * p + b * q := by
  by_cases h0 : 0 < a
  · linarith [mul_lt_mul_of_pos_left hu h0, mul_le_mul_of_nonneg_left hv.le hb]
  · have ha0 : a = 0 := le_antisymm (not_lt.1 h0) ha
    have hb1 : b = 1 := by linarith
    rw [ha0, hb1]
    linarith

/-- The right half of the polygon is convex: on `0 < re w` its constraints are linear. -/
private theorem right_half_convex (f s o t Q R : ℝ) (upper : Bool) :
    Convex ℝ {w : ℂ | w ∈ additivePolygon f s o t Q R upper ∧ 0 < w.re} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq, additivePolygon] at hx hy ⊢
  obtain ⟨⟨hx1, hx2, hx3, hx4⟩, hxr⟩ := hx
  obtain ⟨⟨hy1, hy2, hy3, hy4⟩, hyr⟩ := hy
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have hzr : 0 < a * x.re + b * y.re := by
    rcases ha.eq_or_lt with h | h
    · have hb1 : b = 1 := by linarith
      rw [← h, hb1]
      linarith
    · linarith [mul_pos h hxr, mul_nonneg hb hyr.le]
  rw [abs_of_pos hxr] at hx3 hx4
  rw [abs_of_pos hyr] at hy3 hy4
  rw [abs_of_pos hzr]
  have ex : a * (-f * R) + b * (-f * R) = -f * R := by rw [← add_mul, hab, one_mul]
  have efR : a * (f * R) + b * (f * R) = f * R := by rw [← add_mul, hab, one_mul]
  have eK : a * (s * (f * R - x.re)) + b * (s * (f * R - y.re)) =
      s * (f * R - (a * x.re + b * y.re)) := by
    linear_combination (s * (f * R)) * hab
  have eK' : a * (-(s * (f * R - x.re))) + b * (-(s * (f * R - y.re))) =
      -(s * (f * R - (a * x.re + b * y.re))) := by
    linear_combination (-(s * (f * R))) * hab
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hzr⟩
  · have c := comb_lt_of_le ha hb hab hx1 hy1
    linarith
  · have c := comb_lt_of_le ha hb hab hx2 hy2
    linarith
  · rw [abs_lt]
    constructor
    · have c := comb_lt_of_le ha hb hab (abs_lt.1 hx3).1 (abs_lt.1 hy3).1
      linarith
    · have c := comb_lt_of_le ha hb hab (abs_lt.1 hx3).2 (abs_lt.1 hy3).2
      linarith
  · have eQ : a * (o * Q - t * x.re) + b * (o * Q - t * y.re) = o * Q - t * (a * x.re + b * y.re) := by
      linear_combination (o * Q) * hab
    split_ifs at hx4 hy4 ⊢ with hu
    · have c := comb_lt_of_le ha hb hab hx4 hy4
      linarith
    · have c := comb_lt_of_le ha hb hab hx4 hy4
      have e2 : a * (-x.im) + b * (-y.im) = -(a * x.im + b * y.im) := by ring
      linarith

/-- A function with zero complex derivative on a convex set takes equal values at any two of its points. -/
private theorem const_of_zero_deriv_on_convex {G : ℂ → ℂ} {U : Set ℂ} (hU : Convex ℝ U)
    (hG : ∀ w ∈ U, HasDerivAt G 0 w) {w₁ w₂ : ℂ} (h₁ : w₁ ∈ U) (h₂ : w₂ ∈ U) :
    G w₁ = G w₂ := by
  have hseg : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun y : ℝ => G (w₁ + (y : ℂ) * (w₂ - w₁))) 0 t := by
    intro t ht
    have hmem : w₁ + (t : ℂ) * (w₂ - w₁) ∈ U := by
      have h := hU.add_smul_sub_mem h₁ h₂ ht
      rwa [Complex.real_smul] at h
    have hlin : HasDerivAt (fun y : ℂ => w₁ + y * (w₂ - w₁)) (w₂ - w₁) (t : ℂ) := by
      simpa using ((hasDerivAt_id' (t : ℂ)).mul_const (w₂ - w₁)).const_add w₁
    have hc := (hG _ hmem).comp (t : ℂ) hlin
    rw [zero_mul] at hc
    exact hc.comp_ofReal
  have hcont : ContinuousOn (fun y : ℝ => G (w₁ + (y : ℂ) * (w₂ - w₁))) (Icc 0 1) :=
    fun t ht => (hseg t ht).continuousAt.continuousWithinAt
  have hder : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun y : ℝ => G (w₁ + (y : ℂ) * (w₂ - w₁))) 0 (Ici t) t :=
    fun t ht => (hseg t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have h := constant_of_has_deriv_right_zero hcont hder 1 ⟨zero_le_one, le_rfl⟩
  have e1 : w₁ + ((1 : ℝ) : ℂ) * (w₂ - w₁) = w₂ := by push_cast; ring
  have e0 : w₁ + ((0 : ℝ) : ℂ) * (w₂ - w₁) = w₁ := by push_cast; ring
  simp only [e1, e0] at h
  exact h.symm

/-- The linear slope at an endpoint depends only on the slow profiles, the endpoint and the ordinary parameters. -/
private theorem additiveALinearSlope_congr (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    (upper : Bool) {qa qb R₀ : ℝ} {xa xb : AdditiveLateralPoint S}
    (hP : lateralSlowProfiles G S.slow upper qa R₀ xa = lateralSlowProfiles G S.slow upper qb R₀ xb)
    (hx : xa.2.1 = xb.2.1)
    (hO : ∀ i : Fin S.ordinaryDimension,
      xa.2.2 (Fin.natAdd (S.slow.count + 1) i) = xb.2.2 (Fin.natAdd (S.slow.count + 1) i))
    (v : ℂ) :
    additiveALinearSlope G S upper qa R₀ xa v = additiveALinearSlope G S upper qb R₀ xb v := by
  have hargs : ∀ w : ℂ, additiveAArguments G S upper qa R₀ xa w =
      additiveAArguments G S upper qb R₀ xb w := by
    intro w
    unfold additiveAArguments
    rw [hP]
    congr 1
    funext i
    exact hO i
  have hfun : additiveAFieldValue G S upper qa R₀ xa = additiveAFieldValue G S upper qb R₀ xb := by
    funext w
    unfold additiveAFieldValue
    rw [hargs w]
  unfold additiveALinearSlope additiveAStateSlope
  rw [hfun, hx, congrFun hP (Fin.last S.slow.count)]

/-- Two lateral constructions whose inner moduli satisfy `qa ≤ qb` share the derivative of their canonical
primitives at every endpoint of the polygon of the larger modulus. -/
private theorem slope_agree_of_le {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (upper : Bool)
    {qa qb R₀ : ℝ} (ha : L.geometry.threshold < qa) (haR : 4 * qa < R₀)
    (hb : L.geometry.threshold < qb) (hbR : 4 * qb < R₀) (hab : qa ≤ qb)
    {za zb : ℂ} {aa ab : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hza : za ∈ L.geometry.innerRoom upper qa R₀) (hzb : zb ∈ L.geometry.innerRoom upper qb R₀)
    (hreza : 0 < za.re) (hrezb : 0 < zb.re)
    (haa : aa ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₀)
    (hab' : ab ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₀)
    (hpos : ∀ i : Fin (S.slow.count + 1), 0 < additiveSlowWeight S.slow i →
      aa (Fin.castAdd S.ordinaryDimension i) = ab (Fin.castAdd S.ordinaryDimension i))
    (hneg : ∀ i : Fin (S.slow.count + 1), ¬ 0 < additiveSlowWeight S.slow i →
      aa (Fin.castAdd S.ordinaryDimension i) * Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log za) =
        ab (Fin.castAdd S.ordinaryDimension i) * Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log zb))
    (hord : ∀ i : Fin S.ordinaryDimension,
      aa (Fin.natAdd (S.slow.count + 1) i) = ab (Fin.natAdd (S.slow.count + 1) i))
    {ζ : ℂ} (hζ : ζ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt qb R₀ upper) :
    ∃ s : ℂ, HasDerivAt (fun w => canonicalPrimitive L upper qa R₀ (za, w, aa)) s ζ ∧
      HasDerivAt (fun w => canonicalPrimitive L upper qb R₀ (zb, w, ab)) s ζ := by
  have hprof := lateralProfiles_congr L upper ha haR hb hbR hab hza hzb hreza hrezb hpos hneg
  have hgraph := lateral_graph_congr L upper ha haR hb hbR hab hza hzb haa hab' hprof hord
  have hdom : ζ ∈ L.geometry.domain upper qb R₀ := Or.inl (Or.inl hζ)
  have hζa := additivePolygon_antitone_modulus _ _ _ _ upper L.geometry.obstacle_positive.le hab hζ
  have hG := hgraph ζ hdom
  have hP := hprof ζ hdom
  have hza' : (za, ζ, aa) ∈ lateralPolygonDomain L upper qa R₀ := by
    simp only [lateralPolygonDomain, Set.mem_setOf_eq]
    exact ⟨hza, hζa, haa⟩
  have hzb' : (zb, ζ, ab) ∈ lateralPolygonDomain L upper qb R₀ := by
    simp only [lateralPolygonDomain, Set.mem_setOf_eq]
    exact ⟨hzb, hζ, hab'⟩
  have h1 : HasDerivAt (fun w => canonicalPrimitive L upper qa R₀ (za, w, aa))
      (additiveALinearSlope L.geometry S upper qa R₀ (za, ζ, aa) (L.graph upper qa R₀ (za, ζ, aa))) ζ :=
    (canonicalPrimitive_spec L upper ha haR).2 _ hza'
  have h2 : HasDerivAt (fun w => canonicalPrimitive L upper qb R₀ (zb, w, ab))
      (additiveALinearSlope L.geometry S upper qb R₀ (zb, ζ, ab) (L.graph upper qb R₀ (zb, ζ, ab))) ζ :=
    (canonicalPrimitive_spec L upper hb hbR).2 _ hzb'
  refine ⟨_, h1, ?_⟩
  rw [hG, additiveALinearSlope_congr L.geometry S upper hP rfl hord]
  exact h2

/-- Slow increments between two endpoints of the right half of the polygon do not depend on the frozen inner modulus or the
inner clock when the profiles match.
Proof sketch: the graphs agree (`lateral_graph_congr`, profiles by `lateralProfiles_congr`), hence so do the linear slopes
`additiveALinearSlope` at the graph; both canonical primitives have that derivative along the endpoint on the smaller polygon
domain (`canonicalPrimitive_spec`, `IsSlopePrimitive`), so `ζ ↦ Λ₁(z₁, ζ, a₁) - Λ₂(z₂, ζ, a₂)` has derivative `0` on the open
preconnected set `{ζ ∈ additivePolygon … q₂ R₀ | 0 < re ζ}` (convex: an intersection of half-planes on `re > 0`), hence is constant
there; the subtracted action terms `sign (ζ + δ q log ζ)` agree (`δ₁ z₁ = δ₂ z₂`). Source: `06-additive.tex:729–733,813–826`. -/
theorem slowIncrement_congr {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (upper : Bool)
    {q₁ q₂ R₀ : ℝ} (h₁ : L.geometry.threshold < q₁) (h₁R : 4 * q₁ < R₀) (h₂ : L.geometry.threshold < q₂)
    (h₂R : 4 * q₂ < R₀) {z₁ z₂ δ₁ δ₂ : ℂ} {a₁ a₂ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz₁ : z₁ ∈ L.geometry.innerRoom upper q₁ R₀) (hz₂ : z₂ ∈ L.geometry.innerRoom upper q₂ R₀)
    (hre₁ : 0 < z₁.re) (hre₂ : 0 < z₂.re)
    (ha₁ : a₁ ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₀)
    (ha₂ : a₂ ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₀)
    (hpos : ∀ i : Fin (S.slow.count + 1), 0 < additiveSlowWeight S.slow i →
      a₁ (Fin.castAdd S.ordinaryDimension i) = a₂ (Fin.castAdd S.ordinaryDimension i))
    (hneg : ∀ i : Fin (S.slow.count + 1), ¬ 0 < additiveSlowWeight S.slow i →
      a₁ (Fin.castAdd S.ordinaryDimension i) * Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log z₁) =
        a₂ (Fin.castAdd S.ordinaryDimension i) * Complex.exp (-(additiveSlowWeight S.slow i : ℂ) * Complex.log z₂))
    (hord : ∀ i : Fin S.ordinaryDimension,
      a₁ (Fin.natAdd (S.slow.count + 1) i) = a₂ (Fin.natAdd (S.slow.count + 1) i))
    (hδ : δ₁ * z₁ = δ₂ * z₂) {ζ₁ ζ₂ : ℂ}
    (hζ₁ : ζ₁ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt
      (max q₁ q₂) R₀ upper) (hζ₂ : ζ₂ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt (max q₁ q₂) R₀ upper) (hre₁' : 0 < ζ₁.re) (hre₂' : 0 < ζ₂.re) :
    slowPrimitivePart S (canonicalPrimitive L upper q₁ R₀) δ₁ z₁ (z₁, ζ₁, a₁) -
        slowPrimitivePart S (canonicalPrimitive L upper q₁ R₀) δ₁ z₁ (z₁, ζ₂, a₁) =
      slowPrimitivePart S (canonicalPrimitive L upper q₂ R₀) δ₂ z₂ (z₂, ζ₁, a₂) -
        slowPrimitivePart S (canonicalPrimitive L upper q₂ R₀) δ₂ z₂ (z₂, ζ₂, a₂) := by
  have hderiv : ∀ w ∈ {w : ℂ | w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt (max q₁ q₂) R₀ upper ∧ 0 < w.re},
      HasDerivAt (fun w => canonicalPrimitive L upper q₁ R₀ (z₁, w, a₁) -
        canonicalPrimitive L upper q₂ R₀ (z₂, w, a₂)) 0 w := by
    rintro w ⟨hwp, -⟩
    obtain ⟨s, h1, h2⟩ : ∃ s : ℂ,
        HasDerivAt (fun w => canonicalPrimitive L upper q₁ R₀ (z₁, w, a₁)) s w ∧
          HasDerivAt (fun w => canonicalPrimitive L upper q₂ R₀ (z₂, w, a₂)) s w := by
      rcases le_total q₁ q₂ with hq | hq
      · rw [max_eq_right hq] at hwp
        exact slope_agree_of_le L upper h₁ h₁R h₂ h₂R hq hz₁ hz₂ hre₁ hre₂ ha₁ ha₂ hpos hneg hord hwp
      · rw [max_eq_left hq] at hwp
        obtain ⟨s, hs1, hs2⟩ := slope_agree_of_le L upper h₂ h₂R h₁ h₁R hq hz₂ hz₁ hre₂ hre₁ ha₂ ha₁
          (fun i hi => (hpos i hi).symm) (fun i hi => (hneg i hi).symm) (fun i => (hord i).symm) hwp
        exact ⟨s, hs2, hs1⟩
    have h := h1.sub h2
    rw [sub_self] at h
    exact h
  have key : canonicalPrimitive L upper q₁ R₀ (z₁, ζ₁, a₁) - canonicalPrimitive L upper q₂ R₀ (z₂, ζ₁, a₂) =
      canonicalPrimitive L upper q₁ R₀ (z₁, ζ₂, a₁) - canonicalPrimitive L upper q₂ R₀ (z₂, ζ₂, a₂) :=
    const_of_zero_deriv_on_convex
      (right_half_convex L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt
        (max q₁ q₂) R₀ upper)
      hderiv ⟨hζ₁, hre₁'⟩ ⟨hζ₂, hre₂'⟩
  dsimp only [slowPrimitivePart]
  rw [← hδ]
  linear_combination key

end Hilbert16.AdditiveA

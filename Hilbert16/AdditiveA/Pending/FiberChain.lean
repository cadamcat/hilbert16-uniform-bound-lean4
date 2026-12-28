import Hilbert16.AdditiveA.LateralParts
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # Monotone chains away from a vertex, outside its vertex disk -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private def lateralSideSign (upper : Bool) : ℝ := if upper then 1 else -1

private lemma lateral_side_eq (upper : Bool) (z : ℂ) :
    (if upper then z.im else -z.im) = lateralSideSign upper * z.im := by
  cases upper <;> simp [lateralSideSign]

private lemma lateral_affine_re (z z' : ℂ) (t : ℝ) :
    (z + (t : ℂ) * (z' - z)).re = z.re + t * (z'.re - z.re) := by
  simp [Complex.add_re, Complex.sub_re, Complex.mul_re]

private lemma lateral_affine_im (z z' : ℂ) (t : ℝ) :
    (z + (t : ℂ) * (z' - z)).im = z.im + t * (z'.im - z.im) := by
  simp [Complex.add_im, Complex.sub_im, Complex.mul_im]

private lemma lateral_domain_of_polygon (G : AdditiveLateralGeometry)
    (upper : Bool) (q R : ℝ) (z : ℂ)
    (hz : z ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) :
    z ∈ G.domain upper q R := by
  simp only [AdditiveLateralGeometry.domain, additiveExtendedPolygon, Set.mem_union]
  exact Or.inl (Or.inl hz)

private lemma lateral_weighted_gt {a b c t : ℝ} (ha : c < a) (hb : c < b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : c < (1 - t) * a + t * b := by
  by_cases ht : t = 0
  · simpa [ht] using ha
  · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have hA : 0 ≤ (1 - t) * (a - c) :=
      mul_nonneg (by linarith [ht1]) (le_of_lt (by linarith [ha]))
    have hB : 0 < t * (b - c) := mul_pos htp (by linarith [hb])
    have hsum : 0 < (1 - t) * (a - c) + t * (b - c) := add_pos_of_nonneg_of_pos hA hB
    have hidentity : (1 - t) * a + t * b - c =
        (1 - t) * (a - c) + t * (b - c) := by ring
    linarith

private lemma lateral_mul_eq_abs_of_nonneg {e x : ℝ}
    (he : e = -1 ∨ e = 1) (h : 0 ≤ e * x) : e * x = |x| := by
  rcases he with he | he
  · rw [he] at h ⊢
    have hx : x ≤ 0 := by linarith
    rw [abs_of_nonpos hx]
    ring
  · rw [he] at h ⊢
    have hx : 0 ≤ x := by simpa using h
    rw [abs_of_nonneg hx]
    ring

private lemma lateral_neg_mul_eq_abs_of_neg {e x : ℝ}
    (he : e = -1 ∨ e = 1) (h : e * x < 0) : -e * x = |x| := by
  rcases he with he | he
  · rw [he] at h ⊢
    have hx : 0 < x := by linarith
    rw [abs_of_nonneg (le_of_lt hx)]
    ring
  · rw [he] at h ⊢
    have hx : x < 0 := by linarith
    rw [abs_of_nonpos (le_of_lt hx)]
    ring

private lemma lateral_eps_sq {e : ℝ} (he : e = -1 ∨ e = 1) : e * e = 1 := by
  rcases he with he | he <;> simp [he]

private lemma lateral_eps_abs {e : ℝ} (he : e = -1 ∨ e = 1) : |e| = 1 := by
  rcases he with he | he <;> simp [he]

private lemma lateral_polygon_of_inequalities (factor slope obstacle tilt q R : ℝ)
    (upper : Bool) (z : ℂ) (hlo : -factor * R < z.re) (hhi : z.re < factor * R)
    (hdiamond : |z.im| < slope * (factor * R - |z.re|))
    (hwedge : obstacle * q - tilt * |z.re| < (if upper then z.im else -z.im)) :
    z ∈ additivePolygon factor slope obstacle tilt q R upper := by
  change -factor * R < z.re ∧ z.re < factor * R ∧
    |z.im| < slope * (factor * R - |z.re|) ∧
    obstacle * q - tilt * |z.re| < (if upper then z.im else -z.im)
  exact ⟨hlo, hhi, hdiamond, hwedge⟩

private lemma lateral_vertex_mem_domain (G : AdditiveLateralGeometry)
    (upper : Bool) (q R ε : ℝ) (hε : ε = -1 ∨ ε = 1) :
    ((ε * (G.factor * R) : ℝ) : ℂ) ∈ G.domain upper q R := by
  simp only [AdditiveLateralGeometry.domain, additiveExtendedPolygon, Set.mem_union]
  rcases hε with hε | hε
  · left
    right
    have hcenter : ((ε * (G.factor * R) : ℝ) : ℂ) = (-(G.factor * R : ℝ) : ℂ) := by
      simp [hε]
    rw [hcenter]
    exact Metric.mem_ball_self G.vertexRadius_positive
  · right
    have hcenter : ((ε * (G.factor * R) : ℝ) : ℂ) = ((G.factor * R : ℝ) : ℂ) := by
      simp [hε]
    rw [hcenter]
    exact Metric.mem_ball_self G.vertexRadius_positive

private lemma lateral_domain_of_left_ball (G : AdditiveLateralGeometry)
    (upper : Bool) (q R : ℝ) (z : ℂ)
    (hz : z ∈ Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius) :
    z ∈ G.domain upper q R := by
  simp only [AdditiveLateralGeometry.domain, additiveExtendedPolygon, Set.mem_union]
  exact Or.inl (Or.inr hz)

private lemma lateral_domain_of_right_ball (G : AdditiveLateralGeometry)
    (upper : Bool) (q R : ℝ) (z : ℂ)
    (hz : z ∈ Metric.ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius) :
    z ∈ G.domain upper q R := by
  simp only [AdditiveLateralGeometry.domain, additiveExtendedPolygon, Set.mem_union]
  exact Or.inr hz

private lemma lateral_first_leg_to_axis (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) (ε : ℝ)
    (hε : ε = -1 ∨ ε = 1) (z : ℂ) (hzre : z.re = 0)
    (hzside : q / 128 < (if upper then z.im else -z.im))
    (hzdiamond : |z.im| < 27 * R) :
    (∀ τ ∈ Icc (0 : ℝ) 1,
      ((ε * (G.factor * R) : ℝ) : ℂ) + (τ : ℂ) *
        (z - ((ε * (G.factor * R) : ℝ) : ℂ)) ∈ G.domain upper q R) ∧
      ε * (z - ((ε * (G.factor * R) : ℝ) : ℂ)).re ≤ 0 ∧
      ‖z - ((ε * (G.factor * R) : ℝ) : ℂ)‖ ≤
        4 * |(z - ((ε * (G.factor * R) : ℝ) : ℂ)).re| := by
  rcases hG with ⟨hfactor, hslope, htilt, hobstacle, hradius, hpadding⟩
  have hqpos : 0 < q := by linarith [hq, G.threshold_large]
  have hRpos : 0 < R := by linarith
  have hqside : q / 128 < 9 * R / 16 := by nlinarith
  have hs : lateralSideSign upper = 1 ∨ lateralSideSign upper = -1 := by
    cases upper <;> simp [lateralSideSign]
  have hsSq : lateralSideSign upper * lateralSideSign upper = 1 := by
    rcases hs with hs | hs <;> simp [hs]
  have hsAbs : |lateralSideSign upper| = 1 := by
    rcases hs with hs | hs <;> simp [hs]
  have hεAbs := lateral_eps_abs hε
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  have hvre : v.re = ε * (9 * R) := by simp [v, hfactor]
  have hvim : v.im = 0 := by simp [v]
  have hvdom : v ∈ G.domain upper q R := by
    simpa [v] using lateral_vertex_mem_domain G upper q R ε hε
  have hsidez : lateralSideSign upper * z.im =
      (if upper then z.im else -z.im) := (lateral_side_eq upper z).symm
  have hqgap : 0 < 9 * R / 16 - q / 128 := by linarith [hqside]
  have hzgap : 0 < (if upper then z.im else -z.im) - q / 128 := by linarith [hzside]
  have hdir : ε * (z - v).re ≤ 0 := by
    rw [Complex.sub_re, hzre, hvre]
    have hepssq := lateral_eps_sq hε
    nlinarith [hRpos]
  have hdeltaRe : |(z - v).re| = 9 * R := by
    rw [Complex.sub_re, hvre, hzre]
    rw [show 0 - ε * (9 * R) = -ε * (9 * R) by ring]
    rw [abs_mul, abs_neg, lateral_eps_abs hε, one_mul,
      abs_of_nonneg (by positivity)]
  have hnorm : ‖z - v‖ ≤ 4 * |(z - v).re| := by
    have hnorm' := Complex.norm_le_abs_re_add_abs_im (z - v)
    have himabs : |(z - v).im| = |z.im| := by simp [Complex.sub_im, hvim]
    calc
      ‖z - v‖ ≤ |(z - v).re| + |(z - v).im| := hnorm'
      _ = 9 * R + |z.im| := by rw [hdeltaRe, himabs]
      _ ≤ 4 * |(z - v).re| := by nlinarith [hzdiamond, hdeltaRe]
  refine ⟨?_, hdir, hnorm⟩
  intro τ hτ
  by_cases hτzero : τ = 0
  · subst τ
    simpa [v] using hvdom
  · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτzero)
    let γ := v + (τ : ℂ) * (z - v)
    have hγre : γ.re = ε * ((1 - τ) * (9 * R)) := by
      rw [lateral_affine_re, hvre, hzre]
      have hepssq := lateral_eps_sq hε
      simp [γ]
      ring_nf
    have hγim : γ.im = τ * z.im := by
      rw [lateral_affine_im, hvim]
      simp [γ]
    have hγabsre : |γ.re| = (1 - τ) * (9 * R) := by
      have hu : 0 ≤ (1 - τ) * (9 * R) :=
        mul_nonneg (by linarith [hτ.2]) (by linarith [hRpos])
      rw [hγre, abs_mul, hεAbs, one_mul, abs_of_nonneg hu]
    have hγabsim : |γ.im| = τ * |z.im| := by
      rw [hγim, abs_mul, abs_of_nonneg hτ.1]
    have hγrelt : |γ.re| < 9 * R := by
      rw [hγabsre]
      have hcoef : 1 - τ < 1 := by linarith [hτpos]
      have hmul := mul_lt_mul_of_pos_right hcoef (by linarith [hRpos] : 0 < 9 * R)
      nlinarith
    have hγdiamond : |γ.im| < 3 * (9 * R - |γ.re|) := by
      rw [hγabsim, hγabsre]
      have hmul := mul_lt_mul_of_pos_left hzdiamond hτpos
      nlinarith [hzdiamond, hτ.1, hτ.2]
    have hγside : lateralSideSign upper * γ.im =
        τ * (if upper then z.im else -z.im) := by
      calc
        lateralSideSign upper * γ.im = lateralSideSign upper * (τ * z.im) := by rw [hγim]
        _ = τ * (lateralSideSign upper * z.im) := by ring
        _ = τ * (if upper then z.im else -z.im) := by rw [hsidez]
    have hγside' : (if upper then γ.im else -γ.im) =
        τ * (if upper then z.im else -z.im) := by
      cases upper <;> simp [hγim]
    have hγwedge : (1 / 128 : ℝ) * q - (1 / 16 : ℝ) * |γ.re| <
        (if upper then γ.im else -γ.im) := by
      rw [hγside', hγabsre]
      have hmix := lateral_weighted_gt hqside hzside hτ.1 hτ.2
      nlinarith [hmix]
    have hγpoly : γ ∈ additivePolygon 9 3 (1 / 128) (1 / 16) q R upper :=
      lateral_polygon_of_inequalities 9 3 (1 / 128) (1 / 16) q R upper γ
        (by have := abs_lt.mp hγrelt; linarith)
        (by have := abs_lt.mp hγrelt; linarith)
        hγdiamond hγwedge
    have hγG : γ ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
      simpa [hfactor, hslope, hobstacle, htilt] using hγpoly
    have hγdom := lateral_domain_of_polygon G upper q R γ hγG
    simpa [γ, v] using hγdom

private lemma lateral_same_side_first_leg (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (upper : Bool) (q R : ℝ)
    (hq : G.threshold < q) (hR : 4 * q < R) (ε : ℝ)
    (hε : ε = -1 ∨ ε = 1) (w : ℂ)
    (hw : w ∈ additivePolygon 9 3 (1 / 128) (1 / 16) q R upper)
    (hor : 0 ≤ ε * w.re) :
    (∀ τ ∈ Icc (0 : ℝ) 1,
      ((ε * (G.factor * R) : ℝ) : ℂ) + (τ : ℂ) *
        (w - ((ε * (G.factor * R) : ℝ) : ℂ)) ∈ G.domain upper q R) ∧
      ε * (w - ((ε * (G.factor * R) : ℝ) : ℂ)).re ≤ 0 ∧
      ‖w - ((ε * (G.factor * R) : ℝ) : ℂ)‖ ≤
        4 * |(w - ((ε * (G.factor * R) : ℝ) : ℂ)).re| := by
  rcases hG with ⟨hfactor, hslope, htilt, hobstacle, hradius, hpadding⟩
  rcases hw with ⟨hwlo, hwhi, hwdiamond, hwwedge⟩
  have hqpos : 0 < q := by linarith [hq, G.threshold_large]
  have hRpos : 0 < R := by linarith
  have hqside : q / 128 < 9 * R / 16 := by nlinarith
  have hs : lateralSideSign upper = 1 ∨ lateralSideSign upper = -1 := by
    cases upper <;> simp [lateralSideSign]
  have hsAbs : |lateralSideSign upper| = 1 := by
    rcases hs with hs | hs <;> simp [hs]
  have hεsq := lateral_eps_sq hε
  have hεabs := lateral_eps_abs hε
  have habsw : |w.re| < 9 * R := by
    rw [abs_lt]
    constructor <;> nlinarith [hwlo, hwhi]
  have horient : ε * w.re = |w.re| := lateral_mul_eq_abs_of_nonneg hε hor
  have hwre : w.re = ε * |w.re| := by
    calc
      w.re = (ε * ε) * w.re := by rw [hεsq]; ring
      _ = ε * (ε * w.re) := by ring
      _ = ε * |w.re| := by rw [horient]
  have hsidew : q / 128 < (if upper then w.im else -w.im) + |w.re| / 16 := by
    norm_num at hwwedge ⊢
    linarith
  have hmul : ε * (w.re - ε * (9 * R)) = |w.re| - 9 * R := by
    calc
      ε * (w.re - ε * (9 * R)) = ε * w.re - (ε * ε) * (9 * R) := by ring
      _ = |w.re| - 1 * (9 * R) := by rw [horient, hεsq]
      _ = |w.re| - 9 * R := by ring
  have hdeltaRe : |(w - ((ε * (G.factor * R) : ℝ) : ℂ)).re| =
      9 * R - |w.re| := by
    rw [Complex.sub_re]
    simp only [Complex.ofReal_re, hfactor]
    have hmulabs : |ε * (w.re - ε * (9 * R))| =
        |w.re - ε * (9 * R)| := by rw [abs_mul, hεabs, one_mul]
    rw [← hmulabs, hmul, abs_of_nonpos (by linarith [habsw])]
    ring
  have hdir : ε * (w - ((ε * (G.factor * R) : ℝ) : ℂ)).re ≤ 0 := by
    rw [Complex.sub_re]
    simp only [Complex.ofReal_re, hfactor]
    rw [hmul]
    linarith [habsw]
  have hnorm : ‖w - ((ε * (G.factor * R) : ℝ) : ℂ)‖ ≤
      4 * |(w - ((ε * (G.factor * R) : ℝ) : ℂ)).re| := by
    have hnorm' := Complex.norm_le_abs_re_add_abs_im
      (w - ((ε * (G.factor * R) : ℝ) : ℂ))
    have himabs : |(w - ((ε * (G.factor * R) : ℝ) : ℂ)).im| = |w.im| := by
      simp [Complex.sub_im]
    calc
      ‖w - ((ε * (G.factor * R) : ℝ) : ℂ)‖ ≤
          |(w - ((ε * (G.factor * R) : ℝ) : ℂ)).re| +
            |(w - ((ε * (G.factor * R) : ℝ) : ℂ)).im| := hnorm'
      _ = 9 * R - |w.re| + |w.im| := by rw [hdeltaRe, himabs]
      _ ≤ 4 * (9 * R - |w.re|) := by nlinarith [hwdiamond]
      _ = 4 * |(w - ((ε * (G.factor * R) : ℝ) : ℂ)).re| := by rw [hdeltaRe]
  refine ⟨?_, hdir, hnorm⟩
  intro τ hτ
  by_cases hτzero : τ = 0
  · subst τ
    simpa using lateral_vertex_mem_domain G upper q R ε hε
  · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτzero)
    let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
    let γ := v + (τ : ℂ) * (w - v)
    have hvre : v.re = ε * (9 * R) := by simp [v, hfactor]
    have hvim : v.im = 0 := by simp [v]
    have hγre : γ.re = ε * ((1 - τ) * (9 * R) + τ * |w.re|) := by
      calc
        γ.re = v.re + τ * (w.re - v.re) := by
          simpa [γ] using lateral_affine_re v w τ
        _ = ε * ((1 - τ) * (9 * R) + τ * |w.re|) := by
          have htr : τ * w.re = τ * (ε * |w.re|) :=
            congrArg (fun x : ℝ => τ * x) hwre
          rw [hvre]
          ring_nf
          nlinarith [htr]
    have hγim : γ.im = τ * w.im := by
      rw [lateral_affine_im, hvim]
      simp [γ]
    have hu_nonneg : 0 ≤ (1 - τ) * (9 * R) + τ * |w.re| := by
      have hcoef : 0 ≤ 1 - τ := by linarith [hτ.2]
      exact add_nonneg (mul_nonneg hcoef (by linarith [hRpos]))
        (mul_nonneg hτ.1 (abs_nonneg _))
    have hγabsre : |γ.re| = (1 - τ) * (9 * R) + τ * |w.re| := by
      rw [hγre, abs_mul, hεabs, one_mul, abs_of_nonneg hu_nonneg]
    have hγabsim : |γ.im| = τ * |w.im| := by
      rw [hγim, abs_mul, abs_of_nonneg hτ.1]
    have hγrelt : |γ.re| < 9 * R := by
      rw [hγabsre]
      have hgap : 0 < τ * (9 * R - |w.re|) := mul_pos hτpos (by linarith [habsw])
      nlinarith
    have hγdiamond : |γ.im| < 3 * (9 * R - |γ.re|) := by
      rw [hγabsim, hγabsre]
      have hmul := mul_lt_mul_of_pos_left hwdiamond hτpos
      have hident : 3 * (9 * R - ((1 - τ) * (9 * R) + τ * |w.re|)) =
          τ * (3 * (9 * R - |w.re|)) := by ring
      rw [hident]
      exact hmul
    have hγside : (if upper then γ.im else -γ.im) = τ * (if upper then w.im else -w.im) := by
      cases upper <;> simp [hγim]
    have hγwedge : (1 / 128 : ℝ) * q - (1 / 16 : ℝ) * |γ.re| <
        (if upper then γ.im else -γ.im) := by
      rw [hγside, hγabsre]
      have hmix := lateral_weighted_gt hqside hsidew hτ.1 hτ.2
      have hident : (1 - τ) * (9 * R / 16) +
          τ * ((if upper then w.im else -w.im) + |w.re| / 16) =
          (1 / 16 : ℝ) * ((1 - τ) * (9 * R) + τ * |w.re|) +
            τ * (if upper then w.im else -w.im) := by ring
      rw [hident] at hmix
      have hmix' : q / 128 < (1 / 16 : ℝ) *
          ((1 - τ) * (9 * R) + τ * |w.re|) +
            τ * (if upper then w.im else -w.im) := hmix
      linarith [hmix']
    have hγpoly : γ ∈ additivePolygon 9 3 (1 / 128) (1 / 16) q R upper :=
      lateral_polygon_of_inequalities 9 3 (1 / 128) (1 / 16) q R upper γ
        (by have := abs_lt.mp hγrelt; linarith)
        (by have := abs_lt.mp hγrelt; linarith)
        hγdiamond hγwedge
    have hγG : γ ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
      simpa [hfactor, hslope, hobstacle, htilt] using hγpoly
    have hγdom := lateral_domain_of_polygon G upper q R γ hγG
    simpa [γ, v] using hγdom

/- Proof sketch. Same construction as `lateral_monotone_chain` (Pending/LateralChain.lean),
with standard constants (factor 9, slope 3, obstacle 1/128, tilt 1/16, vertex radius 1/16),
`v = ε 9R`, `s = if upper then 1 else -1`. Since `w` is outside the ball about `v`, it lies in
the polygon or in the far ball about `-ε 9R`.
(c) polygon, `0 ≤ ε re w`: `p = ![v, w, w, w]`; the segment from `v` lies in the polygon for
`τ > 0` (`|re γ| = 9R (1-τ) + τ |re w|`, `|im γ| = τ |im w| < 3 (9R - |re γ|)`,
`s im γ - (q/128 - |re γ|/16) ≥ (1-τ) (9R/16 - q/128) > 0`); `‖w - v‖ < 4 (9R - |re w|)`.
(d) polygon, `ε re w < 0`: `p = ![v, B, w, w]`, `B = s (s im w + |re w|/16) I`; the first leg has
`|im| ≤ 27R` over a real run `9R`, the second has slope `1/16`; containment as in
`lateral_monotone_chain`.
(e) far ball, not in the polygon: `p° = -ε (9R - 1/16)` (a real point of the polygon),
`p = ![v, B°, p°, w]` with `B° = s (9R - 1/16)/16 · I`. The last leg lies in the far ball for
`τ > 0`: `γ - (-ε 9R) = (1-τ) (p° + ε 9R) + τ (w + ε 9R)` has norm `< (1-τ)/16 + τ/16`. Outside
the wedge `|im ζ| ≥ 3 · (ε re ζ)`-type bound gives `-ε re (w - p°) ≥ 1/16 - 1/48`, and
`‖w - p°‖ ≤ |re| + 1/16 ≤ 4 |re|`. Zero legs satisfy both conditions trivially. -/
/-- Every point of a standard extended polygon outside the vertex disk about
`ε · factor · R` is reached from that vertex by three legs inside the polygon, each
moving away from the vertex with slope at most `√15`.
Source: `06-additive.tex:206–245`. -/
theorem lateral_fiber_chain (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) (ε : ℝ)
    (hε : ε = -1 ∨ ε = 1) (w : ℂ) (hw : w ∈ G.domain upper q R)
    (hfar : 1 / 16 ≤ ‖w - ((ε * (G.factor * R) : ℝ) : ℂ)‖) :
    ∃ p : Fin 4 → ℂ, p 0 = ((ε * (G.factor * R) : ℝ) : ℂ) ∧ p 3 = w ∧
      ∀ k : Fin 3, (∀ τ ∈ Icc (0 : ℝ) 1,
        p k.castSucc + (τ : ℂ) * (p k.succ - p k.castSucc) ∈ G.domain upper q R) ∧
        ε * (p k.succ - p k.castSucc).re ≤ 0 ∧
        ‖p k.succ - p k.castSucc‖ ≤ 4 * |(p k.succ - p k.castSucc).re| := by
  have hGorig := hG
  rcases hG with ⟨hfactor, hslope, htilt, hobstacle, hradius, hpadding⟩
  have hqpos : 0 < q := by linarith [hq, G.threshold_large]
  have hRpos : 0 < R := by linarith
  have hqside : q / 128 < 9 * R / 16 := by nlinarith
  have hεsq := lateral_eps_sq hε
  have hεabs := lateral_eps_abs hε
  have hs : lateralSideSign upper = 1 ∨ lateralSideSign upper = -1 := by
    cases upper <;> simp [lateralSideSign]
  have hsSq : lateralSideSign upper * lateralSideSign upper = 1 := by
    rcases hs with hs | hs <;> simp [hs]
  have hsAbs : |lateralSideSign upper| = 1 := by
    rcases hs with hs | hs <;> simp [hs]
  let v : ℂ := ((ε * (G.factor * R) : ℝ) : ℂ)
  have hvdom : v ∈ G.domain upper q R := by
    simpa [v] using lateral_vertex_mem_domain G upper q R ε hε
  have hwdomain := hw
  change w ∈ additiveExtendedPolygon G.factor G.slope G.obstacle G.tilt
    G.vertexRadius q R upper at hwdomain
  have hwext : w ∈ additiveExtendedPolygon 9 3 (1 / 128) (1 / 16) (1 / 16) q R upper := by
    simpa [hfactor, hslope, hobstacle, htilt, hradius] using hwdomain
  have hwunion : (w ∈ additivePolygon 9 3 (1 / 128) (1 / 16) q R upper ∨
      w ∈ Metric.ball (-(9 * R : ℝ) : ℂ) (1 / 16)) ∨
      w ∈ Metric.ball ((9 * R : ℝ) : ℂ) (1 / 16) := by
    simpa [additiveExtendedPolygon] using hwext
  by_cases hpoly : w ∈ additivePolygon 9 3 (1 / 128) (1 / 16) q R upper
  · rcases hpoly with ⟨hwlo, hwhi, hwdiamond, hwwedge⟩
    by_cases hor : 0 ≤ ε * w.re
    · have hfirst := lateral_same_side_first_leg G hGorig upper q R hq hR ε hε w
        (by exact ⟨hwlo, hwhi, hwdiamond, hwwedge⟩) hor
      let p : Fin 4 → ℂ := ![v, w, w, w]
      refine ⟨p, ?_, ?_, ?_⟩
      · simp [p, v]
      · simp [p]
      · intro k
        fin_cases k
        · simpa [p, v] using hfirst
        · constructor
          · intro τ hτ
            simpa [p] using hw
          · constructor <;> simp [p]
        · constructor
          · intro τ hτ
            simpa [p] using hw
          · constructor <;> simp [p]
    · have hnegative : ε * w.re < 0 := lt_of_not_ge hor
      let s : ℝ := lateralSideSign upper
      let b : ℝ := s * w.im + |w.re| / 16
      let B : ℂ := ((s * b : ℝ) : ℂ) * Complex.I
      have hsidew : q / 128 < (if upper then w.im else -w.im) + |w.re| / 16 := by
        norm_num at hwwedge ⊢
        linarith
      have hbgt : q / 128 < b := by
        have hsidew' := hsidew
        rw [lateral_side_eq upper w] at hsidew'
        simpa [b, s] using hsidew'
      have hbpos : 0 < b := lt_trans (by positivity) hbgt
      have hsy : s * w.im ≤ |w.im| := by
        dsimp [s]
        cases upper <;> simp [lateralSideSign] <;>
          first | exact le_abs_self _ | exact neg_le_abs _
      have hblt : b < 27 * R := by
        dsimp [b]
        nlinarith [hwdiamond, hsy, abs_nonneg w.re]
      have hBre : B.re = 0 := by simp [B]
      have hBim : B.im = s * b := by simp [B]
      have hBside : s * B.im = b := by
        rw [hBim]
        dsimp [s]
        calc
          lateralSideSign upper * (lateralSideSign upper * b) =
              (lateralSideSign upper * lateralSideSign upper) * b := by ring
          _ = b := by rw [hsSq]; ring
      have hBabs : |B.im| = b := by
        rw [hBim, abs_mul]
        dsimp [s]
        rw [hsAbs, one_mul, abs_of_pos hbpos]
      have hBsideWedge : q / 128 < (if upper then B.im else -B.im) := by
        rw [lateral_side_eq upper B, hBside]
        exact hbgt
      have hBpoly : B ∈ additivePolygon 9 3 (1 / 128) (1 / 16) q R upper :=
        lateral_polygon_of_inequalities 9 3 (1 / 128) (1 / 16) q R upper B
          (by rw [hBre]; linarith [hRpos])
          (by rw [hBre]; linarith [hRpos])
          (by rw [hBabs, hBre]; norm_num; linarith [hblt])
          (by rw [hBre]; norm_num; linarith [hBsideWedge])
      have hBdom : B ∈ G.domain upper q R := by
        apply lateral_domain_of_polygon G upper q R B
        simpa [hfactor, hslope, hobstacle, htilt] using hBpoly
      have hfirst := lateral_first_leg_to_axis G hGorig upper q R hq hR ε hε B hBre
        hBsideWedge (by rw [hBabs]; linarith [hblt])
      have hWmeasure : |w.im| + 3 * |w.re| < 27 * R := by
        nlinarith [hwdiamond]
      have hBvalue : |B.im| < 27 * R := by rw [hBabs]; exact hblt
      let p : Fin 4 → ℂ := ![v, B, w, w]
      refine ⟨p, ?_, ?_, ?_⟩
      · simp [p, v]
      · simp [p]
      · intro k
        fin_cases k
        · simpa [p, v] using hfirst
        · have hsecond :
              (∀ τ ∈ Icc (0 : ℝ) 1, B + (τ : ℂ) * (w - B) ∈ G.domain upper q R) ∧
              ε * (w - B).re ≤ 0 ∧ ‖w - B‖ ≤ 4 * |(w - B).re| := by
            refine ⟨?_, ?_, ?_⟩
            · intro τ hτ
              let γ := B + (τ : ℂ) * (w - B)
              have hγre : γ.re = τ * w.re := by
                calc
                  γ.re = B.re + τ * (w.re - B.re) := by
                    simpa [γ] using lateral_affine_re B w τ
                  _ = τ * w.re := by rw [hBre]; ring
              have hγim : γ.im = (1 - τ) * B.im + τ * w.im := by
                calc
                  γ.im = B.im + τ * (w.im - B.im) := by
                    simpa [γ] using lateral_affine_im B w τ
                  _ = (1 - τ) * B.im + τ * w.im := by ring
              have hγabsre : |γ.re| = τ * |w.re| := by
                rw [hγre, abs_mul, abs_of_nonneg hτ.1]
              have habsw : |w.re| < 9 * R := by
                rw [abs_lt]
                constructor <;> nlinarith only [hwlo, hwhi]
              have hγreal : |γ.re| < 9 * R := by
                rw [hγabsre]
                by_cases hτzero : τ = 0
                · simp [hτzero]
                  exact hRpos
                · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτzero)
                  have hmul := mul_lt_mul_of_pos_left habsw hτpos
                  have hmul' : τ * (9 * R) ≤ 9 * R := by
                    nlinarith only [hτ.2, hRpos]
                  exact lt_of_lt_of_le hmul hmul'
              have hγim_aff : γ.im = (1 - τ) * B.im + τ * w.im := hγim
              have hγim_abs : |γ.im| ≤ (1 - τ) * |B.im| + τ * |w.im| := by
                rw [hγim_aff]
                calc
                  |(1 - τ) * B.im + τ * w.im| ≤
                      |(1 - τ) * B.im| + |τ * w.im| := abs_add_le _ _
                  _ = (1 - τ) * |B.im| + τ * |w.im| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hτ.2]),
                      abs_of_nonneg hτ.1]
              have hcomb : (1 - τ) * |B.im| + τ * (|w.im| + 3 * |w.re|) <
                  27 * R := by
                by_cases hτone : τ = 1
                · simpa [hτone] using hWmeasure
                · have hτlt : τ < 1 := lt_of_le_of_ne hτ.2 hτone
                  have hcoef : 0 < 1 - τ := by linarith
                  have hleft := mul_lt_mul_of_pos_left hBvalue hcoef
                  have hright := mul_le_mul_of_nonneg_left
                    (le_of_lt hWmeasure) hτ.1
                  have hsum : (1 - τ) * (27 * R) + τ * (27 * R) = 27 * R := by ring
                  linarith only [hleft, hright, hsum]
              have hmeasure : |γ.im| + 3 * |γ.re| < 27 * R := by
                rw [hγabsre]
                calc
                  |γ.im| + 3 * (τ * |w.re|) ≤
                      (1 - τ) * |B.im| + τ * |w.im| + 3 * (τ * |w.re|) := by
                    nlinarith only [hγim_abs]
                  _ = (1 - τ) * |B.im| + τ * (|w.im| + 3 * |w.re|) := by ring
                  _ < 27 * R := hcomb
              have hγdiamond : |γ.im| < 3 * (9 * R - |γ.re|) := by
                nlinarith only [hmeasure]
              have hγside : s * γ.im = (1 - τ) * b + τ * (s * w.im) := by
                rw [hγim]
                calc
                  s * ((1 - τ) * B.im + τ * w.im) =
                      (1 - τ) * (s * B.im) + τ * (s * w.im) := by ring
                  _ = (1 - τ) * b + τ * (s * w.im) := by rw [hBside]
              have hγsideplus : s * γ.im + |γ.re| / 16 = b := by
                rw [hγside, hγabsre]
                dsimp [b, s]
                ring
              have hγwedge : (1 / 128 : ℝ) * q - (1 / 16 : ℝ) * |γ.re| <
                  (if upper then γ.im else -γ.im) := by
                rw [lateral_side_eq upper γ]
                norm_num
                nlinarith only [hγsideplus, hbgt]
              have hγpoly : γ ∈ additivePolygon 9 3 (1 / 128) (1 / 16) q R upper :=
                lateral_polygon_of_inequalities 9 3 (1 / 128) (1 / 16) q R upper γ
                  (by nlinarith only [(abs_lt.mp hγreal).1])
                  (by nlinarith only [(abs_lt.mp hγreal).2])
                  hγdiamond hγwedge
              have hγG : γ ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
                simpa [hfactor, hslope, hobstacle, htilt] using hγpoly
              exact lateral_domain_of_polygon G upper q R γ hγG
            · simpa [Complex.sub_re, hBre] using (le_of_lt hnegative)
            · have hBim' : B.im = w.im + s * |w.re| / 16 := by
                rw [hBim]
                dsimp [b, s]
                calc
                  lateralSideSign upper *
                      (lateralSideSign upper * w.im + |w.re| / 16) =
                    (lateralSideSign upper * lateralSideSign upper) * w.im +
                      lateralSideSign upper * |w.re| / 16 := by ring
                  _ = w.im + lateralSideSign upper * |w.re| / 16 := by
                    rw [hsSq]
                    ring
              have hdeltaim : (w - B).im = -s * |w.re| / 16 := by
                rw [Complex.sub_im, hBim']
                ring
              have hdeltaabsim : |(w - B).im| = |w.re| / 16 := by
                rw [hdeltaim]
                have hrewrite : -s * |w.re| / 16 = (-s) * (|w.re| / 16) := by ring
                rw [hrewrite, abs_mul, abs_neg, hsAbs, one_mul,
                  abs_of_nonneg (by positivity)]
              have hdeltaabsre : |(w - B).re| = |w.re| := by
                simp [Complex.sub_re, hBre]
              have hn := Complex.norm_le_abs_re_add_abs_im (w - B)
              calc
                ‖w - B‖ ≤ |(w - B).re| + |(w - B).im| := hn
                _ = |w.re| + |w.re| / 16 := by rw [hdeltaabsre, hdeltaabsim]
                _ ≤ 4 * |(w - B).re| := by
                  rw [hdeltaabsre]
                  nlinarith only [abs_nonneg w.re]
          · simpa [p] using hsecond
        · constructor
          · intro τ hτ
            simpa [p] using hw
          · constructor <;> simp [p]
  · have hballs : w ∈ Metric.ball (-(9 * R : ℝ) : ℂ) (1 / 16) ∨
        w ∈ Metric.ball ((9 * R : ℝ) : ℂ) (1 / 16) := by
      rcases hwunion with hleft | hright
      · rcases hleft with hp | hball
        · exact False.elim (hpoly hp)
        · exact Or.inl hball
      · exact Or.inr hright
    have hnotnear : ¬ w ∈ Metric.ball ((ε * (9 * R) : ℝ) : ℂ) (1 / 16) := by
      intro hball
      have hdist := Metric.mem_ball.mp hball
      have hnorm : ‖w - ((ε * (9 * R) : ℝ) : ℂ)‖ < 1 / 16 := by
        simpa [dist_eq_norm] using hdist
      have hfar' : 1 / 16 ≤ ‖w - ((ε * (9 * R) : ℝ) : ℂ)‖ := by
        simpa [hfactor] using hfar
      exact (not_lt_of_ge hfar') hnorm
    have hfarball : w ∈ Metric.ball ((-ε * (9 * R) : ℝ) : ℂ) (1 / 16) := by
      rcases hε with he | he
      · rcases hballs with hleft | hright
        · exact False.elim (hnotnear (by simpa [he] using hleft))
        · simpa [he] using hright
      · rcases hballs with hleft | hright
        · simpa [he] using hleft
        · exact False.elim (hnotnear (by simpa [he] using hright))
    have hfarNorm : ‖w - ((-ε * (9 * R) : ℝ) : ℂ)‖ < 1 / 16 := by
      have hdist := Metric.mem_ball.mp hfarball
      simpa [dist_eq_norm] using hdist
    have hqgt1 : 1 < q := lt_trans G.threshold_large hq
    let x : ℝ := ε * (w.re + ε * (9 * R))
    have hxexpand : x = ε * w.re + 9 * R := by
      dsimp [x]
      calc
        ε * (w.re + ε * (9 * R)) = ε * w.re + (ε * ε) * (9 * R) := by ring
        _ = ε * w.re + 9 * R := by rw [hεsq]; ring
    have hxcoord : w.re = -ε * (9 * R - x) := by
      rw [hxexpand]
      calc
        w.re = (ε * ε) * w.re := by rw [hεsq]; ring
        _ = -ε * (9 * R - (ε * w.re + 9 * R)) := by ring
    let c : ℂ := ((-ε * (9 * R) : ℝ) : ℂ)
    have hxdiff : x = ε * (w - c).re := by
      dsimp [x, c]
      ring
    have hxbound : |x| ≤ ‖w - c‖ := by
      calc
        |x| = |ε * (w - c).re| := by rw [hxdiff]
        _ = |(w - c).re| := by rw [abs_mul, hεabs, one_mul]
        _ ≤ ‖w - c‖ := Complex.abs_re_le_norm _
    have hybound : |w.im| ≤ ‖w - c‖ := by
      have h := Complex.abs_im_le_norm (w - c)
      simpa [c, Complex.sub_im] using h
    have hxabs : |x| < 1 / 16 := lt_of_le_of_lt hxbound hfarNorm
    have hyabs : |w.im| < 1 / 16 := lt_of_le_of_lt hybound hfarNorm
    have hxlo : -(1 / 16 : ℝ) < x := (abs_lt.mp hxabs).1
    have hxhi : x < 1 / 16 := (abs_lt.mp hxabs).2
    have hlastImag : |w.im| ≤ 3 * (1 / 16 - x) := by
      by_cases hxneg : x < 0
      · nlinarith only [hyabs, hxneg]
      · have hxnonneg : 0 ≤ x := le_of_not_gt hxneg
        have hdiamondFail : 3 * x ≤ |w.im| := by
          by_contra hn
          have hdy : |w.im| < 3 * x := lt_of_not_ge hn
          have hxpos : 0 < x := by nlinarith only [hdy, abs_nonneg w.im]
          have hrealabs : |w.re| = 9 * R - x := by
            rw [hxcoord, abs_mul, abs_neg, hεabs, one_mul,
              abs_of_nonneg (by nlinarith only [hR, hqgt1, hxhi])]
          have hrealbound : |w.re| < 9 * R := by
            rw [hrealabs]
            linarith
          have hrealLo : -9 * R < w.re := by
            have ht := (abs_lt.mp hrealbound).1
            nlinarith only [ht]
          have hrealHi : w.re < 9 * R := by
            have ht := (abs_lt.mp hrealbound).2
            nlinarith only [ht]
          have hsideLo : -(1 / 16 : ℝ) < (if upper then w.im else -w.im) := by
            have ht := abs_lt.mp hyabs
            cases upper
            · have htmp : -(1 / 16 : ℝ) < -w.im := by linarith only [ht.2]
              simpa using htmp
            · exact ht.1
          have hwedgeLower : (1 / 128 : ℝ) * q -
              (1 / 16 : ℝ) * |w.re| < -(1 / 16 : ℝ) := by
            rw [hrealabs]
            nlinarith only [hR, hqgt1, hxhi]
          have hdiamond : |w.im| < 3 * (9 * R - |w.re|) := by
            simpa [hrealabs] using hdy
          have hmem : w ∈ additivePolygon 9 3 (1 / 128) (1 / 16) q R upper :=
            lateral_polygon_of_inequalities 9 3 (1 / 128) (1 / 16) q R upper w
              hrealLo hrealHi hdiamond (lt_trans hwedgeLower hsideLo)
          exact hpoly hmem
        have hxsmall : x < 1 / 48 := by nlinarith only [hdiamondFail, hyabs]
        nlinarith only [hyabs, hxsmall]
    let a : ℝ := 1 / 16
    let C : ℝ := 9 * R - a
    let s : ℝ := lateralSideSign upper
    let Bstar : ℂ := ((s * (C / 16) : ℝ) : ℂ) * Complex.I
    let pstar : ℂ := ((-ε * C : ℝ) : ℂ)
    have hapos : 0 < a := by norm_num [a]
    have hCpos : 0 < C := by dsimp [C, a]; nlinarith only [hR, hqgt1]
    have hClt : C < 9 * R := by dsimp [C]; linarith [hapos]
    have hqC : q / 128 < C / 16 := by
      dsimp [C, a]
      nlinarith only [hR, hqgt1]
    have hBstarRe : Bstar.re = 0 := by simp [Bstar]
    have hBstarIm : Bstar.im = s * (C / 16) := by simp [Bstar]
    have hBstarSide : s * Bstar.im = C / 16 := by
      rw [hBstarIm]
      dsimp [s]
      calc
        lateralSideSign upper * (lateralSideSign upper * (C / 16)) =
            (lateralSideSign upper * lateralSideSign upper) * (C / 16) := by ring
        _ = C / 16 := by rw [hsSq]; ring
    have hBstarAbs : |Bstar.im| = C / 16 := by
      rw [hBstarIm, abs_mul]
      dsimp [s]
      rw [hsAbs, one_mul, abs_of_pos (by positivity : 0 < C / 16)]
    have hBstarSideIff : q / 128 < (if upper then Bstar.im else -Bstar.im) := by
      rw [lateral_side_eq upper Bstar, hBstarSide]
      exact hqC
    have hBstarDiamond : |Bstar.im| < 27 * R := by
      rw [hBstarAbs]
      dsimp [C, a]
      nlinarith only [hR, hqgt1]
    have hfirst := lateral_first_leg_to_axis G hGorig upper q R hq hR ε hε
      Bstar hBstarRe hBstarSideIff hBstarDiamond
    have hpstarRe : pstar.re = -ε * C := by simp [pstar]
    have hpstarIm : pstar.im = 0 := by simp [pstar]
    have hpstarAbsRe : |pstar.re| = C := by
      rw [hpstarRe, abs_mul, abs_neg, hεabs, one_mul, abs_of_pos hCpos]
    have hpstarAbsBound : |pstar.re| < 9 * R := by rw [hpstarAbsRe]; exact hClt
    have hpstarWedge : (1 / 128 : ℝ) * q - (1 / 16 : ℝ) * |pstar.re| <
        (if upper then pstar.im else -pstar.im) := by
      rw [hpstarIm, hpstarAbsRe]
      have hgap : 0 < C / 16 - q / 128 := by linarith [hqC]
      norm_num
      nlinarith only [hgap]
    have hpstarPoly : pstar ∈ additivePolygon 9 3 (1 / 128) (1 / 16) q R upper :=
      lateral_polygon_of_inequalities 9 3 (1 / 128) (1 / 16) q R upper pstar
        (by nlinarith only [(abs_lt.mp hpstarAbsBound).1])
        (by nlinarith only [(abs_lt.mp hpstarAbsBound).2])
        (by rw [hpstarIm, hpstarAbsRe]; dsimp [C, a]; norm_num)
        hpstarWedge
    have hpstarDomain : pstar ∈ G.domain upper q R := by
      apply lateral_domain_of_polygon G upper q R pstar
      simpa [hfactor, hslope, hobstacle, htilt] using hpstarPoly
    have hsecond :
        (∀ τ ∈ Icc (0 : ℝ) 1, Bstar + (τ : ℂ) * (pstar - Bstar) ∈ G.domain upper q R) ∧
        ε * (pstar - Bstar).re ≤ 0 ∧
        ‖pstar - Bstar‖ ≤ 4 * |(pstar - Bstar).re| := by
      refine ⟨?_, ?_, ?_⟩
      · intro τ hτ
        let γ := Bstar + (τ : ℂ) * (pstar - Bstar)
        have hγre : γ.re = -ε * (τ * C) := by
          calc
            γ.re = Bstar.re + τ * (pstar.re - Bstar.re) := by
              simpa [γ] using lateral_affine_re Bstar pstar τ
            _ = -ε * (τ * C) := by rw [hBstarRe, hpstarRe]; ring
        have hγim : γ.im = (1 - τ) * Bstar.im := by
          calc
            γ.im = Bstar.im + τ * (pstar.im - Bstar.im) := by
              simpa [γ] using lateral_affine_im Bstar pstar τ
            _ = (1 - τ) * Bstar.im := by rw [hpstarIm]; ring
        have hγabsre : |γ.re| = τ * C := by
          rw [hγre, abs_mul, abs_neg, hεabs, one_mul,
            abs_of_nonneg (mul_nonneg hτ.1 (le_of_lt hCpos))]
        have hγabsim : |γ.im| = (1 - τ) * (C / 16) := by
          rw [hγim, abs_mul, abs_of_nonneg (by linarith [hτ.2]), hBstarAbs]
        have hγreal : |γ.re| < 9 * R := by
          rw [hγabsre]
          by_cases hτone : τ = 1
          · rw [hτone]
            simpa only [one_mul] using hClt
          · have hτlt : τ < 1 := lt_of_le_of_ne hτ.2 hτone
            have hmul : τ * C ≤ τ * (9 * R) :=
              mul_le_mul_of_nonneg_left (le_of_lt hClt) hτ.1
            have hpos9R : 0 < 9 * R := by nlinarith only [hR, hqgt1]
            have hmul' : τ * (9 * R) < 9 * R :=
              (mul_lt_mul_of_pos_right hτlt hpos9R).trans_eq (by ring)
            exact lt_of_le_of_lt hmul hmul'
        have hγmeasure : |γ.im| + 3 * |γ.re| < 27 * R := by
          rw [hγabsim, hγabsre]
          have hfirstle : (1 - τ) * (C / 16) ≤ (1 - τ) * (3 * C) :=
            mul_le_mul_of_nonneg_left (by nlinarith only [hCpos])
              (by linarith [hτ.2])
          calc
            (1 - τ) * (C / 16) + 3 * (τ * C) ≤
                (1 - τ) * (3 * C) + 3 * (τ * C) := by nlinarith only [hfirstle]
            _ = 3 * C := by ring
            _ < 27 * R := by dsimp [C, a]; norm_num; linarith [hRpos]
        have hγdiamond : |γ.im| < 3 * (9 * R - |γ.re|) := by
          nlinarith only [hγmeasure]
        have hγside : (if upper then γ.im else -γ.im) =
            (1 - τ) * (C / 16) := by
          rw [lateral_side_eq upper γ, hγim, hBstarIm]
          dsimp [s]
          calc
            lateralSideSign upper * ((1 - τ) *
                (lateralSideSign upper * (C / 16))) =
              (1 - τ) * (lateralSideSign upper * lateralSideSign upper * (C / 16)) := by ring
            _ = (1 - τ) * (C / 16) := by rw [hsSq]; ring
        have hγwedge : (1 / 128 : ℝ) * q - (1 / 16 : ℝ) * |γ.re| <
            (if upper then γ.im else -γ.im) := by
          rw [hγside, hγabsre]
          nlinarith only [hqC]
        have hγpoly : γ ∈ additivePolygon 9 3 (1 / 128) (1 / 16) q R upper :=
          lateral_polygon_of_inequalities 9 3 (1 / 128) (1 / 16) q R upper γ
            (by nlinarith only [(abs_lt.mp hγreal).1])
            (by nlinarith only [(abs_lt.mp hγreal).2])
            hγdiamond hγwedge
        have hγG : γ ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper := by
          simpa [hfactor, hslope, hobstacle, htilt] using hγpoly
        exact lateral_domain_of_polygon G upper q R γ hγG
      · have hdeltaRe : (pstar - Bstar).re = -ε * C := by
          rw [Complex.sub_re, hpstarRe, hBstarRe]
          ring
        rw [hdeltaRe]
        have hdirEq : ε * (-ε * C) = -C := by
          calc
            ε * (-ε * C) = -(ε * ε) * C := by ring
            _ = -C := by rw [hεsq]; ring
        rw [hdirEq]
        exact le_of_lt (by linarith [hCpos])
      · have hdeltaRe : |(pstar - Bstar).re| = C := by
          rw [Complex.sub_re, hpstarRe, hBstarRe]
          simp only [sub_zero]
          rw [abs_mul, abs_neg, hεabs, one_mul, abs_of_pos hCpos]
        have hdeltaIm : |(pstar - Bstar).im| = C / 16 := by
          rw [Complex.sub_im, hpstarIm, hBstarIm]
          rw [show 0 - s * (C / 16) = -(s * (C / 16)) by ring,
            abs_neg, abs_mul]
          dsimp [s]
          rw [hsAbs, one_mul, abs_of_pos (by positivity : 0 < C / 16)]
        have hn := Complex.norm_le_abs_re_add_abs_im (pstar - Bstar)
        calc
          ‖pstar - Bstar‖ ≤ |(pstar - Bstar).re| + |(pstar - Bstar).im| := hn
          _ = C + C / 16 := by rw [hdeltaRe, hdeltaIm]
          _ ≤ 4 * |(pstar - Bstar).re| := by
            rw [hdeltaRe]
            nlinarith only [hCpos]
    have hlast :
        (∀ τ ∈ Icc (0 : ℝ) 1, pstar + (τ : ℂ) * (w - pstar) ∈ G.domain upper q R) ∧
        ε * (w - pstar).re ≤ 0 ∧
        ‖w - pstar‖ ≤ 4 * |(w - pstar).re| := by
      refine ⟨?_, ?_, ?_⟩
      · intro τ hτ
        let γ := pstar + (τ : ℂ) * (w - pstar)
        by_cases hτzero : τ = 0
        · subst τ
          simpa using hpstarDomain
        · have hτpos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτzero)
          let center : ℂ := ((-ε * (9 * R) : ℝ) : ℂ)
          have hstarDelta : pstar - center = ((ε * a : ℝ) : ℂ) := by
            dsimp [pstar, center, C]
            push_cast
            ring
          have hstarNorm : ‖pstar - center‖ = a := by
            rw [hstarDelta, Complex.norm_real, Real.norm_eq_abs,
              abs_mul, hεabs, one_mul, abs_of_pos hapos]
          have hrep : γ - center =
              ((1 - τ : ℝ) : ℂ) * (pstar - center) + (τ : ℂ) * (w - center) := by
            dsimp [γ]
            push_cast
            ring
          have hscale1 : ‖((1 - τ : ℝ) : ℂ)‖ = 1 - τ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hτ.2])]
          have hscale2 : ‖(τ : ℂ)‖ = τ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
          have hnormBound : ‖γ - center‖ ≤
              (1 - τ) * ‖pstar - center‖ + τ * ‖w - center‖ := by
            rw [hrep]
            calc
              ‖((1 - τ : ℝ) : ℂ) * (pstar - center) +
                  (τ : ℂ) * (w - center)‖ ≤
                    ‖((1 - τ : ℝ) : ℂ) * (pstar - center)‖ +
                      ‖(τ : ℂ) * (w - center)‖ := norm_add_le _ _
              _ = (1 - τ) * ‖pstar - center‖ + τ * ‖w - center‖ := by
                rw [norm_mul, norm_mul, hscale1, hscale2]
          have hnormLt : ‖γ - center‖ < 1 / 16 := by
            have hstrict := mul_lt_mul_of_pos_left hfarNorm hτpos
            calc
              ‖γ - center‖ ≤ (1 - τ) * a + τ * ‖w - center‖ := by
                simpa [hstarNorm] using hnormBound
              _ < (1 - τ) * a + τ * (1 / 16) := by linarith [hstrict]
              _ = 1 / 16 := by norm_num [a]; ring
          have hballγ : γ ∈ Metric.ball center (1 / 16) := by
            apply Metric.mem_ball.mpr
            simpa [dist_eq_norm] using hnormLt
          rcases hε with he | he
          · have hballG : γ ∈ Metric.ball ((G.factor * R : ℝ) : ℂ) G.vertexRadius := by
              simpa [he, center, hfactor, hradius] using hballγ
            exact lateral_domain_of_right_ball G upper q R γ hballG
          · have hballG : γ ∈ Metric.ball (-(G.factor * R : ℝ) : ℂ) G.vertexRadius := by
              simpa [he, center, hfactor, hradius] using hballγ
            exact lateral_domain_of_left_ball G upper q R γ hballG
      · have hdeltaRe : (w - pstar).re = ε * (x - a) := by
          rw [Complex.sub_re, hxcoord, hpstarRe]
          dsimp [C]
          ring
        rw [hdeltaRe]
        have hdirEq : ε * (ε * (x - a)) = x - a := by
          calc
            ε * (ε * (x - a)) = (ε * ε) * (x - a) := by ring
            _ = x - a := by rw [hεsq]; ring
        rw [hdirEq]
        have hxa : x < a := by simpa [a] using hxhi
        linarith [hxa]
      · have hdeltaRe : |(w - pstar).re| = a - x := by
          rw [Complex.sub_re, hxcoord, hpstarRe]
          have heq : -ε * (9 * R - x) - (-ε * C) = ε * (x - a) := by
            dsimp [C]
            ring
          have hxa : x < a := by simpa [a] using hxhi
          rw [heq, abs_mul, hεabs, one_mul,
            abs_of_nonpos (by linarith only [hxa])]
          ring
        have hdeltaIm : |(w - pstar).im| = |w.im| := by
          simp [Complex.sub_im, hpstarIm]
        have hn := Complex.norm_le_abs_re_add_abs_im (w - pstar)
        calc
          ‖w - pstar‖ ≤ |(w - pstar).re| + |(w - pstar).im| := hn
          _ = a - x + |w.im| := by rw [hdeltaRe, hdeltaIm]
          _ ≤ 4 * |(w - pstar).re| := by
            rw [hdeltaRe]
            have hlastImagA : |w.im| ≤ 3 * (a - x) := by simpa [a] using hlastImag
            nlinarith only [hlastImagA]
    let p : Fin 4 → ℂ := ![v, Bstar, pstar, w]
    refine ⟨p, ?_, ?_, ?_⟩
    · simp [p, v]
    · simp [p]
    · intro k
      fin_cases k
      · simpa [p, v] using hfirst
      · simpa [p] using hsecond
      · simpa [p] using hlast

end Hilbert16.AdditiveA

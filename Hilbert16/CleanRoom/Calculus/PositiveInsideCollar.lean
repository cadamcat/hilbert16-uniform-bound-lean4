import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveInsidePlacement
import Hilbert16.CleanRoom.Calculus.PositivePointPlacement
import Hilbert16.FlagContours.Slice
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPhases
/-! # Below a collar, read at one point

A point at or below the good contour of a given geometry has band phase at most the arccosine of its angle over its
rate. A second geometry with the same band logarithm at the point and an angle over its rate at most half as large has a
good phase larger by at least that angle over the rate, while its phase falls by less than a quarter of it across its
collar; so the point lies strictly below the inner edge of its collar. Only the values at the point are compared.
Source: `03-separation.tex:270–294,1118–1147,1288–1299`; `04-calculus.tex:561–571`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.FlagContours
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k}

/-- Two arccosines differ by at least the difference of their arguments. -/
theorem sub_le_arccos_sub {x y : ℝ} (hy : -1 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1) :
    x - y ≤ Real.arccos y - Real.arccos x := by
  have h := (abs_le.1 (Real.abs_cos_sub_cos_le (Real.arccos y) (Real.arccos x))).1
  rw [Real.cos_arccos hy (hyx.trans hx), Real.cos_arccos (hy.trans hyx) hx] at h
  have mono : Real.arccos x ≤ Real.arccos y := Real.arccos_le_arccos hyx
  rw [abs_of_nonneg (by linarith)] at h
  linarith

/-- A phase moving at speed `Λ (1 ± e)` whose good phase is the arccosine of `y = ε / Λ`, at a height `h` where it is at
most the arccosine of some `x ≥ 2 y`, lies below the good height by more than a collar width `ε / (4 Λ ^ 2)`. -/
theorem below_collar_of_phase {φ f' : ℝ → ℝ} {a b g h w Λ e ε x : ℝ}
    (hder : ∀ v ∈ Ioo a b, HasDerivAt φ (f' v) v)
    (hspeed : ∀ v ∈ Ioo a b, |f' v - Λ| ≤ e * Λ)
    (hΛ : 0 < Λ) (he0 : 0 ≤ e) (he : e ≤ 1 / 10) (hε : 0 < ε)
    (hg : g ∈ Ioo a b) (hgw : g - w ∈ Ioo a b) (hh : h ∈ Ioo a b)
    (good : φ g = Real.arccos (ε / Λ)) (atPoint : φ h ≤ Real.arccos x)
    (hx : 2 * (ε / Λ) ≤ x) (hx1 : x ≤ 1) (hw0 : 0 ≤ w) (hw : w ≤ ε / (4 * Λ ^ 2)) :
    h < g - w := by
  have mono : MonotoneOn φ (Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b) (f' := f')
      (fun v hv => (hder v hv).continuousAt.continuousWithinAt) (fun v hv => ?_) (fun v hv => ?_)
    · rw [interior_Ioo] at hv ⊢
      exact (hder v hv).hasDerivWithinAt
    · rw [interior_Ioo] at hv
      have h1 := (abs_le.1 (hspeed v hv)).1
      have h2 : e * Λ ≤ Λ := by nlinarith
      linarith
  have hd : ∀ v ∈ Ioo a b, HasDerivAt (fun v => (1 + e) * Λ * v - φ v) ((1 + e) * Λ * 1 - f' v) v :=
    fun v hv => ((hasDerivAt_id' v).const_mul ((1 + e) * Λ)).sub (hder v hv)
  have lip : MonotoneOn (fun v => (1 + e) * Λ * v - φ v) (Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b)
      (f' := fun v => (1 + e) * Λ * 1 - f' v)
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt) (fun v hv => ?_) (fun v hv => ?_)
    · rw [interior_Ioo] at hv ⊢
      exact (hd v hv).hasDerivWithinAt
    · rw [interior_Ioo] at hv
      have h1 := (abs_le.1 (hspeed v hv)).2
      show 0 ≤ (1 + e) * Λ * 1 - f' v
      linarith
  have hy : 0 < ε / Λ := div_pos hε hΛ
  by_contra! hge
  have h1 : φ (g - w) ≤ φ h := mono hgw hh hge
  have h2 : (1 + e) * Λ * (g - w) - φ (g - w) ≤ (1 + e) * Λ * g - φ g := lip hgw hg (by linarith)
  have arc := sub_le_arccos_sub (by linarith) (by linarith : ε / Λ ≤ x) hx1
  have a1 : Λ * w ≤ ε / Λ / 4 := by
    have h1 : w * (4 * Λ ^ 2) ≤ ε := (le_div_iff₀ (by positivity)).1 hw
    have h2 : Λ * w * (4 * Λ) ≤ ε := by nlinarith
    have h3 : Λ * w ≤ ε / (4 * Λ) := (le_div_iff₀ (by positivity)).2 h2
    have h4 : ε / (4 * Λ) = ε / Λ / 4 := by ring
    linarith
  have hsum : (1 + e) * (Λ * w) < ε / Λ := by
    nlinarith [mul_nonneg he0 (sub_nonneg.2 a1), mul_nonneg (sub_nonneg.2 he) hy.le, mul_nonneg hΛ.le hw0]
  have h3 : (1 + e) * Λ * (g - w) = (1 + e) * Λ * g - (1 + e) * (Λ * w) := by ring
  linarith

/-- A point at or below the good contour of a given geometry lies strictly below the inner edge of the collar of a second
geometry with the same band logarithm at the point and an angle over its rate at most half as large there, when the
point is in its room. Only the values at the point are compared.
Source: `03-separation.tex:270–294,1118–1147,1288–1299`; `04-calculus.tex:561–571`. -/
theorem below_collar_at_point {P P' : FreePath F} (O : AngularGeometry P) (G : AngularGeometry P') (sign : Bool)
    (j : Fin m) {u h : ℝ} (hzO : atHeight sign u h ∈ (O.room sign j).domain) (belowO : h ≤ (O.room sign j).good u)
    (hzG : atHeight sign u h ∈ (G.room sign j).domain)
    (same : (O.determination sign j).logarithm j (atHeight sign u h) =
      (G.determination sign j).logarithm j (atHeight sign u h))
    (hcmp : 2 * (G.epsilon j / P'.rate j u) ≤ O.epsilon j / P.rate j u)
    (cosO : O.epsilon j / P.rate j u ≤ 1) (errO : O.error.value u < 1) (errG : G.error.value u ≤ 1 / 10) :
    h < (G.room sign j).good u - (G.room sign j).collarWidth u := by
  have hO := phase_le_arccos_of_le_good O sign j hzO belowO errO
  have same' : th (G.determination sign j) sign j u h = th (O.determination sign j) sign j u h := by
    unfold th lg
    rw [same]
  have hst : (G.room sign j).start < u := by simpa only [FlagContours.atHeight_re] using hzG.1
  have hord := (G.room sign j).ordered u hst
  have hcw := (G.room sign j).collar_positive u hst
  have hsw := (G.room sign j).side_positive u hst
  have hΛ : 0 < P'.rate j u := G.rates_positive sign j u hst
  have hmem : ∀ v ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u),
      atHeight sign u v ∈ (G.room sign j).domain := fun v hv =>
    ⟨by rw [FlagContours.atHeight_re]; exact hst,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.1,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.2⟩
  have hlow : (G.room sign j).lower u < h := by
    simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hzG.2.1
  have hup : h < (G.room sign j).upper u := by
    simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hzG.2.2
  have good := ec_good_phase_eq_arccos G hst
  exact below_collar_of_phase (φ := th (G.determination sign j) sign j u)
    (f' := fun v => fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im) (atHeight sign u v) Complex.I)
    (a := (G.room sign j).lower u) (b := (G.room sign j).upper u)
    (fun v hv => th_hasDerivAt _ sign j (G.domain_inside sign j (hmem v hv)))
    (fun v hv => by
      have := G.angular_speed sign j j (atHeight sign u v) le_rfl (hmem v hv)
      rw [FlagContours.atHeight_re] at this
      exact this)
    hΛ (G.error.nonnegative u) errG (G.epsilon_positive j)
    ⟨by linarith [hord.1], by linarith [hord.2.1, hord.2.2]⟩ ⟨hord.1, by linarith [hord.2.1, hord.2.2]⟩
    ⟨hlow, hup⟩ good (by rw [same']; exact hO) hcmp cosO hcw.le
    (G.collar_width_quarter sign j u hst)

#print axioms sub_le_arccos_sub
#print axioms below_collar_of_phase
#print axioms below_collar_at_point

end Hilbert16.CleanRoom

import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveSidePlacement
import Hilbert16.FlagContours.Slice
/-! # A collar below the collar of a quarter angle

Two geometries whose band logarithms agree with that of a third one at their good points of one band, with the same
rate there, read their good contours on one phase: the phase of the third geometry along its vertical line, which moves
at speed `Λ (1 ± e)` with `e ≤ 1 / 10`. When the angle of the second geometry is at most a quarter of that of the
first, the cosines of the two good phases, `ε / Λ` and `ε' / Λ ≤ ε / (4 Λ)`, differ by at least `(3 / 4) ε / Λ`, so the
good heights differ by at least `(3 / 4) ε / ((1 + e) Λ²)`, while the two collars together are at most
`(5 / 16) ε / Λ²` (`collar_width_quarter`). So the good contour plus collar of the first lies strictly below the good
contour minus collar of the second. Source: `02-flags.tex:581–634` (goods and collars of the angles);
`03-separation.tex:1065–1102,1128–1147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- On one phase moving at speed `Λ (1 ± e)`, `e ≤ 1 / 10`, a good point with cosine `ε / Λ` plus a collar of at most
`ε / (4 Λ²)` lies strictly below a good point with cosine `ε' / Λ` minus a collar of at most `ε' / (4 Λ²)`, when
`4 ε' ≤ ε`, both phases in `[0, π]`. -/
theorem collar_lt_collar_of_cos {φ f' : ℝ → ℝ} {a b g g' w w' Λ e ε ε' : ℝ}
    (hder : ∀ v ∈ Ioo a b, HasDerivAt φ (f' v) v)
    (hspeed : ∀ v ∈ Ioo a b, |f' v - Λ| ≤ e * Λ)
    (hΛ : 0 < Λ) (he0 : 0 ≤ e) (he : e ≤ 1 / 10) (hε' : 0 < ε') (hεε' : 4 * ε' ≤ ε)
    (hg : g ∈ Ioo a b) (hg' : g' ∈ Ioo a b)
    (hcg : Real.cos (φ g) = ε / Λ) (hpg : 0 ≤ φ g ∧ φ g ≤ Real.pi)
    (hcg' : Real.cos (φ g') = ε' / Λ) (hpg' : 0 ≤ φ g' ∧ φ g' ≤ Real.pi)
    (hw : w ≤ ε / (4 * Λ ^ 2)) (hw' : w' ≤ ε' / (4 * Λ ^ 2)) :
    g + w < g' - w' := by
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
  have hε : 0 < ε := by linarith
  have ht : 0 < ε / Λ := div_pos hε hΛ
  have ht' : ε' / Λ ≤ ε / Λ / 4 := by
    rw [div_div, div_le_div_iff₀ hΛ (by positivity)]
    nlinarith
  have ht'lt : ε' / Λ < ε / Λ := by linarith
  have hphase : φ g < φ g' := by
    by_contra hle
    push Not at hle
    have := Real.cos_le_cos_of_nonneg_of_le_pi hpg'.1 hpg.2 hle
    rw [hcg, hcg'] at this
    linarith
  have hlt : g < g' := by
    by_contra hle
    push Not at hle
    have := mono hg' hg hle
    linarith
  have hheight : φ g' - φ g ≤ (1 + e) * Λ * (g' - g) := by
    have h3 : (1 + e) * Λ * g - φ g ≤ (1 + e) * Λ * g' - φ g' := lip hg hg' hlt.le
    have : (1 + e) * Λ * (g' - g) = (1 + e) * Λ * g' - (1 + e) * Λ * g := by ring
    linarith
  have hdiff : ε / Λ - ε' / Λ ≤ φ g' - φ g := by
    have h' := (abs_le.1 (Real.abs_cos_sub_cos_le (φ g) (φ g'))).2
    rw [hcg, hcg', abs_sub_comm, abs_of_pos (by linarith : 0 < φ g' - φ g)] at h'
    linarith
  have quarter : ∀ {x y : ℝ}, x ≤ y / (4 * Λ ^ 2) → Λ * x ≤ y / Λ / 4 := by
    intro x y hx
    have h1 : x * (4 * Λ ^ 2) ≤ y := (le_div_iff₀ (by positivity)).1 hx
    have h2 : Λ * x * (4 * Λ) ≤ y := by nlinarith
    have h3 : Λ * x ≤ y / (4 * Λ) := (le_div_iff₀ (by positivity)).2 h2
    have h4 : y / (4 * Λ) = y / Λ / 4 := by ring
    linarith
  have a1 := quarter hw
  have a2 := quarter hw'
  have hL : Λ * (w + w') ≤ 5 / 16 * (ε / Λ) := by
    have : Λ * (w + w') = Λ * w + Λ * w' := by ring
    linarith
  have hsum : (1 + e) * (Λ * (w + w')) < ε / Λ - ε' / Λ := by
    have h1 : (1 + e) * (Λ * (w + w')) ≤ (1 + e) * (5 / 16 * (ε / Λ)) :=
      mul_le_mul_of_nonneg_left hL (by linarith)
    have h2 : (1 + e) * (5 / 16 * (ε / Λ)) ≤ 11 / 10 * (5 / 16 * (ε / Λ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hX : (1 + e) * Λ * (w + w') < (1 + e) * Λ * (g' - g) := by
    have : (1 + e) * Λ * (w + w') = (1 + e) * (Λ * (w + w')) := by ring
    linarith
  have hpos : 0 < (1 + e) * Λ := mul_pos (by linarith) hΛ
  have := lt_of_mul_lt_mul_left hX hpos.le
  linarith

private theorem cos_th_eq_quarter {P : FreePath F} (L : BandDetermination P) (sign : Bool) (j : Fin m) (u v : ℝ) :
    Real.cos (FlagContours.th L sign j u v) = Real.cos ((L.logarithm j (atHeight sign u v)).im) := by
  unfold FlagContours.th FlagContours.lg
  cases sign <;> simp [lateralSign, Real.cos_neg]

/-- The good contour plus collar of a band of a geometry `X` lies strictly below the good contour minus collar of that
band of a geometry `X'` with at most a quarter of its angle there, when both good points lie in the room of the band of
a third geometry `T` with error at most `1 / 10`, whose band logarithm agrees with theirs at their good points, with
the same rate. Source: `02-flags.tex:581–634`; `03-separation.tex:1065–1102,1128–1147`. -/
theorem collar_lt_collar_of_quarter {P P₁ P₂ : FreePath F} (T : AngularGeometry P) (X : AngularGeometry P₁)
    (X' : AngularGeometry P₂) (sign : Bool) (l : Fin m) {u : ℝ}
    (hstT : (T.room sign l).start < u) (hstX : (X.room sign l).start < u) (hstX' : (X'.room sign l).start < u)
    (hgX : atHeight sign u ((X.room sign l).good u) ∈ (T.room sign l).domain)
    (hgX' : atHeight sign u ((X'.room sign l).good u) ∈ (T.room sign l).domain)
    (sameX : (X.determination sign l).logarithm l (atHeight sign u ((X.room sign l).good u)) =
      (T.determination sign l).logarithm l (atHeight sign u ((X.room sign l).good u)))
    (sameX' : (X'.determination sign l).logarithm l (atHeight sign u ((X'.room sign l).good u)) =
      (T.determination sign l).logarithm l (atHeight sign u ((X'.room sign l).good u)))
    (rateX : P₁.rate l u = P.rate l u) (rateX' : P₂.rate l u = P.rate l u)
    (herrT : T.error.value u ≤ 1 / 10) (angle : 4 * X'.epsilon l ≤ X.epsilon l) :
    (X.room sign l).good u + (X.room sign l).collarWidth u <
      (X'.room sign l).good u - (X'.room sign l).collarWidth u := by
  have hmemT : ∀ v ∈ Ioo ((T.room sign l).lower u) ((T.room sign l).upper u),
      atHeight sign u v ∈ (T.room sign l).domain := fun v hv =>
    ⟨by rw [FlagContours.atHeight_re]; exact hstT,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.1,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.2⟩
  have hIoo : ∀ v, atHeight sign u v ∈ (T.room sign l).domain →
      v ∈ Ioo ((T.room sign l).lower u) ((T.room sign l).upper u) := fun v hv =>
    ⟨by simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hv.2.1,
      by simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hv.2.2⟩
  have hΛ : 0 < P.rate l u := T.rates_positive sign l u hstT
  have hph : ∀ {P' : FreePath F} (Y : AngularGeometry P'), (Y.room sign l).start < u →
      (Y.determination sign l).logarithm l (atHeight sign u ((Y.room sign l).good u)) =
        (T.determination sign l).logarithm l (atHeight sign u ((Y.room sign l).good u)) →
      P'.rate l u = P.rate l u →
      Real.cos (FlagContours.th (T.determination sign l) sign l u ((Y.room sign l).good u)) =
          Y.epsilon l / P.rate l u ∧
        0 ≤ FlagContours.th (T.determination sign l) sign l u ((Y.room sign l).good u) ∧
        FlagContours.th (T.determination sign l) sign l u ((Y.room sign l).good u) ≤ Real.pi := by
    intro P' Y hst same rate
    have hth : FlagContours.th (T.determination sign l) sign l u ((Y.room sign l).good u) =
        lateralSign sign * ((Y.determination sign l).logarithm l (atHeight sign u ((Y.room sign l).good u))).im := by
      unfold FlagContours.th FlagContours.lg
      rw [same]
    have hphase := Y.good_phase sign l u hst
    refine ⟨?_, ?_, ?_⟩
    · rw [cos_th_eq_quarter, ← same, Y.good_equation sign l u hst, rate]
    · rw [hth]; exact hphase.1.le
    · rw [hth]; linarith [hphase.2, Real.pi_pos]
  obtain ⟨hcX, hpX0, hpXπ⟩ := hph X hstX sameX rateX
  obtain ⟨hcX', hpX'0, hpX'π⟩ := hph X' hstX' sameX' rateX'
  have hwX : (X.room sign l).collarWidth u ≤ X.epsilon l / (4 * P.rate l u ^ 2) := by
    rw [← rateX]; exact X.collar_width_quarter sign l u hstX
  have hwX' : (X'.room sign l).collarWidth u ≤ X'.epsilon l / (4 * P.rate l u ^ 2) := by
    rw [← rateX']; exact X'.collar_width_quarter sign l u hstX'
  exact collar_lt_collar_of_cos (φ := FlagContours.th (T.determination sign l) sign l u)
    (f' := fun v => fderiv ℝ (fun w => ((T.determination sign l).logarithm l w).im) (atHeight sign u v)
      Complex.I)
    (fun v hv => FlagContours.th_hasDerivAt _ sign l (T.domain_inside sign l (hmemT v hv)))
    (fun v hv => by
      have := T.angular_speed sign l l (atHeight sign u v) le_rfl (hmemT v hv)
      rw [FlagContours.atHeight_re] at this
      exact this)
    hΛ (T.error.nonnegative u) herrT (X'.epsilon_positive l) angle (hIoo _ hgX) (hIoo _ hgX')
    hcX ⟨hpX0, hpXπ⟩ hcX' ⟨hpX'0, hpX'π⟩ hwX hwX'

#print axioms collar_lt_collar_of_cos
#print axioms collar_lt_collar_of_quarter

end Hilbert16.CleanRoom

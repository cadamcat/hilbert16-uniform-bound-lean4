import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveFringeCost
import Hilbert16.CleanRoom.Calculus.PositivePlacement
import Hilbert16.FlagContours.Slice
/-! # Above a collar, read at one point

A fringe point of a given geometry has band phase in `(0, π / 2)` with cosine at most `(51 / 40) ε / Λ`. A second
geometry with the same band logarithm at that point and an angle over its rate at least `51 / 20` times as large sees
the same phase there, so its own phase, monotone along its own vertical line, puts the point strictly above its collar. Only the
values at the point are compared; the two determinations may differ elsewhere.
Source: `03-separation.tex:106–112,244–251,1065–1102`; `02-flags.tex:581–634`; `04-calculus.tex:528–534`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- The phase of a fringe point lies in `(0, π / 2)` and has cosine at most `ε / Λ + (1 + e) ε / (4 Λ)`, when the
phase moves at speed `Λ (1 ± e)`, the good phase has cosine `ε / Λ ≤ 1 / 2` and the cosine does not vanish between the
good height and the point. -/
theorem phase_bounds_of_fringe {φ f' : ℝ → ℝ} {a b g h w Λ e ε : ℝ}
    (hder : ∀ v ∈ Ioo a b, HasDerivAt φ (f' v) v)
    (hspeed : ∀ v ∈ Ioo a b, |f' v - Λ| ≤ e * Λ)
    (hΛ : 0 < Λ) (he0 : 0 ≤ e) (he : e ≤ 1 / 10) (hε : 0 < ε) (hεΛ : ε / Λ ≤ 1 / 2)
    (hg : g ∈ Ioo a b) (hh : h ∈ Ioo a b) (hcollar : g - w < h) (hquarter : w ≤ ε / (4 * Λ ^ 2))
    (hcos : Real.cos (φ g) = ε / Λ) (hpos : 0 < φ g) (hlt : φ g < Real.pi / 2)
    (nonzero : ∀ v ∈ Icc g h, Real.cos (φ v) ≠ 0) :
    0 < φ h ∧ φ h < Real.pi / 2 ∧ Real.cos (φ h) ≤ ε / Λ + (1 + e) * (ε / (4 * Λ)) := by
  have hcosle := phase_cos_le hder hspeed hΛ he0 (by linarith) hε hg hh hcollar hquarter hcos hpos hlt nonzero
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
  -- the good phase is at least `π / 3`
  have hthird : Real.pi / 3 ≤ φ g := by
    by_contra hsmall
    push Not at hsmall
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hpos.le (by linarith [Real.pi_pos]) hsmall
    rw [hcos, Real.cos_pi_div_three] at this
    linarith
  rcases le_total h g with hhg | hgh
  · have h1 : φ h ≤ φ g := mono hh hg hhg
    have h2 : (1 + e) * Λ * h - φ h ≤ (1 + e) * Λ * g - φ g := lip hh hg hhg
    have h3 : Λ * w ≤ ε / (4 * Λ) := by
      rw [le_div_iff₀ (by linarith)]
      have h4 := (le_div_iff₀ (by positivity)).1 hquarter
      calc Λ * w * (4 * Λ) = w * (4 * Λ ^ 2) := by ring
        _ ≤ ε := h4
    have h5 : (1 + e) * Λ * (g - h) ≤ (1 + e) * (ε / (4 * Λ)) := by
      have h6 : Λ * (g - h) ≤ Λ * w := mul_le_mul_of_nonneg_left (by linarith) hΛ.le
      calc (1 + e) * Λ * (g - h) = (1 + e) * (Λ * (g - h)) := by ring
        _ ≤ (1 + e) * (ε / (4 * Λ)) := mul_le_mul_of_nonneg_left (h6.trans h3) (by linarith)
    have h7 : ε / (4 * Λ) ≤ 1 / 8 := by
      have : ε / (4 * Λ) = (ε / Λ) / 4 := by ring
      rw [this]
      linarith
    have h8 : (1 + e) * (ε / (4 * Λ)) ≤ 11 / 80 := by
      have : 0 ≤ ε / (4 * Λ) := by positivity
      nlinarith
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h9 : (1 + e) * Λ * (g - h) = (1 + e) * Λ * g - (1 + e) * Λ * h := by ring
    refine ⟨by linarith, by linarith, hcosle⟩
  · have h1 : φ g ≤ φ h := mono hg hh hgh
    have hlt' : φ h < Real.pi / 2 := by
      by_contra hge
      push Not at hge
      have hcont : ContinuousOn φ (Icc g h) := fun v hv =>
        (hder v ⟨hg.1.trans_le hv.1, hv.2.trans_lt hh.2⟩).continuousAt.continuousWithinAt
      obtain ⟨v, hv, hφv⟩ := intermediate_value_Icc hgh hcont ⟨hlt.le, hge⟩
      exact nonzero v hv (by rw [hφv, Real.cos_pi_div_two])
    exact ⟨by linarith, hlt', hcosle⟩

/-- A phase moving at speed `Λ (1 ± e)` with cosine at most `ε / (2 Λ)` at a height `h`, in `[0, π]` there, lies above
the good height where its cosine is `ε / Λ`, by more than a collar width `ε / (4 Λ ^ 2)`. -/
theorem above_collar_of_cos {φ f' : ℝ → ℝ} {a b g h w Λ e ε : ℝ}
    (hder : ∀ v ∈ Ioo a b, HasDerivAt φ (f' v) v)
    (hspeed : ∀ v ∈ Ioo a b, |f' v - Λ| ≤ e * Λ)
    (hΛ : 0 < Λ) (he0 : 0 ≤ e) (he : e ≤ 1 / 10) (hε : 0 < ε)
    (hg : g ∈ Ioo a b) (hh : h ∈ Ioo a b)
    (hcg : Real.cos (φ g) = ε / Λ) (hpg : 0 < φ g ∧ φ g < Real.pi / 2)
    (hph : 0 ≤ φ h ∧ φ h ≤ Real.pi) (hch : Real.cos (φ h) ≤ ε / Λ / 2)
    (hw : w ≤ ε / (4 * Λ ^ 2)) :
    g + w < h := by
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
  have htpos : 0 < ε / Λ := div_pos hε hΛ
  have hphase : φ g < φ h := by
    by_contra hle
    push Not at hle
    have := Real.cos_le_cos_of_nonneg_of_le_pi hph.1 (by linarith [Real.pi_pos, hpg.2]) hle
    linarith
  have hlt : g < h := by
    by_contra hle
    push Not at hle
    have := mono hh hg hle
    linarith
  have hheight : φ h - φ g ≤ (1 + e) * Λ * (h - g) := by
    have h3 : (1 + e) * Λ * g - φ g ≤ (1 + e) * Λ * h - φ h := lip hg hh hlt.le
    have : (1 + e) * Λ * (h - g) = (1 + e) * Λ * h - (1 + e) * Λ * g := by ring
    linarith
  have hdiff : ε / Λ / 2 ≤ φ h - φ g := by
    have h' := (abs_le.1 (Real.abs_cos_sub_cos_le (φ g) (φ h))).2
    rw [hcg, abs_sub_comm, abs_of_pos (by linarith : 0 < φ h - φ g)] at h'
    linarith
  have a1 : Λ * w ≤ ε / Λ / 4 := by
    have h1 : w * (4 * Λ ^ 2) ≤ ε := (le_div_iff₀ (by positivity)).1 hw
    have h2 : Λ * w * (4 * Λ) ≤ ε := by nlinarith
    have h3 : Λ * w ≤ ε / (4 * Λ) := (le_div_iff₀ (by positivity)).2 h2
    have h4 : ε / (4 * Λ) = ε / Λ / 4 := by ring
    linarith
  have hsum : (1 + e) * Λ * w < ε / Λ / 2 := by
    nlinarith [mul_nonneg he0 (sub_nonneg.2 a1), mul_nonneg (sub_nonneg.2 he) htpos.le]
  have hX : (1 + e) * Λ * w < (1 + e) * Λ * (h - g) := by linarith
  have hpos : 0 < (1 + e) * Λ := mul_pos (by linarith) hΛ
  have := lt_of_mul_lt_mul_left hX hpos.le
  linarith

private theorem cos_th_eq'' {P : FreePath F} (L : BandDetermination P) (sign : Bool) (j : Fin m) (u v : ℝ) :
    Real.cos (FlagContours.th L sign j u v) = Real.cos ((L.logarithm j (atHeight sign u v)).im) := by
  unfold FlagContours.th FlagContours.lg
  cases sign <;> simp [lateralSign, Real.cos_neg]

/-- A fringe point of a given geometry lies strictly above the collar of a second geometry whose band logarithm has the
same value at the point, when the angle over the rate of the second geometry there is at least `51 / 20` times that of
the given geometry; rates within a factor `c` are covered by a factor `51 c / 20` between the angles. Only the values
at the point are compared. Source: `03-separation.tex:106–112,244–251,1065–1102`; `04-calculus.tex:528–534`. -/
theorem above_collar_at_point {P P' : FreePath F} (O : AngularGeometry P) (S : AngularGeometry P')
    (sign : Bool) (j : Fin m) {u h : ℝ}
    (hz : atHeight sign u h ∈ (O.room sign j).fringe) (hzS : atHeight sign u h ∈ (S.room sign j).domain)
    (same : (O.determination sign j).logarithm j (atHeight sign u h) =
      (S.determination sign j).logarithm j (atHeight sign u h))
    (hcmp : 51 / 20 * (O.epsilon j / P.rate j u) ≤ S.epsilon j / P'.rate j u)
    (herrO : O.error.value u ≤ 1 / 10) (herrS : S.error.value u ≤ 1 / 10)
    (hεΛ : O.epsilon j / P.rate j u ≤ 1 / 2) :
    (S.room sign j).good u + (S.room sign j).collarWidth u < h := by
  -- the given geometry at the point
  have hst : (O.room sign j).start < u := by simpa only [FlagContours.atHeight_re] using hz.1.1
  have hlow : (O.room sign j).lower u < h := by
    simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hz.1.2.1
  have hup : h < (O.room sign j).upper u := by
    simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hz.1.2.2
  have hcollar : (O.room sign j).good u - (O.room sign j).collarWidth u < h := by
    simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hz.2.1
  have hside : h ≤ (O.room sign j).side u := by
    simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hz.2.2
  have hord := (O.room sign j).ordered u hst
  have hcw := (O.room sign j).collar_positive u hst
  have hsw := (O.room sign j).side_positive u hst
  have hΛ : 0 < P.rate j u := O.rates_positive sign j u hst
  have hεO : 0 < O.epsilon j := O.epsilon_positive j
  have he0 : 0 ≤ O.error.value u := O.error.nonnegative u
  have hmem : ∀ v ∈ Ioo ((O.room sign j).lower u) ((O.room sign j).upper u),
      atHeight sign u v ∈ (O.room sign j).domain := fun v hv =>
    ⟨by rw [FlagContours.atHeight_re]; exact hst,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.1,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.2⟩
  have hg : (O.room sign j).good u ∈ Ioo ((O.room sign j).lower u) ((O.room sign j).upper u) :=
    ⟨by linarith [hord.1], by linarith [hord.2.1, hord.2.2]⟩
  have hphase := O.good_phase sign j u hst
  have hcos : Real.cos (FlagContours.th (O.determination sign j) sign j u ((O.room sign j).good u)) =
      O.epsilon j / P.rate j u := by
    rw [cos_th_eq'']
    exact O.good_equation sign j u hst
  obtain ⟨hpos, hlt, hcosh⟩ := phase_bounds_of_fringe (φ := FlagContours.th (O.determination sign j) sign j u)
    (f' := fun v => fderiv ℝ (fun w => ((O.determination sign j).logarithm j w).im) (atHeight sign u v)
      Complex.I)
    (a := (O.room sign j).lower u) (b := (O.room sign j).upper u)
    (fun v hv => FlagContours.th_hasDerivAt _ sign j (O.domain_inside sign j (hmem v hv)))
    (fun v hv => by
      have := O.angular_speed sign j j (atHeight sign u v) le_rfl (hmem v hv)
      rw [FlagContours.atHeight_re] at this
      exact this)
    hΛ he0 herrO hεO hεΛ hg ⟨hlow, hup⟩ hcollar (O.collar_width_quarter sign j u hst) hcos
    hphase.1 hphase.2 (fun v hv hzero => by
      have hvI : v ∈ Ioo ((O.room sign j).lower u) ((O.room sign j).upper u) :=
        ⟨hg.1.trans_le hv.1, hv.2.trans_lt hup⟩
      have hposv := scale_re_pos_belowSide O (hmem v hvI)
        (by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.2.trans hside)
      have hre : ((O.determination sign j).scale j (atHeight sign u v)).re =
          Real.exp ((O.determination sign j).logarithm j (atHeight sign u v)).re *
            Real.cos (FlagContours.th (O.determination sign j) sign j u v) :=
        FlagContours.exp_lg_re _ sign j u v
      rw [hre, hzero, mul_zero] at hposv
      exact lt_irrefl 0 hposv)
  -- the same phase on the second geometry at the point
  have hthS : FlagContours.th (S.determination sign j) sign j u h =
      FlagContours.th (O.determination sign j) sign j u h := by
    unfold FlagContours.th FlagContours.lg
    rw [same]
  -- the second geometry along its own vertical line
  have hstS : (S.room sign j).start < u := by simpa only [FlagContours.atHeight_re] using hzS.1
  have hhS : h ∈ Ioo ((S.room sign j).lower u) ((S.room sign j).upper u) :=
    ⟨by simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hzS.2.1,
      by simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hzS.2.2⟩
  have hmemS : ∀ v ∈ Ioo ((S.room sign j).lower u) ((S.room sign j).upper u),
      atHeight sign u v ∈ (S.room sign j).domain := fun v hv =>
    ⟨by rw [FlagContours.atHeight_re]; exact hstS,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.1,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.2⟩
  have hordS := (S.room sign j).ordered u hstS
  have hcwS := (S.room sign j).collar_positive u hstS
  have hswS := (S.room sign j).side_positive u hstS
  have hgS : (S.room sign j).good u ∈ Ioo ((S.room sign j).lower u) ((S.room sign j).upper u) :=
    ⟨by linarith [hordS.1], by linarith [hordS.2.1, hordS.2.2]⟩
  have hΛS : 0 < P'.rate j u := S.rates_positive sign j u hstS
  have hcosS : Real.cos (FlagContours.th (S.determination sign j) sign j u ((S.room sign j).good u)) =
      S.epsilon j / P'.rate j u := by
    rw [cos_th_eq'']
    exact S.good_equation sign j u hstS
  have hphaseS := S.good_phase sign j u hstS
  have hεS : 0 < S.epsilon j := S.epsilon_positive j
  have hchS : Real.cos (FlagContours.th (S.determination sign j) sign j u h) ≤ S.epsilon j / P'.rate j u / 2 := by
    rw [hthS]
    have h1 : O.epsilon j / (4 * P.rate j u) = O.epsilon j / P.rate j u / 4 := by ring
    have hq : 0 < O.epsilon j / P.rate j u := div_pos hεO hΛ
    rw [h1] at hcosh
    nlinarith [mul_nonneg (sub_nonneg.2 herrO) hq.le]
  have hwS : (S.room sign j).collarWidth u ≤ S.epsilon j / (4 * P'.rate j u ^ 2) :=
    S.collar_width_quarter sign j u hstS
  exact above_collar_of_cos (φ := FlagContours.th (S.determination sign j) sign j u)
    (f' := fun v => fderiv ℝ (fun w => ((S.determination sign j).logarithm j w).im) (atHeight sign u v)
      Complex.I)
    (fun v hv => FlagContours.th_hasDerivAt _ sign j (S.domain_inside sign j (hmemS v hv)))
    (fun v hv => by
      have := S.angular_speed sign j j (atHeight sign u v) le_rfl (hmemS v hv)
      rw [FlagContours.atHeight_re] at this
      exact this)
    hΛS (S.error.nonnegative u) herrS hεS hgS hhS hcosS hphaseS
    ⟨by rw [hthS]; exact hpos.le, by rw [hthS]; linarith [Real.pi_pos]⟩ hchS hwS

#print axioms above_collar_at_point
#print axioms phase_bounds_of_fringe
#print axioms above_collar_of_cos

end Hilbert16.CleanRoom

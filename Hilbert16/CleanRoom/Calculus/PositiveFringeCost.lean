import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.FlagContours.Slice
/-! # The band scale on the fringe against the join cost

On the fringe of a band, where the flag errors are at most one tenth, the real part of the band scale is at most twice
the angle times the join cost. The band phase has cosine `ε_j / Λ_j` on the good contour and moves at speed
`Λ_j (1 ± e)`; the collar is at most `ε_j / (4 Λ_j ^ 2)` wide; at or below the side the band scale has positive real
part, so the phase stays below `π / 2` there. The constant `2` does not depend on the geometry. In a controlled family
one logarithm threshold puts the targets where the common flag error is at most one tenth, since the smallest
reference logarithm is `exp u`.
Source: `02-flags.tex:581–634`; `04-calculus.tex:528–533`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

/-- A phase which has cosine `ε / Λ` at `g`, lies in `(0, π / 2)` there, moves at speed `Λ (1 ± e)` and has nonzero
cosine between `g` and `h` has cosine at most `ε / Λ + (1 + e) ε / (4 Λ)` at a height `h` above `g - w`, when
`w ≤ ε / (4 Λ ^ 2)`. -/
theorem phase_cos_le {φ f' : ℝ → ℝ} {a b g h w Λ e ε : ℝ}
    (hder : ∀ v ∈ Ioo a b, HasDerivAt φ (f' v) v)
    (hspeed : ∀ v ∈ Ioo a b, |f' v - Λ| ≤ e * Λ)
    (hΛ : 0 < Λ) (he0 : 0 ≤ e) (he : e ≤ 1) (hε : 0 < ε)
    (hg : g ∈ Ioo a b) (hh : h ∈ Ioo a b) (hcollar : g - w < h) (hquarter : w ≤ ε / (4 * Λ ^ 2))
    (hcos : Real.cos (φ g) = ε / Λ) (hpos : 0 < φ g) (hlt : φ g < Real.pi / 2)
    (nonzero : ∀ v ∈ Icc g h, Real.cos (φ v) ≠ 0) :
    Real.cos (φ h) ≤ ε / Λ + (1 + e) * (ε / (4 * Λ)) := by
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
  have hq : 0 < ε / (4 * Λ) := div_pos hε (by linarith)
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
    have h7 : φ g - φ h ≤ (1 + e) * Λ * (g - h) := by
      have : (1 + e) * Λ * (g - h) = (1 + e) * Λ * g - (1 + e) * Λ * h := by ring
      linarith
    have h8 := Real.abs_cos_sub_cos_le (φ h) (φ g)
    rw [abs_of_nonpos (by linarith : φ h - φ g ≤ 0)] at h8
    have h9 := (abs_le.1 h8).2
    rw [hcos] at h9
    linarith
  · have h1 : φ g ≤ φ h := mono hg hh hgh
    have hlt' : φ h < Real.pi / 2 := by
      by_contra hge
      push Not at hge
      have hcont : ContinuousOn φ (Icc g h) := fun v hv =>
        (hder v ⟨hg.1.trans_le hv.1, hv.2.trans_lt hh.2⟩).continuousAt.continuousWithinAt
      obtain ⟨v, hv, hφv⟩ := intermediate_value_Icc hgh hcont ⟨hlt.le, hge⟩
      exact nonzero v hv (by rw [hφv, Real.cos_pi_div_two])
    have h2 := Real.cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith [Real.pi_pos]) h1
    rw [hcos] at h2
    have h3 : 0 ≤ (1 + e) * (ε / (4 * Λ)) := mul_nonneg (by linarith) hq.le
    linarith

/-- The band scale has positive real part at or below the side. Source: `02-flags.tex:602–634`. -/
theorem scale_re_pos_belowSide (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) (below : signedHeight sign z ≤ (G.room sign j).side z.re) :
    0 < ((G.determination sign j).scale j z).re := by
  have hst : (G.room sign j).start < z.re := hz.1
  have buffer := G.inward_buffer sign j z hz below
  have later : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hji : j ≤ i := (Finset.mem_filter.mp hi).2.le
    have hb := G.retained_buffer sign j i z hji hz
    have href := G.reference_positive sign j i z.re hst
    have hpos : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
      div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
    linarith
  have own : 0 < P.scale j z.re / (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) := by
    have href := G.reference_positive sign j j z.re hst
    exact div_pos (Real.exp_pos _)
      (mul_pos G.constant_positive (Real.rpow_pos_of_pos (by linarith) _))
  have := mul_nonneg G.sideWeight_positive.le later
  linarith

private theorem cos_th_eq (L : BandDetermination P) (sign : Bool) (j : Fin m) (u v : ℝ) :
    Real.cos (FlagContours.th L sign j u v) = Real.cos ((L.logarithm j (atHeight sign u v)).im) := by
  unfold FlagContours.th FlagContours.lg
  cases sign <;> simp [lateralSign, Real.cos_neg]

private theorem scale_re_atHeight (L : BandDetermination P) (sign : Bool) (j : Fin m) (u v : ℝ) :
    (L.scale j (atHeight sign u v)).re =
      Real.exp (L.logarithm j (atHeight sign u v)).re * Real.cos (FlagContours.th L sign j u v) :=
  FlagContours.exp_lg_re L sign j u v

/-- On the fringe of a band, at a point of signed height `h` where the flag error is at most one tenth, the real part
of the band scale is at most twice the angle times the join cost. Source: `02-flags.tex:581–634`;
`04-calculus.tex:528–533`. -/
theorem fringe_scale_re_le_atHeight (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u h : ℝ}
    (hz : atHeight sign u h ∈ (G.room sign j).fringe) (he : G.error.value u ≤ 1 / 10) :
    ((G.determination sign j).scale j (atHeight sign u h)).re ≤ 2 * G.epsilon j * P.joinCost j u := by
  have hst : (G.room sign j).start < u := by simpa only [FlagContours.atHeight_re] using hz.1.1
  have hlow : (G.room sign j).lower u < h := by
    simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hz.1.2.1
  have hup : h < (G.room sign j).upper u := by
    simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hz.1.2.2
  have hcollar : (G.room sign j).good u - (G.room sign j).collarWidth u < h := by
    simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hz.2.1
  have hside : h ≤ (G.room sign j).side u := by
    simpa only [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight] using hz.2.2
  have hord := (G.room sign j).ordered u hst
  have hcw := (G.room sign j).collar_positive u hst
  have hsw := (G.room sign j).side_positive u hst
  have hΛ : 0 < P.rate j u := G.rates_positive sign j u hst
  have hε : 0 < G.epsilon j := G.epsilon_positive j
  have he0 : 0 ≤ G.error.value u := G.error.nonnegative u
  have hmem : ∀ v ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u),
      atHeight sign u v ∈ (G.room sign j).domain := fun v hv =>
    ⟨by rw [FlagContours.atHeight_re]; exact hst,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.1,
      by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.2⟩
  have hg : (G.room sign j).good u ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u) :=
    ⟨by linarith [hord.1], by linarith [hord.2.1, hord.2.2]⟩
  have hphase := G.good_phase sign j u hst
  have hcos : Real.cos (FlagContours.th (G.determination sign j) sign j u ((G.room sign j).good u)) =
      G.epsilon j / P.rate j u := by
    rw [cos_th_eq]
    exact G.good_equation sign j u hst
  have bound := phase_cos_le (φ := FlagContours.th (G.determination sign j) sign j u)
    (f' := fun v => fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im) (atHeight sign u v)
      Complex.I)
    (a := (G.room sign j).lower u) (b := (G.room sign j).upper u)
    (fun v hv => FlagContours.th_hasDerivAt _ sign j (G.domain_inside sign j (hmem v hv)))
    (fun v hv => by
      have := G.angular_speed sign j j (atHeight sign u v) le_rfl (hmem v hv)
      rw [FlagContours.atHeight_re] at this
      exact this)
    hΛ he0 (by linarith) hε hg ⟨hlow, hup⟩ hcollar (G.collar_width_quarter sign j u hst) hcos
    hphase.1 hphase.2 (fun v hv hzero => by
      have hvI : v ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u) :=
        ⟨hg.1.trans_le hv.1, hv.2.trans_lt hup⟩
      have hpos := scale_re_pos_belowSide G (hmem v hvI)
        (by rw [FlagContours.atHeight_re, FlagContours.signedHeight_atHeight]; exact hv.2.trans hside)
      rw [scale_re_atHeight, hzero, mul_zero] at hpos
      exact lt_irrefl 0 hpos)
  have hreal := G.angular_real sign j j (atHeight sign u h) le_rfl hz.1
  rw [FlagContours.atHeight_re] at hreal
  have hre : ((G.determination sign j).logarithm j (atHeight sign u h)).re ≤
      P.referenceLog j u + G.error.value u := by
    linarith [(abs_le.1 hreal).2]
  have hS : 0 < P.scale j u := Real.exp_pos _
  have hexp : Real.exp ((G.determination sign j).logarithm j (atHeight sign u h)).re ≤
      P.scale j u * (6 / 5) := by
    have h1 : Real.exp (G.error.value u) ≤ 6 / 5 := by
      have := Real.abs_exp_sub_one_le (x := G.error.value u) (by rw [abs_of_nonneg he0]; linarith)
      rw [abs_of_nonneg he0] at this
      linarith [(abs_le.1 this).2]
    calc Real.exp ((G.determination sign j).logarithm j (atHeight sign u h)).re
        ≤ Real.exp (P.referenceLog j u + G.error.value u) := Real.exp_le_exp.mpr hre
      _ = P.scale j u * Real.exp (G.error.value u) := by rw [Real.exp_add, FreePath.scale]
      _ ≤ P.scale j u * (6 / 5) := mul_le_mul_of_nonneg_left h1 hS.le
  have hq : 0 < G.epsilon j / P.rate j u := div_pos hε hΛ
  have hcosh : Real.cos (FlagContours.th (G.determination sign j) sign j u h) ≤
      G.epsilon j / P.rate j u * (51 / 40) := by
    have h1 : G.epsilon j / (4 * P.rate j u) = G.epsilon j / P.rate j u / 4 := by
      field_simp
    rw [h1] at bound
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 10 - G.error.value u) hq.le]
  rw [scale_re_atHeight]
  have hjoin : 2 * G.epsilon j * P.joinCost j u = 2 * P.scale j u * (G.epsilon j / P.rate j u) := by
    unfold FreePath.joinCost
    ring
  rw [hjoin]
  rcases le_or_gt (Real.cos (FlagContours.th (G.determination sign j) sign j u h)) 0 with hc | hc
  · nlinarith [mul_nonneg (Real.exp_pos ((G.determination sign j).logarithm j (atHeight sign u h)).re).le
      (neg_nonneg.mpr hc), mul_pos hS hq]
  · refine (mul_le_mul hexp hcosh hc.le (mul_pos hS (by norm_num)).le).trans ?_
    nlinarith [mul_pos hS hq]

/-- On the fringe of a band, where the flag error is at most one tenth, the real part of the band scale is at most
twice the angle times the join cost. Source: `02-flags.tex:581–634`; `04-calculus.tex:528–533`. -/
theorem fringe_scale_re_le (G : AngularGeometry P) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (G.room sign j).fringe) (he : G.error.value z.re ≤ 1 / 10) :
    ((G.determination sign j).scale j z).re ≤ 2 * G.epsilon j * P.joinCost j z.re := by
  have key := fringe_scale_re_le_atHeight G sign j (u := z.re) (h := signedHeight sign z)
    (by rwa [FlagContours.atHeight_signedHeight]) he
  rwa [FlagContours.atHeight_signedHeight] at key

/-- In a controlled family one logarithm threshold puts the fringe points of the forward range where the real part of
the band scale is at most twice the angle times the join cost: the smallest reference logarithm is `exp u`, and the
common flag error is at most one tenth far out. Source: `02-flags.tex:288–336,581–634`; `04-calculus.tex:50–54,528–533`.
-/
theorem exists_far_fringe_scale_re_le {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).fringe →
      (A.test i).workingAnchor - R.backstep ≤ z.re → H.Ready (A.test i).path z.re →
      (((A.test i).geometry.determination sign j).scale j z).re ≤
        2 * (A.test i).geometry.epsilon j * (A.test i).path.joinCost j z.re := by
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact ⟨⟨[]⟩, fun e he => by simp at he, fun i sign j => j.elim0⟩
  let s : Fin m := ⟨m - 1, by omega⟩
  refine ⟨⟨[(RateExpression.logarithm s, Real.exp U)]⟩, fun e he => ?_, fun i sign j z hz hback ready => ?_⟩
  · rw [List.mem_singleton] at he
    subst he
    exact Or.inl ⟨s, rfl⟩
  have h1 := ready _ (List.mem_singleton_self _)
  change Real.exp U ≤ (A.test i).path.referenceLog s z.re at h1
  have hsmall : (A.test i).path.smallestNode = s := by
    have := (A.test i).path.smallest_last
    exact Fin.ext (by simp only [s]; omega)
  have hstart : (A.test i).path.start < z.re := by
    have := hz.1.1
    rw [(A.test i).geometry.common_start sign j] at this
    exact lt_of_le_of_lt (A.test i).geometry.path_start this
  rw [← hsmall, (A.test i).path.smallest_log z.re hstart] at h1
  have hU' : U ≤ z.re := Real.exp_le_exp.mp h1
  exact fringe_scale_re_le (A.test i).geometry sign j hz
    ((A.geometry_error_bound i z.re hback).trans (hU z.re hU').le)

#print axioms phase_cos_le
#print axioms scale_re_pos_belowSide
#print axioms fringe_scale_re_le
#print axioms exists_far_fringe_scale_re_le

end Hilbert16.CleanRoom

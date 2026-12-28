import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.SideDeriv
import Hilbert16.FlagContours.Slice
/-! # A quantitative slope of the side barrier near the vertical direction -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint Hilbert16.FlagContours

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

/-- Pointwise derivative bound for the real part of the side barrier along a signed vertical
line: at a point of the window it has a derivative at most `-(exp f Λ / 2)`. The derivative
is the sum of the own term, the later terms and the margin term, bounded separately. -/
private theorem barrier_hasDerivAt_le_half (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε2 : ε ≤ 1 / 2)
    (hεh : εmin ≤ 1 / 2) (hε0 : 0 ≤ ε) (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K)
    (hK4 : K ≤ 4) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) (hs0 : 0 ≤ s)
    (hθ : th (D σ j) σ j u s ≤ Real.pi / 2)
    (hcos : Real.cos (th (D σ j) σ j u s) ≤ ε / (2 * P.rate j u)) :
    ∃ d, HasDerivAt (fun t => ((D σ j).barrier j w K (atHeight σ u t)).re) d s ∧
      d ≤ -(Real.exp (P.referenceLog j u) * P.rate j u / 2) := by
  have hr := in_range hR hw hs
  have hmem := mem_det H σ j hR.start_lt hr
  have hslit : lg (D σ j) σ j u s ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have := rl_ge hR hw σ j hs; rw [rl] at this; linarith
  refine ⟨_, barrier_hasDerivAt (D σ j) σ j w K hmem hslit, ?_⟩
  have hown := own_deriv_le hR hC hP hw hwt hε2 hεh σ j hs hs0 hθ hε0 hcos
  have hmar := abs_le.1 (margin_deriv_le hR hC hP hw hwt hεh σ j hK2 hK4 hs)
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos j
  set X := Real.exp (P.referenceLog j u) * P.rate j u with hX
  have hX0 : 0 < X := by rw [hX]; exact mul_pos (Real.exp_pos _) (hR.rate_pos' j)
  have hsum : -(X / 300) ≤ w * ∑ i ∈ Finset.univ.filter (j < ·),
      (Complex.exp (lg (D σ j) σ i u s) * dlg (D σ j) σ i u s).re := by
    rw [Finset.mul_sum]
    calc -(X / 300) ≤ ((Finset.univ.filter (j < ·)).card : ℝ) * (-X / (300 * m)) := by
          have hc := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
          rw [Finset.card_univ, Fintype.card_fin] at hc
          have hc' : ((Finset.univ.filter (j < ·)).card : ℝ) ≤ m := by exact_mod_cast hc
          have : -X / (300 * m) ≤ 0 := by
            apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
          calc -(X / 300) = (m : ℝ) * (-X / (300 * m)) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonpos_right hc' this
      _ = ∑ _i ∈ Finset.univ.filter (j < ·), -X / (300 * m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          have := later_deriv_ge hR hC hP hw hwt hε2 hεh hε0 σ (Finset.mem_filter.1 hi).2 hs hs0
            hθ hcos
          rwa [← hX] at this
  linarith

/-- A quantitative form of `Hilbert16.FlagContours.barrier_strictAntiOn`: on a vertical window
between the level `ε/(2Λ_j)` and the vertical direction, the real part of the side barrier
decreases at least at the rate `exp (f_j u) Λ_j(u) / 2`.

Proof sketch. Pointwise: as in `barrier_deriv_neg` (FlagContours/SideDeriv.lean:408–446), at every
`t ∈ Icc a b` the function `t ↦ Re barrier (atHeight σ u t)` has the derivative of
`barrier_hasDerivAt` (SideDeriv.lean:36), whose three parts satisfy `own ≤ -(19/20) X`
(`own_deriv_le`), `-X/300 ≤ w Σ later` (the `hsum` step, from `later_deriv_ge`) and
`|margin part| ≤ X/1000` (`margin_deriv_le`), with `X = exp (f_j u) Λ_j(u)`; hence the derivative
is at most `-(19/20 - 1/300 - 1/1000) X ≤ -X/2`. Conclude with the mean value inequality on
`Icc a b` (e.g. `Convex.image_sub_le_mul_sub_of_deriv_le` for `g t := Re barrier + X t / 2`,
or `image_le_of_deriv_right_le_deriv_boundary`), using `HasDerivAt` at every point of `Icc a b`
for continuity and the derivative bound on the interior. -/
theorem barrier_re_le_sub_slope (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε2 : ε ≤ 1 / 2)
    (hεh : εmin ≤ 1 / 2) (hε0 : 0 ≤ ε) (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K)
    (hK4 : K ≤ 4) {a b : ℝ} (hab : a ≤ b)
    (hwin : ∀ t ∈ Icc a b, |t| ≤ 2 / P.rate j u ∧ 0 ≤ t ∧
      th (D σ j) σ j u t ≤ Real.pi / 2 ∧
      Real.cos (th (D σ j) σ j u t) ≤ ε / (2 * P.rate j u)) :
    ((D σ j).barrier j w K (atHeight σ u b)).re ≤
      ((D σ j).barrier j w K (atHeight σ u a)).re -
        Real.exp (P.referenceLog j u) * P.rate j u / 2 * (b - a) := by
  have hpt : ∀ x ∈ Icc a b, ∃ d,
      HasDerivAt (fun t => ((D σ j).barrier j w K (atHeight σ u t)).re) d x ∧
        d ≤ -(Real.exp (P.referenceLog j u) * P.rate j u / 2) := by
    intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hwin x hx
    exact barrier_hasDerivAt_le_half hR hC hP hw hwt hε2 hεh hε0 σ j hK2 hK4 h1 h2 h3 h4
  have hcont : ContinuousOn (fun t => ((D σ j).barrier j w K (atHeight σ u t)).re) (Icc a b) := by
    intro x hx
    obtain ⟨d, hd, -⟩ := hpt x hx
    exact hd.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t => ((D σ j).barrier j w K (atHeight σ u t)).re)
      (interior (Icc a b)) := by
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨d, hd, -⟩ := hpt x (Ioo_subset_Icc_self hx)
    exact hd.differentiableAt.differentiableWithinAt
  have hbound : ∀ x ∈ interior (Icc a b),
      deriv (fun t => ((D σ j).barrier j w K (atHeight σ u t)).re) x ≤
        -(Real.exp (P.referenceLog j u) * P.rate j u / 2) := by
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨d, hd, hle⟩ := hpt x (Ioo_subset_Icc_self hx)
    rw [hd.deriv]; exact hle
  have key : ((D σ j).barrier j w K (atHeight σ u b)).re -
      ((D σ j).barrier j w K (atHeight σ u a)).re ≤
        -(Real.exp (P.referenceLog j u) * P.rate j u / 2) * (b - a) :=
    (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont hdiff hbound a ⟨le_refl a, hab⟩
      b ⟨hab, le_refl b⟩ hab
  linarith

end Hilbert16.OneRateLayers.PathSupply

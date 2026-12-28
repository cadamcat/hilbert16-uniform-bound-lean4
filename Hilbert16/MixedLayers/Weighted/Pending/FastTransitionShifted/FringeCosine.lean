import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
/-!
# The cosine of the own phase on a fringe
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint

/-- A real function whose derivative lies in `[lo, hi]` on a closed interval changes between
the endpoints at a rate between `lo` and `hi`: the mean value bound. -/
private theorem fringe_cos_slope_bounds {f f' : ℝ → ℝ} {a b lo hi : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hlo : ∀ x ∈ Set.Icc a b, lo ≤ f' x) (hhi : ∀ x ∈ Set.Icc a b, f' x ≤ hi) :
    lo * (b - a) ≤ f b - f a ∧ f b - f a ≤ hi * (b - a) := by
  have hh : ∀ x ∈ Set.Icc a b, HasDerivWithinAt (fun y => f y - (lo + hi) / 2 * y)
      (f' x - (lo + hi) / 2) (Set.Icc a b) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => (lo + hi) / 2 * y) ((lo + hi) / 2) x := by
      simpa using (hasDerivAt_id x).const_mul ((lo + hi) / 2)
    exact ((hd x hx).sub h1).hasDerivWithinAt
  have hbd : ∀ x ∈ Set.Ico a b, ‖f' x - (lo + hi) / 2‖ ≤ (hi - lo) / 2 := by
    intro x hx
    have hx' : x ∈ Set.Icc a b := Set.Ico_subset_Icc_self hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hlo x hx', hhi x hx']
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hh hbd b ⟨hab, le_refl b⟩
  rw [Real.norm_eq_abs, abs_le] at key
  constructor <;> linarith [key.1, key.2]

/-- The sine is at most twice its argument in absolute value. -/
private theorem fringe_cos_abs_sin_le (t : ℝ) : |Real.sin t| ≤ 2 * |t| := by
  rcases le_total |t| 1 with ht | ht
  · have hb := abs_le.mp (Real.sin_bound ht)
    have h0 : 0 ≤ |t| := abs_nonneg t
    have h3 : |t ^ 3| ≤ |t| := by
      rw [abs_pow]
      exact pow_le_of_le_one h0 ht (by norm_num)
    have h5 : |t| ^ 5 / 100 ≤ |t| / 100 := by
      have := pow_le_of_le_one h0 ht (by norm_num : (5 : ℕ) ≠ 0)
      linarith
    have h3' := abs_le.mp h3
    have ht1 := neg_abs_le t
    have ht2 := le_abs_self t
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  · linarith [Real.abs_sin_le_one t, abs_nonneg t]

/- Proof sketch. Write `u := z.re`, `s := lateralSign sign` (`s * s = 1`), `Λ := P.rate j u` (`0 < Λ`:
`G.rates_positive`, start from `hz.1.1`), `φ w := ((G.determination sign j).logarithm j w).im` and
`h t := φ (atHeight sign u t)`.
1. `atHeight sign u (signedHeight sign z) = z` (`Complex.ext`, `s * s = 1`); for `lower u < t < upper u` the point
   `atHeight sign u t` lies in `(G.room sign j).domain` (its real part is `u`, its signed height `t`), hence in the open
   determination domain (`G.domain_inside`), where `φ` is `ContDiffOn ℝ ⊤` (`logarithm_smooth`, `Complex.imCLM`), so
   differentiable at that point; chain rule with `d/dt atHeight sign u t = I * s`:
   `HasDerivAt h (s * fderiv ℝ φ (atHeight sign u t) I) t` (linearity of the derivative in the direction).
   `G.angular_speed sign j j _ le_rfl` with `herr` gives `3 Λ / 4 ≤ s * h' t ≤ 5 Λ / 4`.
2. The good height `t_g := good u` and `t_z := signedHeight sign z` both lie in `(lower u, upper u)`
   (`hz.1.2`; `G.room … .ordered`, `collar_positive`, `side_positive`). Mean value theorem
   (`exists_hasDerivAt_eq_slope`) for `t ↦ s * h t` between `t_g` and `t_z` (when they differ).
3. `G.good_equation`: `cos (h t_g) = ε_j / Λ`; `G.good_phase`: `0 < s * h t_g < π / 2`.
   Case `t_g ≤ t_z`: `s * h t_g ≤ s * h t_z = s * φ z < π / 2` (`hprin`), and `cos` is antitone on `[0, π]`
   (`Real.cos_le_cos_of_nonneg_of_le_pi`), so `cos (φ z) = cos (s φ z) ≤ cos (s h t_g) = ε_j / Λ`.
   Case `t_z < t_g`: `t_g - t_z < collarWidth u` (`hz.2.1`) `≤ ε_j / (4 Λ²)` (`G.collar_width_quarter`), so
   `|s φ z - s h t_g| ≤ (5 Λ / 4) ε_j / (4 Λ²)`; `cos` is `1`-Lipschitz (`Real.abs_cos_sub_cos_le` or the mean value
   bound), so `cos (φ z) ≤ ε_j / Λ + 5 ε_j / (16 Λ) ≤ 2 ε_j / Λ` (`G.epsilon_positive`). `cos (s x) = cos x` for
   `s = ± 1` (`Real.cos_neg`). -/
/-- On the fringe of band `j` the cosine of the own phase is at most twice its value `ε_j / Λ_j` on the good contour:
the phase increases with the height at the speed `Λ_j (1 + O(error))`, below the good contour the fringe reaches only
the collar of width at most `ε_j / (4 Λ_j²)`, and above it the phase stays below `π / 2`. -/
theorem fringe_cos_phase_le {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).fringe)
    (herr : G.error.value z.re ≤ 1 / 4)
    (hprin : ((G.determination sign j).logarithm j z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos ((G.determination sign j).logarithm j z).im ≤ 2 * G.epsilon j / P.rate j z.re := by
  have hs2 : lateralSign sign * lateralSign sign = 1 := by
    cases sign <;> simp [lateralSign]
  have hcos : ∀ x : ℝ, Real.cos (lateralSign sign * x) = Real.cos x := by
    intro x
    cases sign <;> simp [lateralSign]
  have hstart : (G.room sign j).start < z.re := hz.1.1
  have hsz_low : (G.room sign j).lower z.re < signedHeight sign z := hz.1.2.1
  have hsz_up : signedHeight sign z < (G.room sign j).upper z.re := hz.1.2.2
  have hsz_fr : (G.room sign j).good z.re - (G.room sign j).collarWidth z.re <
      signedHeight sign z := hz.2.1
  have hord := (G.room sign j).ordered z.re hstart
  have hcol := (G.room sign j).collar_positive z.re hstart
  have hside := (G.room sign j).side_positive z.re hstart
  have hgood_low : (G.room sign j).lower z.re < (G.room sign j).good z.re := by
    linarith [hord.1]
  have hgood_up : (G.room sign j).good z.re < (G.room sign j).upper z.re := by
    linarith [hord.2.1, hord.2.2]
  have hΛ : 0 < P.rate j z.re := G.rates_positive sign j z.re hstart
  have hΛne : P.rate j z.re ≠ 0 := ne_of_gt hΛ
  have hε : 0 < G.epsilon j := G.epsilon_positive j
  have hq : 0 < G.epsilon j / P.rate j z.re := div_pos hε hΛ
  have hgeq := G.good_equation sign j z.re hstart
  have hgph := G.good_phase sign j z.re hstart
  have hquarter := G.collar_width_quarter sign j z.re hstart
  -- the signed own phase `g σ` along the horizontal line through `z.re`, at signed height `σ`
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ τ : ℝ,
      g τ = lateralSign sign * ((G.determination sign j).logarithm j (atHeight sign z.re τ)).im :=
    ⟨fun τ => lateralSign sign * ((G.determination sign j).logarithm j (atHeight sign z.re τ)).im,
      fun τ => rfl⟩
  have hgfun : g = fun τ : ℝ =>
      lateralSign sign * ((G.determination sign j).logarithm j (atHeight sign z.re τ)).im :=
    funext hg
  have hre : ∀ τ : ℝ, (atHeight sign z.re τ).re = z.re := fun τ => by simp [atHeight]
  have him : ∀ τ : ℝ, (atHeight sign z.re τ).im = lateralSign sign * τ :=
    fun τ => by simp [atHeight]
  have hsig : ∀ τ : ℝ, signedHeight sign (atHeight sign z.re τ) = τ := by
    intro τ
    unfold signedHeight
    rw [him, ← mul_assoc, hs2, one_mul]
  have hatz : atHeight sign z.re (signedHeight sign z) = z := by
    apply Complex.ext
    · rw [hre]
    · rw [him]
      unfold signedHeight
      rw [← mul_assoc, hs2, one_mul]
  have hline : ∀ τ : ℝ, (G.room sign j).lower z.re < τ → τ < (G.room sign j).upper z.re →
      atHeight sign z.re τ ∈ (G.room sign j).domain := by
    intro τ hl1 hl2
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]; exact hstart
    · rw [hre, hsig]; exact hl1
    · rw [hre, hsig]; exact hl2
  -- the angular speed of the own phase, in the signed height variable
  have hbd : ∀ τ : ℝ, (G.room sign j).lower z.re < τ → τ < (G.room sign j).upper z.re →
      3 / 4 * P.rate j z.re ≤
        fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
          (atHeight sign z.re τ) Complex.I ∧
      fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
          (atHeight sign z.re τ) Complex.I ≤ 5 / 4 * P.rate j z.re := by
    intro τ hl1 hl2
    have h := G.angular_speed sign j j (atHeight sign z.re τ) (le_refl j) (hline τ hl1 hl2)
    rw [hre] at h
    have herr' : G.error.value z.re * P.rate j z.re ≤ 1 / 4 * P.rate j z.re :=
      mul_le_mul_of_nonneg_right herr hΛ.le
    have habs := abs_le.mp h
    constructor <;> linarith [habs.1, habs.2]
  -- `g` has that derivative
  have hderiv : ∀ τ : ℝ, (G.room sign j).lower z.re < τ → τ < (G.room sign j).upper z.re →
      HasDerivAt g (fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re τ) Complex.I) τ := by
    intro τ hl1 hl2
    have hDmem : atHeight sign z.re τ ∈ (G.determination sign j).domain :=
      G.domain_inside sign j (hline τ hl1 hl2)
    have hdiffΦ : DifferentiableAt ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re τ) := by
      have hL := ((G.determination sign j).logarithm_smooth j).contDiffAt
        ((G.determination sign j).domain_open.mem_nhds hDmem)
      have hLd := hL.differentiableAt (by simp)
      exact DifferentiableAt.comp (atHeight sign z.re τ) Complex.imCLM.differentiableAt hLd
    have hw : HasDerivAt (fun τ' : ℝ => atHeight sign z.re τ')
        (Complex.I * (lateralSign sign : ℂ)) τ := by
      have h0 : HasDerivAt (fun τ' : ℝ => lateralSign sign * τ') (lateralSign sign) τ := by
        simpa using (hasDerivAt_id τ).const_mul (lateralSign sign)
      have h0c := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ h0
      have h1c := (h0c.const_mul Complex.I).const_add (z.re : ℂ)
      simpa [atHeight, Complex.ofRealCLM_apply] using h1c
    have hc1 := hdiffΦ.hasFDerivAt.comp_hasDerivAt τ hw
    have hc2 : fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re τ) (Complex.I * (lateralSign sign : ℂ)) =
        lateralSign sign * fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
          (atHeight sign z.re τ) Complex.I := by
      rw [show Complex.I * (lateralSign sign : ℂ) = lateralSign sign • Complex.I by
        rw [Complex.real_smul, mul_comm], map_smul, smul_eq_mul]
    have hc3 := hc1.const_mul (lateralSign sign)
    rw [hc2, ← mul_assoc, hs2, one_mul] at hc3
    rw [hgfun]
    exact hc3
  -- the slope bound between two heights of the room
  have hslope : ∀ a b : ℝ, (G.room sign j).lower z.re < a → a ≤ b →
      b < (G.room sign j).upper z.re →
      3 / 4 * P.rate j z.re * (b - a) ≤ g b - g a ∧
        g b - g a ≤ 5 / 4 * P.rate j z.re * (b - a) := by
    intro a b ha hab hb
    have hin : ∀ x ∈ Set.Icc a b,
        (G.room sign j).lower z.re < x ∧ x < (G.room sign j).upper z.re :=
      fun x hx => ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
    exact fringe_cos_slope_bounds (f := g)
      (f' := fun x => fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign z.re x) Complex.I)
      (lo := 3 / 4 * P.rate j z.re) (hi := 5 / 4 * P.rate j z.re) hab
      (fun x hx => hderiv x (hin x hx).1 (hin x hx).2)
      (fun x hx => (hbd x (hin x hx).1 (hin x hx).2).1)
      (fun x hx => (hbd x (hin x hx).1 (hin x hx).2).2)
  -- values at the good height and at the point itself
  have hcos_g : Real.cos (g ((G.room sign j).good z.re)) = G.epsilon j / P.rate j z.re := by
    rw [hg, hcos]
    exact hgeq
  have hg0 : 0 ≤ g ((G.room sign j).good z.re) := by
    rw [hg]
    exact hgph.1.le
  have hgz : g (signedHeight sign z) =
      lateralSign sign * ((G.determination sign j).logarithm j z).im := by
    rw [hg, hatz]
  have hcos_z : Real.cos ((G.determination sign j).logarithm j z).im =
      Real.cos (g (signedHeight sign z)) := by
    rw [hgz, hcos]
  have hgz_lt : g (signedHeight sign z) < Real.pi / 2 := by
    rw [hgz]
    obtain ⟨hp1, hp2⟩ := hprin
    cases sign <;> simp [lateralSign] <;> linarith
  have h2eq : 2 * G.epsilon j / P.rate j z.re = 2 * (G.epsilon j / P.rate j z.re) := by ring
  rw [hcos_z, h2eq]
  rcases le_total ((G.room sign j).good z.re) (signedHeight sign z) with hle | hle
  · -- the point lies on or above the good contour, where the phase is at least its good value
    have hsl := hslope _ _ hgood_low hle hsz_up
    have h34 : 0 ≤ 3 / 4 * P.rate j z.re := by linarith
    have hmono : g ((G.room sign j).good z.re) ≤ g (signedHeight sign z) := by
      have hnn := mul_nonneg h34 (sub_nonneg.mpr hle)
      linarith [hsl.1]
    have hcm := Real.cos_le_cos_of_nonneg_of_le_pi hg0 (by linarith [Real.pi_pos]) hmono
    linarith
  · -- the point lies in the collar below the good contour
    have hsl := hslope _ _ hsz_low hle hgood_up
    have h34 : 0 ≤ 3 / 4 * P.rate j z.re := by linarith
    have hd_le : (G.room sign j).good z.re - signedHeight sign z ≤
        G.epsilon j / (4 * P.rate j z.re ^ 2) := by
      linarith
    have h5 : 5 / 4 * P.rate j z.re * ((G.room sign j).good z.re - signedHeight sign z) ≤
        5 / 4 * P.rate j z.re * (G.epsilon j / (4 * P.rate j z.re ^ 2)) :=
      mul_le_mul_of_nonneg_left hd_le (by linarith)
    have key : 5 / 4 * P.rate j z.re * (G.epsilon j / (4 * P.rate j z.re ^ 2)) =
        5 / 16 * (G.epsilon j / P.rate j z.re) := by
      field_simp
      ring
    have hlow0 : 0 ≤ g ((G.room sign j).good z.re) - g (signedHeight sign z) := by
      have hnn := mul_nonneg h34 (sub_nonneg.mpr hle)
      linarith [hsl.1]
    have hup5 : g ((G.room sign j).good z.re) - g (signedHeight sign z) ≤
        5 / 16 * (G.epsilon j / P.rate j z.re) := by
      linarith [hsl.2]
    -- `cos` is 1-Lipschitz up to the factor 2 from `cos x - cos y = -2 sin((x+y)/2) sin((x-y)/2)`
    have hcs := Real.cos_sub_cos (g ((G.room sign j).good z.re)) (g (signedHeight sign z))
    have hsA := Real.abs_sin_le_one ((g ((G.room sign j).good z.re) + g (signedHeight sign z)) / 2)
    have hsB := fringe_cos_abs_sin_le ((g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2)
    have hdabs : |(g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2| =
        (g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2 :=
      abs_of_nonneg (by linarith)
    have hprod : |Real.sin ((g ((G.room sign j).good z.re) + g (signedHeight sign z)) / 2) *
        Real.sin ((g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2)| ≤
        |Real.sin ((g ((G.room sign j).good z.re) - g (signedHeight sign z)) / 2)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hsA
    have hself := le_abs_self (Real.sin ((g ((G.room sign j).good z.re) +
        g (signedHeight sign z)) / 2) * Real.sin ((g ((G.room sign j).good z.re) -
        g (signedHeight sign z)) / 2))
    linarith

end Hilbert16.MixedLayers

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Liouville
import Hilbert16.AdditivePrimitives.PolydiscCauchy
/-!
# State power series with analytic coefficients
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Metric

private lemma norm_fderiv_le_of_analytic_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {s : Set E} {f : E → ℂ} (hf : AnalyticOnNhd ℂ f s)
    {x₀ : E} {r B : ℝ} (hr : 0 < r) (hball : closedBall x₀ (2 * r) ⊆ s)
    (hB : ∀ x ∈ s, ‖f x‖ ≤ B) :
    ∀ x ∈ ball x₀ r, ‖fderiv ℂ f x‖ ≤ B / r := by
  have hB0 : 0 ≤ B := by
    have hx₀ : x₀ ∈ closedBall x₀ (2 * r) := by
      rw [mem_closedBall, dist_self]
      positivity
    exact (norm_nonneg (f x₀)).trans (hB x₀ (hball hx₀))
  intro x hx
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hB0 hr.le)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  let R : ℝ := r / ‖v‖
  have hR : 0 < R := div_pos hr (norm_pos_iff.mpr hv)
  have hcurve (t : ℂ) (ht : t ∈ closure (ball (0 : ℂ) R)) :
      x + t • v ∈ s := by
    apply hball
    rw [mem_closedBall, dist_eq_norm]
    have ht' : ‖t‖ ≤ R := by
      rw [closure_ball _ hR.ne', mem_closedBall, dist_zero_right] at ht
      exact ht
    have htv : ‖t • v‖ ≤ r := by
      rw [norm_smul]
      calc
        ‖t‖ * ‖v‖ ≤ R * ‖v‖ := mul_le_mul_of_nonneg_right ht' (norm_nonneg v)
        _ = r := by dsimp [R]; field_simp [ne_of_gt (norm_pos_iff.mpr hv)]
    calc
      ‖x + t • v - x₀‖ = dist (x + t • v) x₀ := by rw [dist_eq_norm]
      _ ≤ dist (x + t • v) x + dist x x₀ := dist_triangle _ _ _
      _ = ‖t • v‖ + dist x x₀ := by simp [dist_eq_norm, norm_sub_rev]
      _ ≤ r + r := add_le_add htv hx.le
      _ = 2 * r := by ring
  let g : ℂ → ℂ := fun t => f (x + t • v)
  have hgdiffcl : DifferentiableOn ℂ g (closure (ball (0 : ℂ) R)) := by
    intro t ht
    have hinner : Differentiable ℂ (fun t : ℂ => x + t • v) := by fun_prop
    exact ((hf _ (hcurve t ht)).differentiableAt.comp t hinner.differentiableAt).differentiableWithinAt
  have hgC : DiffContOnCl ℂ g (ball (0 : ℂ) R) := hgdiffcl.diffContOnCl
  have hC : ∀ t ∈ sphere (0 : ℂ) R, ‖g t‖ ≤ B := by
    intro t ht
    have ht' : t ∈ closure (ball (0 : ℂ) R) := by
      rw [closure_ball _ hR.ne']
      exact sphere_subset_closedBall ht
    exact hB _ (hcurve t ht')
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hgC hC
  have hxS : x ∈ s := hball <| by
    rw [mem_closedBall, dist_eq_norm]
    have hx' : ‖x - x₀‖ < r := by simpa [dist_eq_norm] using hx
    nlinarith [hx', hr]
  have hinner : Differentiable ℂ (fun t : ℂ => x + t • v) := by fun_prop
  have hchain := fderiv_comp_deriv (l := f) (f := fun t : ℂ => x + t • v) (x := (0 : ℂ))
    (by simpa using (hf x hxS).differentiableAt) hinner.differentiableAt
  have hinnerderiv : deriv (fun t : ℂ => x + t • v) 0 = v := by
    rw [deriv_const_add, deriv_smul_const differentiableAt_id]
    simp
  have hchain' : deriv (f ∘ fun t : ℂ => x + t • v) 0 = fderiv ℂ f x v := by
    simpa [hinnerderiv] using hchain
  have hderiv' : ‖fderiv ℂ f x v‖ ≤ B / R := by
    rw [← hchain']
    simpa [g, Function.comp_def] using hderiv
  have hR' : B / R = (B / r) * ‖v‖ := by
    dsimp [R]
    field_simp
  rw [hR'] at hderiv'
  exact hderiv'

private lemma summable_nat_add_one_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) * q ^ n := by
  have hn : Summable fun n : ℕ => (n : ℝ) * q ^ n := by
    have h := summable_norm_pow_mul_geometric_of_norm_lt_one 1 (r := q) (by
      simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1)
    simpa [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hq0] using h
  have hg := summable_geometric_of_lt_one hq0 hq1
  convert hn.add hg using 1
  ext n
  ring

/- Proof sketch. Both sides are local, so fix `y₀` with `y₀.1 ∈ U`, `‖y₀.2‖ < ρ`, choose
`r > 0` with `closedBall y₀.1 (2 r) ⊆ U` and `ρ' < ρ` with `‖y₀.2‖ < ρ'`. On the open ball
`B = ball y₀.1 r ×ˢ ball 0 ρ'` (convex, hence preconnected) apply
`hasFDerivAt_tsum_of_isPreconnected` to the terms `y ↦ h m y.1 * y.2 ^ m`: each is
differentiable; its derivative has norm
`≤ ‖fderiv (h m) y.1‖ ρ'^m + ‖h m y.1‖ m ρ'^(m-1)`. A one-variable Cauchy estimate along
each direction (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` for
`t ↦ h m (x + t • w)`, as in Mathlib's Liouville file) gives `‖fderiv (h m) x‖ ≤ K ρ^{-m} / r`
on `ball y₀.1 r`; with `hb` both terms are bounded by a summable `C (m + 1) (ρ'/ρ)^m`.
Summability at one point is `hb` with the geometric series. So the sum is differentiable on
the open set `{y | y.1 ∈ U ∧ ‖y.2‖ < ρ}`; `E × ℂ` is finite-dimensional, so transporting along
`(Module.finBasis ℂ (E × ℂ)).equivFunL`, `Hilbert16.AdditivePrimitives.PolydiscCauchy.analyticOnNhd_of_differentiableOn_finite`
gives analyticity (as in OAI's `analyticOnNhd_of_differentiableOn_finDim`). -/
/-- A power series in an extra complex variable whose coefficients are analytic
and uniformly geometrically bounded is jointly analytic. -/
theorem analyticOnNhd_tsum_mul_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {h : ℕ → E → ℂ}
    (hh : ∀ m, AnalyticOnNhd ℂ (h m) U) {K ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ m, ∀ x ∈ U, ‖h m x‖ * ρ ^ m ≤ K) :
    AnalyticOnNhd ℂ (fun y : E × ℂ => ∑' m, h m y.1 * y.2 ^ m) {y | y.1 ∈ U ∧ ‖y.2‖ < ρ} := by
  let F : E × ℂ → ℂ := fun y => ∑' m, h m y.1 * y.2 ^ m
  let T : Set (E × ℂ) := {y | y.1 ∈ U ∧ ‖y.2‖ < ρ}
  have hT_eq : T = U ×ˢ ball (0 : ℂ) ρ := by
    ext y
    simp [T, Metric.mem_ball, dist_zero_right]
  have hTopen : IsOpen T := by
    rw [hT_eq]
    exact hU.prod isOpen_ball
  have hdiffAt : ∀ y, y ∈ T → DifferentiableAt ℂ F y := by
    intro y hy
    rcases hy with ⟨hyU, hyρ⟩
    obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hyU)
    let r : ℝ := δ / 3
    have hr : 0 < r := by dsimp [r]; linarith
    have h2rδ : 2 * r < δ := by dsimp [r]; linarith
    have hball : closedBall y.1 (2 * r) ⊆ U := by
      intro x hx
      apply hδball
      rw [mem_ball]
      have hx' : dist x y.1 ≤ 2 * r := by simpa [mem_closedBall] using hx
      exact lt_of_le_of_lt hx' h2rδ
    let s : ℝ := (‖y.2‖ + ρ) / 2
    have hs0 : 0 < s := by dsimp [s]; linarith [norm_nonneg y.2]
    have hys : ‖y.2‖ < s := by dsimp [s]; linarith
    have hsρ : s < ρ := by dsimp [s]; linarith
    let q : ℝ := s / ρ
    have hq0 : 0 < q := div_pos hs0 hρ
    have hq1 : q < 1 := (div_lt_one hρ).2 hsρ
    have hK : 0 ≤ K := by
      have h₀ : ‖h 0 y.1‖ ≤ K := by simpa using hb 0 y.1 hyU
      exact (norm_nonneg _).trans h₀
    let V : Set (E × ℂ) := ball y.1 r ×ˢ ball (0 : ℂ) s
    have hVopen : IsOpen V := isOpen_ball.prod isOpen_ball
    have hVconvex : Convex ℝ V := (convex_ball y.1 r).prod (convex_ball (0 : ℂ) s)
    have hVpre : IsPreconnected V := hVconvex.isPreconnected
    have hyV : y ∈ V := by
      exact ⟨mem_ball_self hr, by simpa [Metric.mem_ball, dist_zero_right] using hys⟩
    have hVsub : V ⊆ T := by
      rintro ⟨x, z⟩ ⟨hx, hz⟩
      refine ⟨hball ?_, ?_⟩
      · rw [mem_closedBall]
        have hx' : dist x y.1 < r := by simpa [mem_ball] using hx
        exact hx'.le.trans (by linarith)
      · have hz' : ‖z‖ < s := by simpa [Metric.mem_ball, dist_zero_right] using hz
        exact hz'.trans hsρ
    have hcoeff (m : ℕ) (x : E) (hx : x ∈ U) : ‖h m x‖ ≤ K / ρ ^ m := by
      rw [le_div_iff₀ (pow_pos hρ m)]
      exact hb m x hx
    let q₀ : ℝ := ‖y.2‖ / ρ
    have hq₀0 : 0 ≤ q₀ := by dsimp [q₀]; positivity
    have hq₀1 : q₀ < 1 := (div_lt_one hρ).2 hyρ
    have hbase : Summable fun m : ℕ => h m y.1 * y.2 ^ m := by
      apply (summable_geometric_of_lt_one hq₀0 hq₀1).mul_left K |>.of_norm_bounded
      intro m
      rw [norm_mul, norm_pow]
      calc
        ‖h m y.1‖ * ‖y.2‖ ^ m ≤ (K / ρ ^ m) * ‖y.2‖ ^ m :=
          mul_le_mul_of_nonneg_right (hcoeff m y.1 hyU) (pow_nonneg (norm_nonneg _) _)
        _ = K * q₀ ^ m := by
          dsimp [q₀]
          rw [div_pow]
          field_simp [pow_ne_zero _ hρ.ne']
    let C : ℝ := K * (1 / r + 1 / s)
    let qpowBound : ℕ → ℝ := fun m => C * ((m : ℝ) + 1) * q ^ m
    have hC : 0 ≤ C := by
      dsimp [C]
      positivity
    have hu : Summable qpowBound := by
      simpa [qpowBound, mul_assoc] using
        (summable_nat_add_one_mul_geom hq0.le hq1).mul_left C
    let dterm : ℕ → E × ℂ → (E × ℂ →L[ℂ] ℂ) := fun m w =>
      w.2 ^ m • ((fderiv ℂ (h m) w.1).comp (ContinuousLinearMap.fst ℂ E ℂ)) +
        h m w.1 • ((m • w.2 ^ (m - 1)) • ContinuousLinearMap.snd ℂ E ℂ)
    have hterm (m : ℕ) (w : E × ℂ) (hw : w ∈ V) :
        HasFDerivAt (fun y : E × ℂ => h m y.1 * y.2 ^ m) (dterm m w) w := by
      have hwT : w ∈ T := hVsub hw
      have hcoeffAt : HasFDerivAt (fun y : E × ℂ => h m y.1)
          ((fderiv ℂ (h m) w.1).comp (ContinuousLinearMap.fst ℂ E ℂ)) w := by
        have hleft := (hh m w.1 hwT.1).differentiableAt.hasFDerivAt
        have hfst : HasFDerivAt (fun y : E × ℂ => y.1)
            (ContinuousLinearMap.fst ℂ E ℂ) w :=
          (ContinuousLinearMap.fst ℂ E ℂ).hasFDerivAt
        simpa [Function.comp_def] using hleft.comp w hfst
      have hpow : HasFDerivAt (fun y : E × ℂ => y.2 ^ m)
          ((m • w.2 ^ (m - 1)) • ContinuousLinearMap.snd ℂ E ℂ) w := by
        have hsnd : HasFDerivAt (fun y : E × ℂ => y.2)
            (ContinuousLinearMap.snd ℂ E ℂ) w :=
          (ContinuousLinearMap.snd ℂ E ℂ).hasFDerivAt
        simpa using hsnd.pow m
      have hmul := hcoeffAt.mul hpow
      have hfun : (fun y : E × ℂ => h m y.1 * y.2 ^ m) =
          (fun y : E × ℂ => h m y.1) * (fun y : E × ℂ => y.2 ^ m) := by
        funext y
        rfl
      rw [hfun]
      simpa [dterm, add_comm] using hmul
    have hratio (m : ℕ) :
        (m : ℝ) * s ^ (m - 1) / ρ ^ m = ((m : ℝ) / s) * q ^ m := by
      cases m with
      | zero => simp [q]
      | succ n =>
          simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
          dsimp [q]
          field_simp [ne_of_gt hs0, ne_of_gt hρ]
          have hcancel : ρ * (s / ρ) = s := by field_simp [ne_of_gt hρ]
          rw [← mul_pow, hcancel]
    have hscale1 (m : ℕ) :
        s ^ m * ((K / ρ ^ m) / r) = (K / r) * q ^ m := by
      dsimp [q]
      field_simp [ne_of_gt hr, pow_ne_zero _ hρ.ne']
      have hcancelR : ρ * (s / ρ) = s := by field_simp [ne_of_gt hρ]
      have hpowR : ρ ^ m * (s / ρ) ^ m = s ^ m := by
        rw [← mul_pow, hcancelR]
      calc
        s ^ m * K = K * s ^ m := by ring
        _ = K * (ρ ^ m * (s / ρ) ^ m) := by rw [hpowR]
        _ = K * ρ ^ m * (s / ρ) ^ m := by ring
    have hscale2 (m : ℕ) :
        (K / ρ ^ m) * ((m : ℝ) * s ^ (m - 1)) =
          K * ((m : ℝ) / s) * q ^ m := by
      calc
        (K / ρ ^ m) * ((m : ℝ) * s ^ (m - 1)) =
            K * ((m : ℝ) * s ^ (m - 1) / ρ ^ m) := by
          field_simp [pow_ne_zero _ hρ.ne']
        _ = K * ((m : ℝ) / s * q ^ m) := by rw [hratio]
        _ = K * ((m : ℝ) / s) * q ^ m := by ring
    have hderivBound (m : ℕ) (w : E × ℂ) (hw : w ∈ V) :
        ‖dterm m w‖ ≤ qpowBound m := by
      rcases hw with ⟨hw₁, hw₂⟩
      have hwT : w ∈ T := hVsub ⟨hw₁, hw₂⟩
      have hcoeffW := hcoeff m w.1 hwT.1
      have hderivW : ‖fderiv ℂ (h m) w.1‖ ≤ (K / ρ ^ m) / r :=
        norm_fderiv_le_of_analytic_bound (hh m) hr hball (fun x hx => hcoeff m x hx)
          w.1 hw₁
      have hfst : ‖ContinuousLinearMap.fst ℂ E ℂ‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro v
        simpa using norm_fst_le v
      have hsnd : ‖ContinuousLinearMap.snd ℂ E ℂ‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro v
        simpa using norm_snd_le v
      have hcomp :
          ‖(fderiv ℂ (h m) w.1).comp (ContinuousLinearMap.fst ℂ E ℂ)‖ ≤
            (K / ρ ^ m) / r := by
        calc
          ‖(fderiv ℂ (h m) w.1).comp (ContinuousLinearMap.fst ℂ E ℂ)‖ ≤
              ‖fderiv ℂ (h m) w.1‖ * ‖ContinuousLinearMap.fst ℂ E ℂ‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℂ (h m) w.1‖ := by
            calc
              _ ≤ ‖fderiv ℂ (h m) w.1‖ * 1 :=
                mul_le_mul_of_nonneg_left hfst (norm_nonneg _)
              _ = _ := mul_one _
          _ ≤ (K / ρ ^ m) / r := hderivW
      have hwz : ‖w.2‖ ≤ s := by
        have hz : ‖w.2‖ < s := by
          simpa [Metric.mem_ball, dist_zero_right] using hw₂
        exact hz.le
      have hwzpow : ‖w.2‖ ^ m ≤ s ^ m := by gcongr
      have hwzpow' : ‖w.2‖ ^ (m - 1) ≤ s ^ (m - 1) := by gcongr
      have hfirst :
          ‖w.2 ^ m • ((fderiv ℂ (h m) w.1).comp
            (ContinuousLinearMap.fst ℂ E ℂ))‖ ≤ s ^ m * ((K / ρ ^ m) / r) := by
        rw [norm_smul, norm_pow]
        calc
          ‖w.2‖ ^ m *
              ‖(fderiv ℂ (h m) w.1).comp (ContinuousLinearMap.fst ℂ E ℂ)‖ ≤
                s ^ m * ‖(fderiv ℂ (h m) w.1).comp
                  (ContinuousLinearMap.fst ℂ E ℂ)‖ :=
              mul_le_mul_of_nonneg_right hwzpow (norm_nonneg _)
          _ ≤ s ^ m * ((K / ρ ^ m) / r) :=
              mul_le_mul_of_nonneg_left hcomp (pow_nonneg hs0.le _)
      have hpowderiv :
          ‖(m • w.2 ^ (m - 1)) • ContinuousLinearMap.snd ℂ E ℂ‖ ≤
            (m : ℝ) * s ^ (m - 1) := by
        calc
          ‖(m • w.2 ^ (m - 1)) • ContinuousLinearMap.snd ℂ E ℂ‖ =
              ‖m • w.2 ^ (m - 1)‖ * ‖ContinuousLinearMap.snd ℂ E ℂ‖ := norm_smul _ _
          _ = (m : ℝ) * ‖w.2‖ ^ (m - 1) *
                ‖ContinuousLinearMap.snd ℂ E ℂ‖ := by simp [norm_pow]
          _ ≤ (m : ℝ) * s ^ (m - 1) * 1 := by gcongr
          _ = (m : ℝ) * s ^ (m - 1) := by ring
      have hsecond :
          ‖h m w.1 • ((m • w.2 ^ (m - 1)) • ContinuousLinearMap.snd ℂ E ℂ)‖ ≤
            (K / ρ ^ m) * ((m : ℝ) * s ^ (m - 1)) := by
        rw [norm_smul]
        exact mul_le_mul hcoeffW hpowderiv (norm_nonneg _) (by positivity)
      have hfactor (m : ℕ) : K * (1 / r + (m : ℝ) / s) ≤
          C * ((m : ℝ) + 1) := by
        have hbase : 1 / r + (m : ℝ) / s ≤ (1 / r + 1 / s) * ((m : ℝ) + 1) := by
          have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
          have hr' : 0 ≤ (1 / r : ℝ) := by positivity
          have hs' : 0 ≤ (1 / s : ℝ) := by positivity
          have hms : (m : ℝ) / s = (m : ℝ) * (1 / s) := by
            field_simp [ne_of_gt hs0]
          rw [hms]
          nlinarith [mul_nonneg hr' hm]
        calc
          K * (1 / r + (m : ℝ) / s) ≤ K * ((1 / r + 1 / s) * ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hbase hK
          _ = C * ((m : ℝ) + 1) := by dsimp [C]; ring
      calc
        ‖dterm m w‖ ≤
            ‖w.2 ^ m • ((fderiv ℂ (h m) w.1).comp
              (ContinuousLinearMap.fst ℂ E ℂ))‖ +
              ‖h m w.1 • ((m • w.2 ^ (m - 1)) • ContinuousLinearMap.snd ℂ E ℂ)‖ :=
          norm_add_le _ _
        _ ≤ s ^ m * ((K / ρ ^ m) / r) +
              (K / ρ ^ m) * ((m : ℝ) * s ^ (m - 1)) := add_le_add hfirst hsecond
        _ = K * (1 / r + (m : ℝ) / s) * q ^ m := by
          rw [hscale1, hscale2]
          ring
        _ ≤ C * ((m : ℝ) + 1) * q ^ m :=
          mul_le_mul_of_nonneg_right (hfactor m) (pow_nonneg hq0.le _)
        _ = qpowBound m := rfl
    have hsum : HasFDerivAt F (∑' m, dterm m y) y := by
      simpa [F] using hasFDerivAt_tsum_of_isPreconnected hu hVopen hVpre
        (fun m w hw => hterm m w hw) (fun m w hw => hderivBound m w hw)
        hyV hbase hyV
    exact hsum.differentiableAt
  have hfinite : AnalyticOnNhd ℂ F T := by
    let n : ℕ := Module.finrank ℂ (E × ℂ)
    let e : (E × ℂ) ≃L[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ (E × ℂ)).equivFunL
    let T' : Set (Fin n → ℂ) := {z | e.symm z ∈ T}
    let F' : (Fin n → ℂ) → ℂ := fun z => F (e.symm z)
    have hT'open : IsOpen T' := hTopen.preimage e.symm.continuous
    have hF'diff : DifferentiableOn ℂ F' T' := by
      intro z hz
      have hzT : e.symm z ∈ T := by simpa [T'] using hz
      have hzDiff := hdiffAt (e.symm z) hzT
      simpa [F', Function.comp_def] using
        (hzDiff.comp z e.symm.toContinuousLinearMap.differentiableAt).differentiableWithinAt
    have hF'analytic :=
      Hilbert16.AdditivePrimitives.PolydiscCauchy.analyticOnNhd_of_differentiableOn_finite
        hT'open hF'diff
    intro y hy
    have hy' : e y ∈ T' := by simpa [T'] using hy
    have heanalytic : AnalyticAt ℂ (fun z : E × ℂ => e z) y :=
      (e.toContinuousLinearMap.analyticOnNhd Set.univ) y (Set.mem_univ _)
    have hcomp := (hF'analytic (e y) hy').comp heanalytic
    have heq : (fun z : E × ℂ => F' (e z)) = F := by
      funext z
      simp [F']
    change AnalyticAt ℂ (fun z : E × ℂ => F' (e z)) y at hcomp
    simpa [heq] using hcomp
  simpa [F, T] using hfinite

end Hilbert16.MixedLayers

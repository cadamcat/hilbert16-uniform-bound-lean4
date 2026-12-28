import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCentralPassage.Defs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

private theorem analyticAt_finAppend {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {m n : ℕ} {f : V → ComplexSpace m} {g : V → ComplexSpace n} {x : V}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

private lemma norm_le_halfProfile_lt {S : MixedSpec} {r : ℝ} {n : ℕ}
    (hrp : r ≤ S.profileRadius / 2) {v : ComplexSpace n} (hv : ‖v‖ ≤ r) :
    ‖v‖ < S.profileRadius := by
  calc
    ‖v‖ ≤ r := hv
    _ ≤ S.profileRadius / 2 := hrp
    _ < S.profileRadius := half_lt_self S.profileRadius_positive

private lemma damped_stateCenter_zero {S : MixedSpec} (h : S.damped = true) :
    (S.stateCenter : ℂ) = 0 := by
  simp [S.damped_center h]

/-- On the damped room the field is at most its bound times the layer size over the profile radius.
The scaling disk has radius `profileRadius / r ≥ 2`, so the unit point lies inside it. -/
private theorem mixedFastField_scaled_bound {S : MixedSpec} (h : S.damped = true) {r : ℝ}
    (hr : 0 < r) (hrp : r ≤ S.profileRadius / 2) (E : ComplexSpace S.left.count)
    (H : ComplexSpace S.right.count) (hE : ‖E‖ ≤ r) (hH : ‖H‖ ≤ r)
    (η : ComplexSpace S.ordinaryDimension)
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius / 2) {z : ℂ}
    (hz : ‖z‖ < S.stateRadius) :
    ‖S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η)‖ ≤
      S.field.bound * r / S.profileRadius := by
  have hcenter : (S.stateCenter : ℂ) = 0 := damped_stateCenter_zero h
  have hzc : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    simpa [hcenter, sub_zero] using hz
  have hηfull : ‖η - complexify S.parameterCenter‖ < S.parameterRadius :=
    hη.trans (half_lt_self S.parameterRadius_positive)
  set ρ : ℝ := S.profileRadius / r
  have hρ : 0 < ρ := div_pos S.profileRadius_positive hr
  let φ : ℂ → ℂ := fun t =>
    S.field.value (Fin.append (Fin.append (Fin.append (t • E) (t • H)) (fun _ : Fin 1 => z)) η)
  have hdom : ∀ t ∈ ball (0 : ℂ) ρ,
      Fin.append (Fin.append (Fin.append (t • E) (t • H)) (fun _ : Fin 1 => z)) η ∈
        S.field.domain := by
    intro t ht
    rw [mem_ball, dist_zero_right] at ht
    refine S.larger_room (t • E) (t • H) z η ?_ ?_ hzc hηfull
    · calc
        ‖t • E‖ = ‖t‖ * ‖E‖ := norm_smul _ _
        _ ≤ ‖t‖ * r := mul_le_mul_of_nonneg_left hE (norm_nonneg _)
        _ < ρ * r := mul_lt_mul_of_pos_right ht hr
        _ = S.profileRadius := by simp [ρ, div_mul_cancel₀ _ hr.ne']
    · calc
        ‖t • H‖ = ‖t‖ * ‖H‖ := norm_smul _ _
        _ ≤ ‖t‖ * r := mul_le_mul_of_nonneg_left hH (norm_nonneg _)
        _ < ρ * r := mul_lt_mul_of_pos_right ht hr
        _ = S.profileRadius := by simp [ρ, div_mul_cancel₀ _ hr.ne']
  have hφ0 : φ 0 = 0 := by
    have h0E : ‖(0 : ComplexSpace S.left.count)‖ < S.profileRadius := by
      simpa using S.profileRadius_positive
    have h0H : ‖(0 : ComplexSpace S.right.count)‖ < S.profileRadius := by
      simpa using S.profileRadius_positive
    have hv := S.fast_vanishing (0 : ComplexSpace S.left.count) (0 : ComplexSpace S.right.count)
      z η h0E h0H hzc hηfull (fun _ _ => rfl) (fun _ _ => rfl)
    simpa [φ, zero_smul] using hv
  have hdiff : DifferentiableOn ℂ φ (ball (0 : ℂ) ρ) := by
    intro t ht
    let m : ℂ → ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
      fun s => Fin.append (Fin.append (Fin.append (s • E) (s • H)) (fun _ : Fin 1 => z)) η
    have hEm : AnalyticAt ℂ (fun s : ℂ => s • E) t := analyticAt_id.smul analyticAt_const
    have hHm : AnalyticAt ℂ (fun s : ℂ => s • H) t := analyticAt_id.smul analyticAt_const
    have hEH : AnalyticAt ℂ (fun s => Fin.append (s • E) (s • H)) t :=
      analyticAt_finAppend hEm hHm
    have hstate : AnalyticAt ℂ (fun _ : ℂ => fun _ : Fin 1 => z) t := analyticAt_const
    have hEHz : AnalyticAt ℂ
        (fun s => Fin.append (Fin.append (s • E) (s • H)) (fun _ : Fin 1 => z)) t :=
      analyticAt_finAppend hEH hstate
    have hηa : AnalyticAt ℂ (fun _ : ℂ => η) t := analyticAt_const
    have hmap : AnalyticAt ℂ m t := analyticAt_finAppend hEHz hηa
    have hfield : AnalyticAt ℂ S.field.value (m t) :=
      S.field.analytic (m t) (hdom t ht)
    exact (hfield.differentiableAt.comp t hmap.differentiableAt).differentiableWithinAt
  have hmaps : MapsTo φ (ball (0 : ℂ) ρ) (closedBall (φ 0) S.field.bound) := by
    intro t ht
    rw [hφ0, mem_closedBall, dist_zero_right]
    exact S.field.bounded _ (hdom t ht)
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball, dist_zero_right, norm_one]
    dsimp [ρ]
    rw [lt_div_iff₀ hr, one_mul]
    exact lt_of_le_of_lt hrp (half_lt_self S.profileRadius_positive)
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1
  rw [hφ0, dist_zero_right, dist_zero_right, norm_one, mul_one] at hsch
  have hφ1 : φ 1 =
      S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) := by
    simp [φ, one_smul]
  calc
    ‖S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η)‖ =
        ‖φ 1‖ := by rw [hφ1]
    _ ≤ S.field.bound / ρ := hsch
    _ = S.field.bound * r / S.profileRadius := by
      dsimp [ρ]
      rw [div_div_eq_mul_div]

/-- The same size bound on the whole state disk gives a state derivative of order
`2 B r / (profileRadius · stateRadius)` on the open half-disk, hence that Lipschitz constant. -/
private theorem mixedFastField_state_lip {S : MixedSpec} (h : S.damped = true) {r : ℝ}
    (hr : 0 < r) (hrp : r ≤ S.profileRadius / 2) (E : ComplexSpace S.left.count)
    (H : ComplexSpace S.right.count) (hE : ‖E‖ ≤ r) (hH : ‖H‖ ≤ r)
    (η : ComplexSpace S.ordinaryDimension)
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius / 2) {z z' : ℂ}
    (hz : ‖z‖ < S.stateRadius / 2) (hz' : ‖z'‖ < S.stateRadius / 2) :
    ‖S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) -
        S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z')) η)‖ ≤
      2 * S.field.bound * r / (S.profileRadius * S.stateRadius) * ‖z - z'‖ := by
  have hcenter : (S.stateCenter : ℂ) = 0 := damped_stateCenter_zero h
  have hηfull : ‖η - complexify S.parameterCenter‖ < S.parameterRadius :=
    hη.trans (half_lt_self S.parameterRadius_positive)
  have hElt : ‖E‖ < S.profileRadius := norm_le_halfProfile_lt hrp hE
  have hHlt : ‖H‖ < S.profileRadius := norm_le_halfProfile_lt hrp hH
  set B : ℝ := S.field.bound * r / S.profileRadius
  set R : ℝ := S.stateRadius / 2
  set K : ℝ := 2 * S.field.bound * r / (S.profileRadius * S.stateRadius)
  have hR : 0 < R := half_pos S.stateRadius_positive
  let ψ : ℂ → ℂ := fun u =>
    S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => u)) η)
  have hψ_an : ∀ u ∈ ball (0 : ℂ) S.stateRadius, AnalyticAt ℂ ψ u := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    have huc : ‖u - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa [hcenter, sub_zero] using hu
    let m : ℂ → ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
      fun u => Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => u)) η
    have hdom : m u ∈ S.field.domain := S.larger_room E H u η hElt hHlt huc hηfull
    have hfield : AnalyticAt ℂ S.field.value (m u) := S.field.analytic (m u) hdom
    have h1 : AnalyticAt ℂ (fun _ : ℂ => E) u := analyticAt_const
    have h2 : AnalyticAt ℂ (fun _ : ℂ => H) u := analyticAt_const
    have h3 : AnalyticAt ℂ (fun _ : ℂ => Fin.append E H) u := analyticAt_finAppend h1 h2
    have h4 : AnalyticAt ℂ (fun u : ℂ => fun _ : Fin 1 => u) u := by
      apply analyticAt_pi_iff.mpr
      intro _
      exact analyticAt_id
    have h5 : AnalyticAt ℂ (fun u => Fin.append (Fin.append E H) (fun _ : Fin 1 => u)) u :=
      analyticAt_finAppend h3 h4
    have h6 : AnalyticAt ℂ (fun _ : ℂ => η) u := analyticAt_const
    have hcomp := hfield.comp (analyticAt_finAppend h5 h6)
    have heq : S.field.value ∘ m = ψ := by
      funext s
      simp [ψ, m, Function.comp_apply]
    exact hcomp.congr (Filter.EventuallyEq.of_eq heq)
  have hψ_bound : ∀ u ∈ ball (0 : ℂ) S.stateRadius, ‖ψ u‖ ≤ B := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    simpa [ψ, B] using mixedFastField_scaled_bound h hr hrp E H hE hH η hη hu
  have hderiv : ∀ u ∈ ball (0 : ℂ) R, ‖deriv ψ u‖ ≤ K := by
    intro u hu
    have hsub : closedBall u R ⊆ ball (0 : ℂ) S.stateRadius := by
      intro w hw
      rw [mem_closedBall] at hw
      rw [mem_ball_zero_iff]
      have hu0 : ‖u‖ < R := by simpa [mem_ball_zero_iff] using hu
      have hwu : ‖w - u‖ ≤ R := by simpa [dist_eq_norm] using hw
      have htri : ‖w‖ ≤ ‖w - u‖ + ‖u‖ := by
        simpa [dist_eq_norm, dist_zero_right] using dist_triangle w u (0 : ℂ)
      have h2R : R + R = S.stateRadius := by
        dsimp [R]
        exact add_halves _
      linarith
    have hdiff : DifferentiableOn ℂ ψ (ball (0 : ℂ) S.stateRadius) :=
      fun w hw => (hψ_an w hw).differentiableAt.differentiableWithinAt
    have hd : DiffContOnCl ℂ ψ (ball u R) := hdiff.diffContOnCl_ball hsub
    have hsphere : ∀ w ∈ sphere u R, ‖ψ w‖ ≤ B := by
      intro w hw
      exact hψ_bound w (hsub (sphere_subset_closedBall hw))
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd hsphere
    have hBK : B / R = K := by
      dsimp [B, R, K]
      have hstate := S.stateRadius_positive.ne'
      have hprof := S.profileRadius_positive.ne'
      have hr0 := hr.ne'
      field_simp
    calc
      ‖deriv ψ u‖ ≤ B / R := hcauchy
      _ = K := hBK
  have hdiffHalf : ∀ u ∈ ball (0 : ℂ) R, DifferentiableAt ℂ ψ u := by
    intro u hu
    have huFull : u ∈ ball (0 : ℂ) S.stateRadius := by
      rw [mem_ball_zero_iff] at hu ⊢
      exact hu.trans (half_lt_self S.stateRadius_positive)
    exact (hψ_an u huFull).differentiableAt
  have hzmem : z ∈ ball (0 : ℂ) R := by simpa [R, mem_ball_zero_iff] using hz
  have hz'mem : z' ∈ ball (0 : ℂ) R := by simpa [R, mem_ball_zero_iff] using hz'
  have hlip := (convex_ball (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
    hdiffHalf hderiv hz'mem hzmem
  simpa [ψ, K] using hlip

/- Proof sketch. All layers are fast (`S.damped_rates h`), so `g(0, 0, z, η) = 0` (`S.fast_vanishing`), and the field is
holomorphic with `‖g‖ ≤ B = S.field.bound` on the room of `S.larger_room` (`S.damped_center h`: state centre `0`). Fix `z, η`
and put `φ ζ := g(ζ E, ζ H, z, η)` for `‖ζ‖ < ρ_p / r` (`ρ_p = S.profileRadius`): holomorphic, `‖φ‖ ≤ B`, `φ 0 = 0`; the Schwarz
lemma (`Complex.norm_le_of_forall_mem_ball_norm_le`-type, or `Complex.abs_le_abs_of_mapsTo_ball`, Mathlib's
`Complex.dist_le_div_mul_dist_of_mapsTo_ball`) gives `‖φ 1‖ ≤ B r / ρ_p`. Lipschitz: for `‖z‖ < ρ_s / 2` the Cauchy estimate on the
disk of radius `ρ_s / 2` (inside the state room `ρ_s = S.stateRadius`) gives `‖∂_z g(ζ E, ζ H, z, η)‖ ≤ 2 B / ρ_s`, it vanishes at
`ζ = 0`, so Schwarz again gives `‖∂_z g(E, H, z, η)‖ ≤ 2 B r / (ρ_s ρ_p)`; integrate along the segment from `z'` to `z` (convex
disk, `Convex.norm_image_sub_le_of_norm_deriv_le`). The stated constants have a factor two of slack. -/
/-- Size and state-Lipschitz bounds of the damped field: both are proportional to the layer size.
Source: `08-mixed.tex:3–65,292–297`. -/
theorem mixedFastField_estimates {S : MixedSpec} (h : S.damped = true) {r : ℝ} (hr : 0 < r)
    (hrp : r ≤ S.profileRadius / 2) (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count)
    (hE : ‖E‖ ≤ r) (hH : ‖H‖ ≤ r) (η : ComplexSpace S.ordinaryDimension)
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius / 2) (z z' : ℂ)
    (hz : ‖z‖ < S.stateRadius / 2) (hz' : ‖z'‖ < S.stateRadius / 2) :
    ‖S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η)‖ ≤
        2 * S.field.bound * r / S.profileRadius ∧
      ‖S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) -
          S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z')) η)‖ ≤
        4 * S.field.bound * r / (S.profileRadius * S.stateRadius) * ‖z - z'‖ := by
  have hsize := mixedFastField_scaled_bound h hr hrp E H hE hH η hη
    (hz.trans (half_lt_self S.stateRadius_positive))
  have hlip := mixedFastField_state_lip h hr hrp E H hE hH η hη hz hz'
  refine ⟨?_, ?_⟩
  · calc
      ‖S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η)‖ ≤
          S.field.bound * r / S.profileRadius := hsize
      _ ≤ 2 * S.field.bound * r / S.profileRadius := by
        rw [div_le_div_iff_of_pos_right S.profileRadius_positive]
        exact mul_le_mul_of_nonneg_right
          (by linarith [S.field.bound_positive.le]) hr.le
  · have hcoef : 2 * (2 * S.field.bound * r / (S.profileRadius * S.stateRadius)) =
        4 * S.field.bound * r / (S.profileRadius * S.stateRadius) := by
      rw [mul_div_assoc']
      exact congrArg (fun t => t / (S.profileRadius * S.stateRadius)) (by ring)
    calc
      ‖S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) -
          S.field.value (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z')) η)‖ ≤
          (2 * S.field.bound * r / (S.profileRadius * S.stateRadius)) * ‖z - z'‖ := hlip
      _ ≤ (2 * (2 * S.field.bound * r / (S.profileRadius * S.stateRadius))) * ‖z - z'‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hnn : 0 ≤ 2 * S.field.bound * r / (S.profileRadius * S.stateRadius) :=
          div_nonneg
            (mul_nonneg (mul_nonneg (zero_le_two) S.field.bound_positive.le) hr.le)
            (mul_nonneg S.profileRadius_positive.le S.stateRadius_positive.le)
        linarith
      _ = 4 * S.field.bound * r / (S.profileRadius * S.stateRadius) * ‖z - z'‖ := by
        rw [hcoef]

end Hilbert16.MixedLayers

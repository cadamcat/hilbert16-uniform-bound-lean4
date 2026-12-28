import Mathlib.Analysis.Complex.Liouville
import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # Cauchy bound for the weighted Euler operator -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma cauchy_derivative_bound {r R C : ℝ} {g : ℂ → ℂ} (hr : 0 < r)
    (hrr : r < R) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 R))
    (hC : ∀ z ∈ Metric.sphere 0 r, ‖g z‖ ≤ C) :
    ‖deriv g 0‖ ≤ C / r := by
  have hsub : closure (Metric.ball (0 : ℂ) r) ⊆ Metric.ball 0 R := by
    rw [closure_ball _ hr.ne']
    exact Metric.closedBall_subset_ball hrr
  have hd : DiffContOnCl ℂ g (Metric.ball 0 r) :=
    DifferentiableOn.diffContOnCl (fun z hz => (hg z (hsub hz)).differentiableWithinAt)
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd hC

private lemma affine_slice_deriv_eq_fderiv (S : AdditiveASpec) {f : FormalPoint S → ℂ}
    (Y e : FormalPoint S) (hf : AnalyticAt ℂ f Y) :
    deriv (fun z : ℂ => f (Y + z • e)) 0 = fderiv ℂ f Y e := by
  let l' : ℂ →L[ℂ] FormalPoint S := (ContinuousLinearMap.id ℂ ℂ).smulRight e
  let l : ℂ → FormalPoint S := fun z => Y + l' z
  have hl : HasFDerivAt l l' 0 := l'.hasFDerivAt.const_add Y
  have hl0 : l 0 = Y := by simp [l, l']
  have hf' : HasFDerivAt f (fderiv ℂ f Y) (l 0) := by
    rw [hl0]
    exact hf.differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (f ∘ l) ((fderiv ℂ f Y).comp l') 0 := hf'.comp 0 hl
  have hcomp' : HasDerivAt (f ∘ l) (((fderiv ℂ f Y).comp l') 1) 0 := hcomp.hasDerivAt
  have hderiv : deriv (f ∘ l) 0 = ((fderiv ℂ f Y).comp l') 1 := hcomp'.deriv
  have hfun : (f ∘ l) = (fun z : ℂ => f (Y + z • e)) := by
    funext z
    simp [l, l']
  rw [← hfun, hderiv]
  simp [l', ContinuousLinearMap.comp_apply]

/- Proof sketch. For `Y` in the smaller room, its profile norm has positive slack beyond `δ`.
Along each coordinate direction `e_i = Pi.single (Fin.castAdd _ i) 1`, the slice
`ζ ↦ f (Y + ζ • e_i)` is therefore analytic on a disk of radius strictly greater than `δ`,
and bounded by `M` on the circle of radius `δ`. Its derivative at zero is
`fderiv ℂ f Y e_i` by the chain rule, so Cauchy's estimate bounds it by `M / δ`. Since
`‖Y_i‖ ≤ ρ` and `‖(r_i : ℂ)‖ = |r_i|`, summing gives
`‖formalEuler S f Y‖ ≤ (∑ |r_i|) ρ M / δ`. -/
/-- The weighted Euler operator loses a factor `W ρ / δ` from the formal room
of radius `ρ` to that of radius `ρ - δ`. -/
theorem formal_euler_cauchy (S : AdditiveASpec) {ρ η δ M : ℝ} {f : FormalPoint S → ℂ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hf : AnalyticOnNhd ℂ f (formalRoom S ρ η))
    (hM : ∀ Y ∈ formalRoom S ρ η, ‖f Y‖ ≤ M) :
    ∀ Y ∈ formalRoom S (ρ - δ) η,
      ‖formalEuler S f Y‖ ≤ profileWeightSum S.slow * ρ * M / δ := by
  intro Y hY
  let profile : ComplexSpace (S.slow.count + 1) :=
    fun j => Y (Fin.castAdd S.ordinaryDimension j)
  have hYlarge : Y ∈ formalRoom S ρ η := by
    exact ⟨lt_of_lt_of_le hY.1 (by linarith [hδ]), hY.2⟩
  have hM_nonneg : 0 ≤ M := (norm_nonneg (f Y)).trans (hM Y hYlarge)
  have hprofile_le : ‖profile‖ ≤ ρ := (le_of_lt hY.1).trans (by linarith)
  have hderiv_bound (i : Fin (S.slow.count + 1)) :
      ‖fderiv ℂ f Y (Pi.single (Fin.castAdd S.ordinaryDimension i) (1 : ℂ))‖ ≤ M / δ := by
    let e : FormalPoint S := Pi.single (Fin.castAdd S.ordinaryDimension i) (1 : ℂ)
    have hprofile_add (z : ℂ) :
        ‖fun j : Fin (S.slow.count + 1) => (Y + z • e) (Fin.castAdd S.ordinaryDimension j)‖ ≤
          ‖profile‖ + ‖z‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro j
      have hecoord : ‖e (Fin.castAdd S.ordinaryDimension j)‖ ≤ 1 := by
        by_cases hji : j = i
        · subst j
          simp [e]
        · simp [e, hji]
      calc
        ‖(Y + z • e) (Fin.castAdd S.ordinaryDimension j)‖
            ≤ ‖Y (Fin.castAdd S.ordinaryDimension j)‖ +
                ‖(z • e) (Fin.castAdd S.ordinaryDimension j)‖ := norm_add_le _ _
        _ ≤ ‖profile‖ + ‖z‖ := by
          apply add_le_add (norm_le_pi_norm profile j)
          calc
            ‖(z • e) (Fin.castAdd S.ordinaryDimension j)‖
                = ‖z‖ * ‖e (Fin.castAdd S.ordinaryDimension j)‖ := by
                  change ‖z • e (Fin.castAdd S.ordinaryDimension j)‖ = _
                  exact norm_smul _ _
            _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hecoord (norm_nonneg _)
            _ = ‖z‖ := mul_one _
    have hmargin : 0 < ρ - δ - ‖profile‖ := by linarith [hY.1]
    let R : ℝ := δ + (ρ - δ - ‖profile‖) / 2
    have hδR : δ < R := by dsimp [R]; linarith
    have hroom (z : ℂ) (hz : z ∈ Metric.ball 0 R) : Y + z • e ∈ formalRoom S ρ η := by
      have hz' : ‖z‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hordinary :
          (fun j : Fin S.ordinaryDimension => (Y + z • e) (Fin.natAdd (S.slow.count + 1) j)) =
            fun j => Y (Fin.natAdd (S.slow.count + 1) j) := by
        funext j
        have hne : Fin.natAdd (S.slow.count + 1) j ≠ Fin.castAdd S.ordinaryDimension i := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
        simp [e, hne]
      refine ⟨?_, ?_⟩
      · calc
          ‖fun j : Fin (S.slow.count + 1) =>
              (Y + z • e) (Fin.castAdd S.ordinaryDimension j)‖
              ≤ ‖profile‖ + ‖z‖ := hprofile_add z
          _ < ρ := by dsimp [R] at hz'; linarith
      · change
          ‖(fun j : Fin S.ordinaryDimension =>
              (Y + z • e) (Fin.natAdd (S.slow.count + 1) j)) -
            complexify S.parameterCenter‖ < η
        rw [hordinary]
        exact hY.2
    have hslice_analytic :
        AnalyticOnNhd ℂ (fun z : ℂ => f (Y + z • e)) (Metric.ball 0 R) := by
      apply hf.comp
      · fun_prop
      · intro z hz
        exact hroom z hz
    have hcircle (z : ℂ) (hz : z ∈ Metric.sphere 0 δ) : ‖f (Y + z • e)‖ ≤ M := by
      apply hM (Y + z • e) (hroom z ?_)
      have hz' : ‖z‖ = δ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      apply Metric.mem_ball.mpr
      simpa [dist_eq_norm] using hz' ▸ hδR
    have hcauchy := cauchy_derivative_bound hδ hδR hslice_analytic hcircle
    have hderiv := affine_slice_deriv_eq_fderiv S Y e (hf Y hYlarge)
    simpa only [e, ← hderiv] using hcauchy
  have hterm (i : Fin (S.slow.count + 1)) :
      ‖(additiveSlowWeight S.slow i : ℂ) * Y (Fin.castAdd S.ordinaryDimension i) *
          fderiv ℂ f Y (Pi.single (Fin.castAdd S.ordinaryDimension i) (1 : ℂ))‖ ≤
        |(additiveSlowWeight S.slow i : ℝ)| * (ρ * M / δ) := by
    rw [norm_mul, norm_mul, Complex.norm_ratCast]
    calc
      |(additiveSlowWeight S.slow i : ℝ)| * ‖Y (Fin.castAdd S.ordinaryDimension i)‖ *
          ‖fderiv ℂ f Y (Pi.single (Fin.castAdd S.ordinaryDimension i) (1 : ℂ))‖
          ≤ |(additiveSlowWeight S.slow i : ℝ)| * ρ *
              ‖fderiv ℂ f Y (Pi.single (Fin.castAdd S.ordinaryDimension i) (1 : ℂ))‖ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                ((norm_le_pi_norm profile i).trans hprofile_le) (abs_nonneg _)) (norm_nonneg _)
      _ ≤ |(additiveSlowWeight S.slow i : ℝ)| * ρ * (M / δ) := by
        apply mul_le_mul_of_nonneg_left (hderiv_bound i)
        exact mul_nonneg (abs_nonneg _) (by linarith [hδρ])
      _ = |(additiveSlowWeight S.slow i : ℝ)| * (ρ * M / δ) := by ring
  calc
    ‖formalEuler S f Y‖ ≤
        ∑ i : Fin (S.slow.count + 1),
          |(additiveSlowWeight S.slow i : ℝ)| * (ρ * M / δ) := by
      unfold formalEuler
      calc
        ‖∑ i : Fin (S.slow.count + 1),
            (additiveSlowWeight S.slow i : ℂ) * Y (Fin.castAdd S.ordinaryDimension i) *
              fderiv ℂ f Y (Pi.single (Fin.castAdd S.ordinaryDimension i) (1 : ℂ))‖
            ≤ ∑ i : Fin (S.slow.count + 1),
                ‖(additiveSlowWeight S.slow i : ℂ) *
                  Y (Fin.castAdd S.ordinaryDimension i) *
                    fderiv ℂ f Y (Pi.single (Fin.castAdd S.ordinaryDimension i) (1 : ℂ))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ i : Fin (S.slow.count + 1),
              |(additiveSlowWeight S.slow i : ℝ)| * (ρ * M / δ) :=
                Finset.sum_le_sum fun i _ => hterm i
    _ = profileWeightSum S.slow * ρ * M / δ := by
      rw [← Finset.sum_mul]
      simp only [profileWeightSum]
      ring

end Hilbert16.AdditiveA

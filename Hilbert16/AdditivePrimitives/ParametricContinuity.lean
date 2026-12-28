import Mathlib.Analysis.Complex.LocallyUniformLimit
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
/-!
# Joint continuity of jets of parametric analytic families

If `G s z` is jointly continuous and analytic in `z`, then every coordinate
jet of `G s` is again jointly continuous. A coordinate derivative is the
Cauchy integral of the function over a small circle in that coordinate
direction, and such parametric circle integrals of jointly continuous
integrands are jointly continuous.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology BigOperators Interval Real

variable {m : ℕ} {U : Set (ComplexSpace m)} {G : ℝ → ComplexSpace m → ℂ} {a b : ℝ}

theorem norm_single_one (i : Fin m) : ‖(Pi.single i (1 : ℂ) : ComplexSpace m)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h]

/-- The coordinate derivative as a circle integral. -/
theorem coordDeriv_eq_cderiv (hU : IsOpen U) {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {y : ComplexSpace m} {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall y r ⊆ U) (i : Fin m) :
    coordDeriv i f y = Complex.cderiv r (fun ζ : ℂ => f (y + ζ • Pi.single i 1)) 0 := by
  set L : ℂ → ComplexSpace m := fun ζ => y + ζ • Pi.single i 1 with hL
  have hLc : Continuous L := by fun_prop
  set V : Set ℂ := L ⁻¹' U with hV
  have hVo : IsOpen V := hU.preimage hLc
  have hfV : DifferentiableOn ℂ (fun ζ => f (L ζ)) V := by
    intro ζ hζ
    have hd : DifferentiableAt ℂ L ζ := by fun_prop
    exact ((hf _ hζ).differentiableAt.comp ζ hd).differentiableWithinAt
  have hcl : Metric.closedBall (0 : ℂ) r ⊆ V := by
    intro ζ hζ
    apply hball
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ ⊢
    simp only [hL, add_sub_cancel_left, norm_smul]
    calc ‖ζ‖ * ‖(Pi.single i (1 : ℂ) : ComplexSpace m)‖ ≤ ‖ζ‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_single_one i) (norm_nonneg _)
      _ ≤ r := by rw [mul_one]; simpa using hζ
  rw [Complex.cderiv_eq_deriv hVo hfV hr hcl]
  have hd : HasDerivAt L (Pi.single i 1) 0 :=
    (((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single i (1 : ℂ) : ComplexSpace m)).const_add y).congr_deriv
      (one_smul _ _)
  have hf' : HasFDerivAt f (fderiv ℂ f y) (L 0) := by
    simpa [hL] using (hf y (hball (Metric.mem_closedBall_self hr.le))).differentiableAt.hasFDerivAt
  have h2 := (hf'.comp_hasDerivAt (0 : ℂ) hd).deriv
  simp only [Function.comp_def] at h2
  rw [h2]
  rfl

/-- Jets of jointly continuous analytic families are jointly continuous. -/
theorem ParamAnalytic.continuousOn_jet (hG : ParamAnalytic U G a b) (hU : IsOpen U) :
    ∀ word : List (Fin m), ContinuousOn
      (fun p : ℝ × ComplexSpace m => Elimination.complexProfileJet word (G p.1) p.2)
      (Icc a b ×ˢ U)
  | [] => hG.continuous
  | i :: word => by
    have ih := ParamAnalytic.continuousOn_jet hG hU word
    intro p hp
    obtain ⟨hpτ, hpy⟩ := hp
    obtain ⟨ε, hε, hballε⟩ := Metric.isOpen_iff.mp hU p.2 hpy
    set r : ℝ := ε / 4 with hr
    have hr0 : 0 < r := by positivity
    -- near `p`, the jet is a circle integral of a jointly continuous function
    set W : Set (ℝ × ComplexSpace m) := Icc a b ×ˢ Metric.ball p.2 r with hW
    have hWnhds : W ∈ 𝓝[Icc a b ×ˢ U] p := by
      refine mem_nhdsWithin.2 ⟨univ ×ˢ Metric.ball p.2 r, isOpen_univ.prod Metric.isOpen_ball,
        ⟨mem_univ _, Metric.mem_ball_self hr0⟩, ?_⟩
      rintro ⟨τ, y⟩ ⟨⟨_, hy⟩, hτ, _⟩
      exact ⟨hτ, hy⟩
    have hsub : ∀ y ∈ Metric.ball p.2 r, Metric.closedBall y r ⊆ U := by
      intro y hy x hx
      apply hballε
      rw [Metric.mem_ball] at hy ⊢
      rw [Metric.mem_closedBall] at hx
      calc dist x p.2 ≤ dist x y + dist y p.2 := dist_triangle _ _ _
        _ < r + r := by linarith
        _ < ε := by rw [hr]; linarith
    have heq : EqOn (fun q : ℝ × ComplexSpace m =>
        Elimination.complexProfileJet (i :: word) (G q.1) q.2)
        (fun q => Complex.cderiv r (fun ζ : ℂ =>
          Elimination.complexProfileJet word (G q.1) (q.2 + ζ • Pi.single i 1)) 0) W := by
      rintro ⟨τ, y⟩ ⟨hτ, hy⟩
      simp only [complexProfileJet_cons]
      exact coordDeriv_eq_cderiv hU (analyticOnNhd_jet (hG.analytic τ hτ) word) hr0 (hsub y hy) i
    refine ContinuousWithinAt.congr_of_eventuallyEq (ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hWnhds)
      (Filter.mem_of_superset hWnhds fun q hq => heq hq) (heq ⟨hpτ, Metric.mem_ball_self hr0⟩)
    · -- continuity of the circle integral
      have hcont : ContinuousOn (fun q : ℝ × ComplexSpace m => Complex.cderiv r (fun ζ : ℂ =>
          Elimination.complexProfileJet word (G q.1) (q.2 + ζ • Pi.single i 1)) 0) W := by
        rw [continuousOn_iff_continuous_domRestrict]
        show Continuous (fun q : W => Complex.cderiv r (fun ζ : ℂ =>
          Elimination.complexProfileJet word (G (q : ℝ × ComplexSpace m).1)
            ((q : ℝ × ComplexSpace m).2 + ζ • Pi.single i 1)) 0)
        simp only [Complex.cderiv, circleIntegral, smul_eq_mul]
        have hf : Continuous (Function.uncurry fun (q : W) (θ : ℝ) => deriv (circleMap 0 r) θ *
            (((circleMap 0 r θ - 0) ^ 2)⁻¹ *
              Elimination.complexProfileJet word (G (q : ℝ × ComplexSpace m).1)
                ((q : ℝ × ComplexSpace m).2 + circleMap 0 r θ • Pi.single i 1))) := by
          refine Continuous.mul ?_ (Continuous.mul ?_ ?_)
          · simp only [deriv_circleMap]
            exact (continuous_circleMap 0 r).comp continuous_snd |>.mul continuous_const
          · refine Continuous.inv₀ (by fun_prop) fun x => ?_
            refine pow_ne_zero 2 (sub_ne_zero.mpr fun h => ?_)
            have := norm_circleMap_zero r x.2
            rw [h, norm_zero, abs_of_pos hr0] at this
            linarith
          · have hmaps : ∀ x : W × ℝ, ((x.1 : ℝ × ComplexSpace m).1,
                (x.1 : ℝ × ComplexSpace m).2 + circleMap 0 r x.2 • Pi.single i 1) ∈ Icc a b ×ˢ U := by
              rintro ⟨⟨⟨τ, y⟩, hτ, hy⟩, θ⟩
              refine ⟨hτ, hsub y hy ?_⟩
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
              calc ‖circleMap 0 r θ‖ * ‖(Pi.single i (1 : ℂ) : ComplexSpace m)‖
                  ≤ ‖circleMap 0 r θ‖ * 1 :=
                    mul_le_mul_of_nonneg_left (norm_single_one i) (norm_nonneg _)
                _ = r := by rw [mul_one, norm_circleMap_zero, abs_of_pos hr0]
            refine ih.comp_continuous ?_ hmaps
            refine Continuous.prodMk ?_ ?_
            · exact continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
            · exact (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).add
                (((continuous_circleMap 0 r).comp continuous_snd).smul continuous_const)
        exact continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf 0
            (2 * π))
      exact hcont.continuousWithinAt ⟨hpτ, Metric.mem_ball_self hr0⟩

end Hilbert16.AdditivePrimitives

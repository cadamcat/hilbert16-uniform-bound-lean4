import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.JetCauchy
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
/-!
# Multi-index Taylor expansion on small polydiscs
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Topology

universe u

/- Proof sketch. Induction on `n`, expanding in the LAST coordinate first (the jet word
`[0^α₀, …, (n-1)^α_{n-1}]` applies its last letters innermost: `complexProfileJet (i :: w) f =
fderiv (complexProfileJet w f) · (Pi.single i 1)`). Write `X = Fin.snoc X' w`.
(a) One variable: `w ↦ f (Fin.snoc X' w)` is differentiable on a disc of radius `> R/2`
around `0` when `‖X'‖ ≤ R/2`; by `Complex.taylorSeries_eq_on_ball'` (or
`DifferentiableOn.hasFPowerSeriesOnBall` with `iteratedDeriv`) it is
`∑ m, w^m / m! * iteratedDeriv m (…) 0`, and `iteratedDeriv m (fun w => f (snoc X' w)) 0 =
complexProfileJet (replicate m (last n)) f (snoc X' 0)` (induction on `m`, chain rule along
`Pi.single (last n) 1`, as `deriv_affine_comp` in `JetCauchy`).
(b) `h_m X' = complexProfileJet (replicate m (last n)) f (snoc X' 0)` is analytic in `X'`
and, by `norm_complexProfileJet_le` on balls of radius `R/2` centred at `snoc X' 0`, bounded
by `M (2m/R)^m` on `closedBall 0 (R/2)`; the induction hypothesis (radius `R/2`) expands it
with coefficients `complexProfileJet w' (h_m) 0`, and `complexProfileJet w' h_m 0 =
complexProfileJet (w' ++ replicate m (last n)) f 0` for words `w'` in the first `n`
coordinates (restriction to the slice `snoc · 0` commutes with derivatives in those directions,
induction on `w'`). The flatMap word of `Fin.snoc α' m` is exactly `w' ++ replicate m (last n)`
(`List.finRange_succ_last`/`Fin.snoc` lemmas, `List.flatMap_append`).
(c) Absolute summability of the combined family: by `norm_complexProfileJet_le` with
radius `R`, the coefficient of `α` (total `N = ∑ α i`) is at most `M (N/R)^N / ∏ (α i)!`, so the
term is at most `M (N^N/N!) (N!/∏ α_i!) ∏ (‖X i‖/R)^{α i}`; with `N^N/N! ≤ exp N` and the
multinomial theorem the sum over `|α| = N` is `≤ M (e n ‖X‖ / R)^N`, geometric when
`‖X‖ < R / (e n + 1)`. Then combine the iterated sums (`HasSum.prod_fiberwise`/`HasSum.sigma`,
`Equiv` `(Fin (n+1) → ℕ) ≃ (Fin n → ℕ) × ℕ` via `Fin.snoc`). Take
`c = (1/2)^n / (3 (n + 1))` (any explicit positive constant that makes all radii admissible). -/
private theorem polydiscTaylor_deriv_affine_comp {n : ℕ} {G : ComplexSpace n → ℂ}
    {x v : ComplexSpace n} {z : ℂ} (hG : DifferentiableAt ℂ G (x + z • v)) :
    deriv (fun ζ : ℂ => G (x + ζ • v)) z = fderiv ℂ G (x + z • v) v := by
  let L : ℂ → ComplexSpace n := fun ζ => x + ζ • v
  have hL : HasDerivAt L v z := by
    dsimp [L]
    simpa [add_comm] using ((hasDerivAt_id z).smul_const v).add_const x
  have hG' : HasFDerivAt G (fderiv ℂ G (x + z • v)) (L z) := by
    simpa [L] using hG.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := z) hG' hL.hasFDerivAt
  calc
    deriv (fun ζ : ℂ => G (x + ζ • v)) z = deriv (G ∘ L) z := rfl
    _ = fderiv ℂ G (x + z • v) v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

private theorem polydiscTaylor_replicate_line_deriv {n : ℕ}
    {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hf : AnalyticOnNhd ℂ f U) (i : Fin n) (x : ComplexSpace n) {r : ℝ}
    (hline : ∀ z ∈ Metric.ball (0 : ℂ) r,
      x + z • Pi.single i (1 : ℂ) ∈ U) :
    ∀ k z, z ∈ Metric.ball (0 : ℂ) r →
      iteratedDeriv k (fun ζ : ℂ => f (x + ζ • Pi.single i (1 : ℂ))) z =
        complexProfileJet (List.replicate k i) f (x + z • Pi.single i (1 : ℂ)) := by
  intro k
  induction k with
  | zero =>
      intro z hz
      simp [complexProfileJet]
  | succ k ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have heq : (iteratedDeriv k (fun ζ : ℂ => f (x + ζ • Pi.single i 1))) =ᶠ[𝓝 z]
          (fun ζ : ℂ => complexProfileJet (List.replicate k i) f
            (x + ζ • Pi.single i 1)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with ζ hζ
        exact ih ζ hζ
      rw [heq.deriv_eq]
      have hy : x + z • Pi.single i (1 : ℂ) ∈ U := hline z hz
      have hG : DifferentiableAt ℂ (complexProfileJet (List.replicate k i) f)
          (x + z • Pi.single i 1) :=
        (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf (List.replicate k i)
          _ hy).differentiableAt
      simpa only [List.replicate_succ, Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.coordDeriv] using
        (polydiscTaylor_deriv_affine_comp
          (G := complexProfileJet (List.replicate k i) f)
          (x := x) (v := Pi.single i 1) (z := z) hG)

private theorem polydiscTaylor_cauchyCoefficient_norm_le {g : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (Metric.closedBall 0 R))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖g z‖ ≤ M) (m : ℕ) :
    ‖cauchyPowerSeries g 0 R m (fun _ => 1)‖ ≤ M * (R⁻¹) ^ m := by
  have hR0 : 0 ≤ R := le_of_lt hR
  have hM0 : 0 ≤ M := by
    have hz : (0 : ℂ) ∈ Metric.closedBall 0 R := by
      simpa [Metric.mem_closedBall, dist_self] using hR0
    exact (norm_nonneg (g 0)).trans (hM 0 hz)
  have hcont : Continuous (fun θ : ℝ => ‖g (circleMap 0 R θ)‖) := by
    apply hg.continuousOn.norm.comp_continuous (continuous_circleMap 0 R)
    intro θ
    exact Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hR0 θ)
  have hleint : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap 0 R θ)‖) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), M := by
    apply intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 2 * Real.pi)
      Real.two_pi_pos.le
      (hcont.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const
    intro θ hθ
    apply hM
    exact Metric.sphere_subset_closedBall (circleMap_mem_sphere 0 hR0 θ)
  have hconst : (∫ θ in (0 : ℝ)..(2 * Real.pi), M) = (2 * Real.pi) * M := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst] at hleint
  have hnorm := norm_cauchyPowerSeries_le g 0 R m
  have hcoeff : ‖cauchyPowerSeries g 0 R m (fun _ => (1 : ℂ))‖ ≤
      ‖cauchyPowerSeries g 0 R m‖ := by
    calc
      ‖cauchyPowerSeries g 0 R m (fun _ => (1 : ℂ))‖ ≤
          ‖cauchyPowerSeries g 0 R m‖ * ∏ _ : Fin m, ‖(1 : ℂ)‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖cauchyPowerSeries g 0 R m‖ := by simp
  calc
    ‖cauchyPowerSeries g 0 R m (fun _ => (1 : ℂ))‖ ≤
        ‖cauchyPowerSeries g 0 R m‖ := hcoeff
    _ ≤ ((2 * Real.pi)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap 0 R θ)‖)) * |R|⁻¹ ^ m := hnorm
    _ ≤ ((2 * Real.pi)⁻¹ * ((2 * Real.pi) * M)) * |R|⁻¹ ^ m := by
      gcongr
    _ = M * (R⁻¹) ^ m := by
      rw [abs_of_pos hR]
      field_simp

private theorem polydiscTaylor_cauchyPowerSeries_eval {g : ℂ → ℂ} {R : ℝ}
    (m : ℕ) (z : ℂ) :
    cauchyPowerSeries g 0 R m (fun _ => z) =
      cauchyPowerSeries g 0 R m (fun _ => (1 : ℂ)) * z ^ m := by
  have h := (cauchyPowerSeries g 0 R m).map_smul_univ (fun _ => z) (fun _ => (1 : ℂ))
  simpa [smul_eq_mul, mul_comm] using h

private theorem polydiscTaylor_snoc_add_last {n : ℕ} (X : ComplexSpace n) (z : ℂ) :
    Fin.snoc X z = Fin.snoc X (0 : ℂ) + z • Pi.single (Fin.last n) (1 : ℂ) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [Fin.snoc_last]
  · simp [Fin.snoc_castSucc]

private theorem polydiscTaylor_snoc_mem_closedBall {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {X : ComplexSpace n} {z : ℂ}
    (hX : X ∈ Metric.closedBall 0 r) (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    Fin.snoc X z ∈ Metric.closedBall (0 : ComplexSpace (n + 1)) r := by
  have hXnorm : ‖X‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hX
  have hznorm : ‖z‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa [Fin.snoc_last] using hznorm
  · rw [Fin.snoc_castSucc]
    exact (norm_le_pi_norm X i).trans hXnorm

private theorem polydiscTaylor_init_norm_le {n : ℕ} (X : ComplexSpace (n + 1)) :
    ‖Fin.init X‖ ≤ ‖X‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg X)).2
  intro i
  change ‖X (Fin.castSucc i)‖ ≤ ‖X‖
  exact norm_le_pi_norm X (Fin.castSucc i)

private theorem polydiscTaylor_last_norm_le {n : ℕ} (X : ComplexSpace (n + 1)) :
    ‖X (Fin.last n)‖ ≤ ‖X‖ := norm_le_pi_norm X (Fin.last n)

private theorem polydiscTaylor_line_coefficient {n : ℕ}
    {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hf : AnalyticOnNhd ℂ f U) (i : Fin n) (x : ComplexSpace n) {R : ℝ}
    (hR : 0 < R) (hline : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      x + z • Pi.single i (1 : ℂ) ∈ U) (m : ℕ) :
    cauchyPowerSeries (fun z : ℂ => f (x + z • Pi.single i 1)) 0 R m
        (fun _ => 1) =
      complexProfileJet (List.replicate m i) f x / (m.factorial : ℂ) := by
  let g : ℂ → ℂ := fun z => f (x + z • Pi.single i (1 : ℂ))
  have hL : Differentiable ℂ (fun z : ℂ => x + z • Pi.single i (1 : ℂ)) := by
    simpa [add_comm] using
      (differentiable_id.smul_const (Pi.single i (1 : ℂ))).add_const x
  have hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) R) := by
    exact hf.differentiableOn.comp hL.differentiableOn (by
      intro z hz
      exact hline z hz)
  let ρ : NNReal := ⟨R, le_of_lt hR⟩
  have hρ : 0 < ρ := by exact_mod_cast hR
  have hp := hg.hasFPowerSeriesOnBall hρ
  have hlineBall : ∀ z ∈ Metric.ball (0 : ℂ) R,
      x + z • Pi.single i (1 : ℂ) ∈ U := fun z hz => hline z (Metric.ball_subset_closedBall hz)
  have hjet := polydiscTaylor_replicate_line_deriv hf i x hlineBall m 0
    (Metric.mem_ball_self hR)
  have hfac := hp.factorial_smul (1 : ℂ) m
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul,
    ← iteratedDeriv_eq_iteratedFDeriv, hjet] at hfac
  have hρ_coe : (ρ : ℝ) = R := rfl
  rw [hρ_coe] at hfac
  rw [eq_div_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
  simpa [mul_comm, g, ρ] using hfac

private theorem polydiscTaylor_sliceCoefficient_bound {n : ℕ}
    {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    {R M : ℝ} (hf : AnalyticOnNhd ℂ f U) (hR : 0 < R)
    (hball : Metric.closedBall 0 R ⊆ U)
    (hbound : ∀ X ∈ Metric.closedBall (0 : ComplexSpace (n + 1)) R, ‖f X‖ ≤ M)
    (m : ℕ) {V : ComplexSpace n} (hV : V ∈ Metric.closedBall 0 (R / 2)) :
    ‖(m.factorial : ℂ)⁻¹ *
      complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc V (0 : ℂ))‖ ≤
        M * (2 / R) ^ m := by
  have hR2 : 0 < R / 2 := by linarith
  let x0 : ComplexSpace (n + 1) := Fin.snoc V (0 : ℂ)
  let e : ComplexSpace (n + 1) := Pi.single (Fin.last n) 1
  have hlineClosed : ∀ w ∈ Metric.closedBall (0 : ℂ) (R / 2),
      x0 + w • e ∈ Metric.closedBall 0 R := by
    intro w hw
    have hsnoc := polydiscTaylor_snoc_mem_closedBall (le_of_lt hR2) hV hw
    have heq : x0 + w • e = Fin.snoc V w := by
      dsimp [x0, e]
      rw [← polydiscTaylor_snoc_add_last]
    have hsnocNorm : ‖x0 + w • e‖ ≤ R / 2 := by
      have hsnoc' : x0 + w • e ∈ Metric.closedBall 0 (R / 2) := by
        rw [heq]
        exact hsnoc
      simpa [Metric.mem_closedBall, dist_zero_right] using hsnoc'
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hsnocNorm.trans (by linarith)
  have hline : ∀ w ∈ Metric.closedBall (0 : ℂ) (R / 2), x0 + w • e ∈ U :=
    fun w hw => hball (hlineClosed w hw)
  have hL : Differentiable ℂ (fun w : ℂ => x0 + w • e) := by
    simpa [add_comm] using (differentiable_id.smul_const e).add_const x0
  have hg : DifferentiableOn ℂ (fun w : ℂ => f (x0 + w • e))
      (Metric.closedBall 0 (R / 2)) := by
    exact hf.differentiableOn.comp hL.differentiableOn hline
  have hM : ∀ w ∈ Metric.closedBall (0 : ℂ) (R / 2),
      ‖f (x0 + w • e)‖ ≤ M := fun w hw => hbound _ (hlineClosed w hw)
  have hnorm := polydiscTaylor_cauchyCoefficient_norm_le hR2 hg hM m
  have hcoef := polydiscTaylor_line_coefficient hf (Fin.last n) x0 hR2 hline m
  have hsingle : Pi.single (Fin.last n) (1 : ℂ) = e := rfl
  have hcoef' :
      cauchyPowerSeries (fun w : ℂ => f (x0 + w • e)) 0 (R / 2) m (fun _ => 1) =
        (m.factorial : ℂ)⁻¹ *
          complexProfileJet (List.replicate m (Fin.last n)) f x0 := by
    simpa [hsingle, div_eq_mul_inv, mul_comm] using hcoef
  calc
    ‖(m.factorial : ℂ)⁻¹ *
        complexProfileJet (List.replicate m (Fin.last n)) f x0‖ =
        ‖cauchyPowerSeries (fun w : ℂ => f (x0 + w • e)) 0 (R / 2) m (fun _ => 1)‖ :=
          congrArg norm hcoef'.symm
    _ ≤ M * ((R / 2)⁻¹) ^ m := hnorm
    _ = M * (2 / R) ^ m := by
      congr 1
      field_simp [ne_of_gt hR]

private def polydiscTaylor_snocCLM (n : ℕ) :
    ComplexSpace n →L[ℂ] ComplexSpace (n + 1) :=
  ContinuousLinearMap.pi (Fin.lastCases 0 (fun i => ContinuousLinearMap.proj i))

private theorem polydiscTaylor_snocCLM_apply (n : ℕ) (X : ComplexSpace n) :
    polydiscTaylor_snocCLM n X = Fin.snoc X 0 := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [polydiscTaylor_snocCLM]
  · simp [polydiscTaylor_snocCLM, Fin.castSucc_inj]

private theorem polydiscTaylor_snocCLM_single (n : ℕ) (i : Fin n) :
    polydiscTaylor_snocCLM n (Pi.single i (1 : ℂ)) =
      Pi.single (Fin.castSucc i) 1 := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [polydiscTaylor_snocCLM]
  · by_cases h : k = i
    · subst k
      simp [polydiscTaylor_snocCLM]
    · have h' : k.castSucc ≠ i.castSucc := fun hki => h (Fin.castSucc_inj.mp hki)
      simp [polydiscTaylor_snocCLM, h, h']

private theorem polydiscTaylor_fderiv_snoc {n : ℕ} {G : ComplexSpace (n + 1) → ℂ}
    {X : ComplexSpace n} (hG : DifferentiableAt ℂ G (Fin.snoc X 0)) (i : Fin n) :
    fderiv ℂ (fun Y : ComplexSpace n => G (Fin.snoc Y 0)) X (Pi.single i 1) =
      fderiv ℂ G (Fin.snoc X 0) (Pi.single (Fin.castSucc i) 1) := by
  let S := polydiscTaylor_snocCLM n
  have hmap : HasFDerivAt S S X := S.hasFDerivAt
  have hG' : DifferentiableAt ℂ G (S X) := by
    change DifferentiableAt ℂ G (polydiscTaylor_snocCLM n X)
    rw [polydiscTaylor_snocCLM_apply]
    exact hG
  have hcomp := hG'.hasFDerivAt.comp X hmap
  rw [show (fun Y : ComplexSpace n => G (Fin.snoc Y 0)) = G ∘ S by
      funext Y
      change G (Fin.snoc Y 0) = G (polydiscTaylor_snocCLM n Y)
      rw [← polydiscTaylor_snocCLM_apply],
    hcomp.fderiv, ContinuousLinearMap.comp_apply, polydiscTaylor_snocCLM_single,
    polydiscTaylor_snocCLM_apply]

private theorem polydiscTaylor_slice_jet {n : ℕ}
    {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsOpen U) (m : ℕ) (w : List (Fin n)) :
    ∀ X : ComplexSpace n, Fin.snoc X (0 : ℂ) ∈ U →
      complexProfileJet w
        (fun Y => complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) X =
      complexProfileJet (List.map Fin.castSucc w ++ List.replicate m (Fin.last n)) f
        (Fin.snoc X (0 : ℂ)) := by
  induction w with
  | nil =>
      intro X hX
      rfl
  | cons i w ih =>
      intro X hX
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons]
      have hnear : {Y : ComplexSpace n | Fin.snoc Y (0 : ℂ) ∈ U} ∈ 𝓝 X := by
        let S := polydiscTaylor_snocCLM n
        have hX' : S X ∈ U := by
          simpa [S, polydiscTaylor_snocCLM_apply] using hX
        have hpre := S.continuous.continuousAt.preimage_mem_nhds
            (hU.mem_nhds hX')
        have hpre' : {Y : ComplexSpace n | S Y ∈ U} ∈ 𝓝 X := by
          convert hpre using 1 <;> rfl
        simpa [S, polydiscTaylor_snocCLM_apply] using hpre'
      have hfun : complexProfileJet w
          (fun Y => complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) =ᶠ[𝓝 X]
          (fun Y => complexProfileJet (List.map Fin.castSucc w ++
            List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) := by
        filter_upwards [hnear] with Y hY
        exact ih Y hY
      rw [Hilbert16.AdditivePrimitives.coordDeriv, hfun.fderiv_eq]
      have hG : DifferentiableAt ℂ
          (complexProfileJet (List.map Fin.castSucc w ++
            List.replicate m (Fin.last n)) f) (Fin.snoc X (0 : ℂ)) := by
        exact (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf
          (List.map Fin.castSucc w ++ List.replicate m (Fin.last n))
          (Fin.snoc X (0 : ℂ)) hX).differentiableAt
      rw [polydiscTaylor_fderiv_snoc hG i]
      change fderiv ℂ
          (complexProfileJet (List.map Fin.castSucc w ++ List.replicate m (Fin.last n)) f)
          (Fin.snoc X (0 : ℂ)) (Pi.single (Fin.castSucc i) 1) =
        fderiv ℂ
          (complexProfileJet (List.map Fin.castSucc w ++ List.replicate m (Fin.last n)) f)
          (Fin.snoc X (0 : ℂ)) (Pi.single (Fin.castSucc i) 1)
      rfl

private theorem polydiscTaylor_sliceJet_analytic {n : ℕ}
    {f : ComplexSpace (n + 1) → ℂ} {U : Set (ComplexSpace (n + 1))}
    (hf : AnalyticOnNhd ℂ f U) (m : ℕ) {X : ComplexSpace n}
    (hX : Fin.snoc X (0 : ℂ) ∈ U) :
    AnalyticAt ℂ (fun Y : ComplexSpace n =>
      complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) X := by
  have hJet := Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf
    (List.replicate m (Fin.last n)) (Fin.snoc X (0 : ℂ)) hX
  let S := polydiscTaylor_snocCLM n
  have hJet' : AnalyticAt ℂ (complexProfileJet (List.replicate m (Fin.last n)) f) (S X) := by
    simpa only [S, polydiscTaylor_snocCLM_apply] using hJet
  have hMap : AnalyticAt ℂ (fun Y : ComplexSpace n => S Y) X := S.analyticAt X
  have hcomp := AnalyticAt.comp
    (g := complexProfileJet (List.replicate m (Fin.last n)) f)
    (f := fun Y : ComplexSpace n => S Y) (x := X) hJet' hMap
  have hEq : (fun Y : ComplexSpace n =>
      complexProfileJet (List.replicate m (Fin.last n)) f (S Y)) =ᶠ[𝓝 X]
      (fun Y => complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc Y (0 : ℂ))) := by
    filter_upwards with Y
    rw [polydiscTaylor_snocCLM_apply]
  exact hcomp.congr hEq

private theorem polydiscTaylor_hasSum_unique {α : Type u} [Unique α]
    {G : Type*} [AddCommMonoid G] [TopologicalSpace G] [ContinuousAdd G]
    (f : α → G) : HasSum f (f default) := by
  classical
  letI : Fintype α := Fintype.ofSubsingleton default
  simpa using hasSum_fintype f

private def polydiscTaylorTerm {n : ℕ} (f : ComplexSpace n → ℂ)
    (X : ComplexSpace n) (α : Fin n → ℕ) : ℂ :=
  complexProfileJet ((List.finRange n).flatMap (fun i => List.replicate (α i) i)) f 0 /
    (∏ i, ((α i).factorial : ℂ)) * ∏ i, X i ^ α i

private def polydiscTaylorIndexEquiv (n : ℕ) :
    (Σ m : ℕ, Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) where
  toFun p := Fin.snoc p.2 p.1
  invFun α := ⟨α (Fin.last n), Fin.init α⟩
  left_inv p := by
    rcases p with ⟨m, β⟩
    simp
  right_inv α := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc, Fin.init]

private theorem exists_polydisc_taylor_abs (n : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧
      ∀ (f : ComplexSpace n → ℂ) (U : Set (ComplexSpace n)) (R M : ℝ), 0 < R →
        IsOpen U → AnalyticOnNhd ℂ f U → Metric.closedBall 0 R ⊆ U →
        (∀ X ∈ Metric.closedBall (0 : ComplexSpace n) R, ‖f X‖ ≤ M) →
        ∀ X : ComplexSpace n, ‖X‖ < c * R →
          HasSum (polydiscTaylorTerm f X) (f X) ∧
          Summable (fun α => ‖polydiscTaylorTerm f X α‖) ∧
          (∑' α, ‖polydiscTaylorTerm f X α‖) ≤ K * M := by
  induction n with
  | zero =>
      refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
      intro f U R M hR hU hf hball hbound X hX
      letI : Unique (Fin 0 → ℕ) := {
        default := fun i => Fin.elim0 i
        uniq := fun α => by funext i; exact Fin.elim0 i }
      have hX0 : X = 0 := Subsingleton.elim _ _
      subst X
      have hterm : polydiscTaylorTerm f 0 = fun _ => f 0 := by
        funext α
        have hα : α = 0 := Subsingleton.elim _ _
        subst α
        simp [polydiscTaylorTerm, Hilbert16.Blueprint.Elimination.complexProfileJet]
      have hz : (0 : ComplexSpace 0) ∈ Metric.closedBall 0 R := by
        simpa [Metric.mem_closedBall, dist_self] using hR.le
      have hSeries : HasSum (polydiscTaylorTerm f 0) (f 0) := by
        have h := polydiscTaylor_hasSum_unique (polydiscTaylorTerm f 0)
        have hdefault : polydiscTaylorTerm f 0 default = f 0 := congrFun hterm default
        rw [← hdefault]
        exact h
      have hNormSeries : HasSum (fun α => ‖polydiscTaylorTerm f 0 α‖) ‖f 0‖ := by
        have h := polydiscTaylor_hasSum_unique (fun α => ‖polydiscTaylorTerm f 0 α‖)
        have hdefault : ‖polydiscTaylorTerm f 0 default‖ = ‖f 0‖ :=
          congrArg norm (congrFun hterm default)
        rw [← hdefault]
        exact h
      refine ⟨hSeries, hNormSeries.summable, ?_⟩
      calc
        (∑' α, ‖polydiscTaylorTerm f 0 α‖) = ‖f 0‖ := hNormSeries.tsum_eq
        _ ≤ M := hbound 0 hz
        _ = 1 * M := by ring
  | succ n ih =>
      obtain ⟨c, K, hc, hK, hIH⟩ := ih
      let c' : ℝ := min (c / 2) (1 / 8)
      have hc' : 0 < c' := lt_min (by positivity) (by norm_num)
      have hc'c : c' ≤ c / 2 := min_le_left _ _
      have hc'8 : c' ≤ 1 / 8 := min_le_right _ _
      refine ⟨c', 2 * K, hc', by positivity, ?_⟩
      intro f U R M hR hU hf hball hbound X hX
      have hR2 : 0 < R / 2 := by linarith
      have hM0 : 0 ≤ M := by
        have hzero : (0 : ComplexSpace (n + 1)) ∈ Metric.closedBall 0 R := by
          simpa [Metric.mem_closedBall, dist_self] using hR.le
        exact (norm_nonneg (f 0)).trans (hbound 0 hzero)
      let Y : ComplexSpace n := Fin.init X
      let z : ℂ := X (Fin.last n)
      have hYsmall : ‖Y‖ < c * (R / 2) := by
        have hXsmall : ‖X‖ < (c / 2) * R :=
          lt_of_lt_of_le hX (mul_le_mul_of_nonneg_right hc'c hR.le)
        calc
          ‖Y‖ ≤ ‖X‖ := polydiscTaylor_init_norm_le X
          _ < (c / 2) * R := hXsmall
          _ = c * (R / 2) := by ring
      have hzsmall : ‖z‖ < (R / 2) := by
        have hz' : ‖z‖ ≤ ‖X‖ := polydiscTaylor_last_norm_le X
        have hx' : ‖X‖ < (1 / 8) * R :=
          lt_of_lt_of_le hX (mul_le_mul_of_nonneg_right hc'8 hR.le)
        calc
          ‖z‖ ≤ ‖X‖ := hz'
          _ < (1 / 8) * R := hx'
          _ ≤ R / 2 := by linarith
      let U' : Set (ComplexSpace n) := (polydiscTaylor_snocCLM n) ⁻¹' U
      have hU' : IsOpen U' := by
        exact hU.preimage (polydiscTaylor_snocCLM n).continuous
      have hzeroHalf : (0 : ℂ) ∈ Metric.closedBall 0 (R / 2) := by
        simp [Metric.mem_closedBall, dist_self]
        positivity
      have hball' : Metric.closedBall 0 (R / 2) ⊆ U' := by
        intro V hV
        have hsnoc := polydiscTaylor_snoc_mem_closedBall (le_of_lt hR2) hV hzeroHalf
        have hsnocFull : polydiscTaylor_snocCLM n V ∈ Metric.closedBall 0 (R / 2) := by
          simpa only [polydiscTaylor_snocCLM_apply] using hsnoc
        have hsnocNorm : ‖polydiscTaylor_snocCLM n V‖ ≤ R / 2 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hsnocFull
        have hsnocR : polydiscTaylor_snocCLM n V ∈ Metric.closedBall 0 R := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hsnocNorm.trans (by linarith)
        have hu := hball hsnocR
        change (polydiscTaylor_snocCLM n) V ∈ U
        exact hu
      let raw : ℕ → ComplexSpace n → ℂ := fun m V =>
        complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc V (0 : ℂ))
      let coeff : ℕ → ComplexSpace n → ℂ := fun m V =>
        (m.factorial : ℂ)⁻¹ * raw m V
      have hrawAn (m : ℕ) : AnalyticOnNhd ℂ (raw m) U' := by
        intro V hV
        change (polydiscTaylor_snocCLM n) V ∈ U at hV
        have hV' : Fin.snoc V (0 : ℂ) ∈ U := by
          rw [polydiscTaylor_snocCLM_apply n V] at hV
          exact hV
        exact polydiscTaylor_sliceJet_analytic hf m hV'
      have hcoeffAn (m : ℕ) : AnalyticOnNhd ℂ (coeff m) U' := by
        intro V hV
        change AnalyticAt ℂ (fun V => (m.factorial : ℂ)⁻¹ * raw m V) V
        exact analyticAt_const.mul (hrawAn m V hV)
      have hcoeffBound (m : ℕ) : ∀ V ∈ Metric.closedBall 0 (R / 2),
          ‖coeff m V‖ ≤ M * (2 / R) ^ m := by
        intro V hV
        change ‖(m.factorial : ℂ)⁻¹ *
          complexProfileJet (List.replicate m (Fin.last n)) f (Fin.snoc V (0 : ℂ))‖ ≤ _
        exact polydiscTaylor_sliceCoefficient_bound hf hR hball hbound m hV
      have hInner (m : ℕ) :
          HasSum (polydiscTaylorTerm (coeff m) Y) (coeff m Y) ∧
          Summable (fun β => ‖polydiscTaylorTerm (coeff m) Y β‖) ∧
          (∑' β, ‖polydiscTaylorTerm (coeff m) Y β‖) ≤ K * (M * (2 / R) ^ m) :=
        hIH (coeff m) U' (R / 2) (M * (2 / R) ^ m) hR2 hU' (hcoeffAn m)
          hball' (hcoeffBound m) Y hYsmall
      have hYrad : Y ∈ Metric.closedBall 0 (R / 2) := by
        have hXrad : ‖X‖ < R / 8 := by
          calc
            ‖X‖ < c' * R := hX
            _ ≤ (1 / 8) * R := mul_le_mul_of_nonneg_right hc'8 hR.le
            _ = R / 8 := by ring
        rw [Metric.mem_closedBall, dist_zero_right]
        calc
          ‖Y‖ ≤ ‖X‖ := polydiscTaylor_init_norm_le X
          _ ≤ R / 8 := le_of_lt hXrad
          _ ≤ R / 2 := by linarith
      let x0 : ComplexSpace (n + 1) := Fin.snoc Y (0 : ℂ)
      let e : ComplexSpace (n + 1) := Pi.single (Fin.last n) 1
      have hlineClosed : ∀ w ∈ Metric.closedBall (0 : ℂ) (R / 2),
          x0 + w • e ∈ Metric.closedBall 0 R := by
        intro w hw
        have hsnoc := polydiscTaylor_snoc_mem_closedBall (le_of_lt hR2) hYrad hw
        have heq : x0 + w • e = Fin.snoc Y w := by
          dsimp [x0, e]
          rw [← polydiscTaylor_snoc_add_last]
        have hsnocNorm : ‖x0 + w • e‖ ≤ R / 2 := by
          have hsnoc' : x0 + w • e ∈ Metric.closedBall 0 (R / 2) := by
            rw [heq]
            exact hsnoc
          simpa [Metric.mem_closedBall, dist_zero_right] using hsnoc'
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hsnocNorm.trans (by linarith)
      have hlineU : ∀ w ∈ Metric.closedBall (0 : ℂ) (R / 2),
          x0 + w • e ∈ U := fun w hw => hball (hlineClosed w hw)
      have hL : Differentiable ℂ (fun w : ℂ => x0 + w • e) := by
        simpa [add_comm] using (differentiable_id.smul_const e).add_const x0
      let gline : ℂ → ℂ := fun w => f (Fin.snoc Y w)
      have hlineEq : gline = fun w => f (x0 + w • e) := by
        funext w
        change f (Fin.snoc Y w) = f (x0 + w • e)
        rw [← polydiscTaylor_snoc_add_last]
      have hgline : DifferentiableOn ℂ gline (Metric.closedBall (0 : ℂ) (R / 2)) := by
        rw [hlineEq]
        exact hf.differentiableOn.comp hL.differentiableOn hlineU
      have hMline : ∀ w ∈ Metric.closedBall (0 : ℂ) (R / 2), ‖gline w‖ ≤ M := by
        intro w hw
        rw [hlineEq]
        exact hbound _ (hlineClosed w hw)
      let ρ₂ : NNReal := ⟨R / 2, le_of_lt hR2⟩
      have hρ₂ : 0 < ρ₂ := by exact_mod_cast hR2
      have hρ₂val : (ρ₂ : ℝ) = R / 2 := rfl
      have hgline₂ : DifferentiableOn ℂ gline (Metric.closedBall 0 (↑ρ₂)) := by
        rw [hρ₂val]
        exact hgline
      have hp := hgline₂.hasFPowerSeriesOnBall hρ₂
      have hzBall : z ∈ Metric.ball (0 : ℂ) (R / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hzsmall
      have hzEball : z ∈ Metric.eball 0 (↑ρ₂) := by
        rw [Metric.eball_coe, hρ₂val]
        exact hzBall
      have houterTerm (m : ℕ) :
          cauchyPowerSeries gline 0 (↑ρ₂) m (fun _ => z) = coeff m Y * z ^ m := by
        rw [polydiscTaylor_cauchyPowerSeries_eval]
        have hlineU₂ : ∀ w ∈ Metric.closedBall (0 : ℂ) (↑ρ₂),
            x0 + w • e ∈ U := by
          rw [hρ₂val]
          exact hlineU
        have hcoef := polydiscTaylor_line_coefficient hf (Fin.last n) x0 hρ₂ hlineU₂ m
        have hcoefLine :
            cauchyPowerSeries gline 0 (↑ρ₂) m (fun _ => (1 : ℂ)) =
              (m.factorial : ℂ)⁻¹ *
                complexProfileJet (List.replicate m (Fin.last n)) f x0 := by
          have heqfun : (fun w : ℂ => f (x0 + w • e)) = gline := hlineEq.symm
          have h := congrArg (fun g : ℂ → ℂ => cauchyPowerSeries g 0 (↑ρ₂) m
            (fun _ => (1 : ℂ))) heqfun
          have hcoef' : cauchyPowerSeries (fun w : ℂ => f (x0 + w • e))
              0 (↑ρ₂) m (fun _ => (1 : ℂ)) =
                complexProfileJet (List.replicate m (Fin.last n)) f x0 /
                  (m.factorial : ℂ) := by
            simpa [e] using hcoef
          calc
            cauchyPowerSeries gline 0 (↑ρ₂) m (fun _ => (1 : ℂ)) =
                cauchyPowerSeries (fun w : ℂ => f (x0 + w • e))
                  0 (↑ρ₂) m (fun _ => (1 : ℂ)) := h.symm
            _ = complexProfileJet (List.replicate m (Fin.last n)) f x0 /
                (m.factorial : ℂ) := hcoef'
            _ = (m.factorial : ℂ)⁻¹ *
                complexProfileJet (List.replicate m (Fin.last n)) f x0 := by
              simp [div_eq_mul_inv, mul_comm]
        rw [hcoefLine]
      have hOuter : HasSum (fun m => coeff m Y * z ^ m) (f (Fin.snoc Y z)) := by
        have h := hp.hasSum hzEball
        have h' : HasSum
            (fun m => cauchyPowerSeries gline 0 (↑ρ₂) m (fun _ => z))
            (f (Fin.snoc Y z)) := by
          simpa [gline] using h
        exact HasSum.congr_fun h' (fun m => (houterTerm m).symm)
      have hzR8 : ‖z‖ < R / 8 := by
        have hXrad : ‖X‖ < R / 8 := by
          calc
            ‖X‖ < c' * R := hX
            _ ≤ (1 / 8) * R := mul_le_mul_of_nonneg_right hc'8 hR.le
            _ = R / 8 := by ring
        exact lt_of_le_of_lt (polydiscTaylor_last_norm_le X) hXrad
      let q : ℝ := (2 / R) * ‖z‖
      have hq0 : 0 ≤ q := by positivity
      have hq1 : q < 1 := by
        calc
          q = (2 / R) * ‖z‖ := rfl
          _ < (2 / R) * (R / 8) :=
            mul_lt_mul_of_pos_left hzR8 (by positivity)
          _ = 1 / 4 := by field_simp [ne_of_gt hR] <;> norm_num
          _ < 1 := by norm_num
      have hqHalf : q ≤ 1 / 2 := by
        apply le_of_lt
        calc
          q = (2 / R) * ‖z‖ := rfl
          _ < (2 / R) * (R / 8) := mul_lt_mul_of_pos_left hzR8 (by positivity)
          _ = 1 / 4 := by field_simp [ne_of_gt hR] <;> norm_num
          _ < 1 / 2 := by norm_num
      let pairTerm : (Σ m : ℕ, Fin n → ℕ) → ℂ := fun p =>
        polydiscTaylorTerm (coeff p.1) Y p.2 * z ^ p.1
      have hPairFiberSummable (m : ℕ) :
          Summable (fun β : Fin n → ℕ => ‖pairTerm ⟨m, β⟩‖) := by
        simpa [pairTerm, norm_mul, norm_pow, mul_comm] using
          ((hInner m).2.1.mul_left (‖z‖ ^ m))
      have hPairFiberBound (m : ℕ) :
          (∑' β : Fin n → ℕ, ‖pairTerm ⟨m, β⟩‖) ≤ (K * M) * q ^ m := by
        have hsum :
            (∑' β : Fin n → ℕ, ‖pairTerm ⟨m, β⟩‖) =
              ‖z‖ ^ m * (∑' β : Fin n → ℕ,
                ‖polydiscTaylorTerm (coeff m) Y β‖) := by
          calc
            (∑' β : Fin n → ℕ, ‖pairTerm ⟨m, β⟩‖) =
                ∑' β : Fin n → ℕ,
                  ‖z‖ ^ m * ‖polydiscTaylorTerm (coeff m) Y β‖ := by
                congr 1
                funext β
                simp [pairTerm, norm_mul, norm_pow, mul_comm]
            _ = ‖z‖ ^ m * (∑' β : Fin n → ℕ,
                ‖polydiscTaylorTerm (coeff m) Y β‖) := by rw [tsum_mul_left]
        rw [hsum]
        calc
          ‖z‖ ^ m * (∑' β : Fin n → ℕ,
              ‖polydiscTaylorTerm (coeff m) Y β‖) ≤
            ‖z‖ ^ m * (K * (M * (2 / R) ^ m)) :=
              mul_le_mul_of_nonneg_left (hInner m).2.2 (pow_nonneg (norm_nonneg _) _)
          _ = (K * M) * ((2 / R) ^ m * ‖z‖ ^ m) := by ring
          _ = (K * M) * q ^ m := by
            rw [show q = (2 / R) * ‖z‖ from rfl, ← mul_pow]
      have hPairFiberBoundHalf (m : ℕ) :
          (∑' β : Fin n → ℕ, ‖pairTerm ⟨m, β⟩‖) ≤ (K * M) * (1 / 2) ^ m := by
        calc
          (∑' β : Fin n → ℕ, ‖pairTerm ⟨m, β⟩‖) ≤ (K * M) * q ^ m := hPairFiberBound m
          _ ≤ (K * M) * (1 / 2) ^ m := by
            gcongr
      have hPairNormOuter :
          Summable (fun m : ℕ => ∑' β : Fin n → ℕ, ‖pairTerm ⟨m, β⟩‖) := by
        have hgeom : Summable (fun m : ℕ => (K * M) * (1 / 2) ^ m) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (K * M)
        exact hgeom.of_nonneg_of_le
          (fun m => tsum_nonneg (fun β => norm_nonneg _)) hPairFiberBoundHalf
      have hPairNorm : Summable (fun p : Σ m : ℕ, Fin n → ℕ => ‖pairTerm p‖) := by
        apply (summable_sigma_of_nonneg (fun p => norm_nonneg (pairTerm p))).2
        exact ⟨hPairFiberSummable, hPairNormOuter⟩
      have hPairSummable : Summable pairTerm := hPairNorm.of_norm
      have hInnerScaled (m : ℕ) :
          HasSum (fun β : Fin n → ℕ => pairTerm ⟨m, β⟩) (coeff m Y * z ^ m) := by
        simpa [pairTerm, smul_eq_mul, mul_comm] using
          (hInner m).1.smul_const (z ^ m)
      have hFlat : HasSum pairTerm (f (Fin.snoc Y z)) :=
        HasSum.sigma_of_hasSum hOuter hInnerScaled hPairSummable
      have hNormGroup : HasSum
          (fun m : ℕ => ∑' β : Fin n → ℕ, ‖pairTerm ⟨m, β⟩‖)
          (∑' p : Σ m : ℕ, Fin n → ℕ, ‖pairTerm p‖) :=
        hPairNorm.hasSum.sigma (fun m => (hPairFiberSummable m).hasSum)
      have hTotalNormBound : (∑' p : Σ m : ℕ, Fin n → ℕ, ‖pairTerm p‖) ≤ 2 * K * M := by
        calc
          (∑' p : Σ m : ℕ, Fin n → ℕ, ‖pairTerm p‖) =
              ∑' m : ℕ, ∑' β : Fin n → ℕ, ‖pairTerm ⟨m, β⟩‖ := hNormGroup.tsum_eq.symm
          _ ≤ ∑' m : ℕ, (K * M) * (1 / 2) ^ m :=
              hPairNormOuter.tsum_le_tsum hPairFiberBoundHalf
                ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (K * M))
          _ = (K * M) * 2 := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)]
            norm_num
          _ = 2 * K * M := by ring
      let E := polydiscTaylorIndexEquiv n
      have htermEq (α : Fin (n + 1) → ℕ) :
          pairTerm (E.symm α) = polydiscTaylorTerm f (Fin.snoc Y z) α := by
        refine Fin.snocCases ?_ α
        intro β m
        have hpair : E.symm (Fin.snoc β m) = (⟨m, β⟩ : Σ m : ℕ, Fin n → ℕ) := by
          simp [E, polydiscTaylorIndexEquiv, Fin.snoc_last, Fin.init_snoc]
        rw [hpair]
        let wβ := (List.finRange n).flatMap (fun i => List.replicate (β i) i)
        have hzeroN : (0 : ComplexSpace n) ∈ Metric.closedBall 0 (R / 2) := by
          simp [Metric.mem_closedBall, dist_self]
          positivity
        have hzeroFull : (0 : ComplexSpace (n + 1)) ∈ Metric.closedBall 0 R := by
          simpa [Metric.mem_closedBall, dist_self] using hR.le
        have hzeroSnoc :
            Fin.snoc (α := fun _ : Fin (n + 1) => ℂ)
              (0 : ComplexSpace n) (0 : ℂ) = 0 := by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
        have hzeroU : Fin.snoc (0 : ComplexSpace n) (0 : ℂ) ∈ U := by
          rw [hzeroSnoc]
          exact hball hzeroFull
        have hzeroU' : (0 : ComplexSpace n) ∈ U' := hball' hzeroN
        have hconst := Hilbert16.AdditivePrimitives.complexProfileJet_const_mul
          hU' (hrawAn m) ((m.factorial : ℂ)⁻¹) wβ 0 hzeroU'
        have hjetConst : complexProfileJet wβ (coeff m) 0 =
            (m.factorial : ℂ)⁻¹ * complexProfileJet wβ (raw m) 0 := by
          simpa [coeff, raw] using hconst
        have hslice := polydiscTaylor_slice_jet hf hU m wβ 0 hzeroU
        have hjet : complexProfileJet wβ (coeff m) 0 =
            (m.factorial : ℂ)⁻¹ *
              complexProfileJet (List.map Fin.castSucc wβ ++
                List.replicate m (Fin.last n)) f 0 := by
          rw [hjetConst, hslice, hzeroSnoc]
        let αsnoc : Fin (n + 1) → ℕ :=
          Fin.snoc (α := fun _ : Fin (n + 1) => ℕ) β m
        have hword :
            (List.finRange (n + 1)).flatMap
              (fun i => List.replicate (αsnoc i) i) =
            List.map Fin.castSucc wβ ++ List.replicate m (Fin.last n) := by
          have hcast : ∀ i : Fin n, αsnoc i.castSucc = β i := by
            intro i
            simp [αsnoc, Fin.snoc_castSucc]
          have hlast : αsnoc (Fin.last n) = m := by
            simp [αsnoc, Fin.snoc_last]
          simp [wβ, hcast, hlast, List.finRange_succ_last, List.flatMap_append,
            List.flatMap_map, List.map_flatMap]
        have hfactorial :
            (∏ i : Fin (n + 1), ((αsnoc i).factorial : ℂ)) =
              (∏ i : Fin n, ((β i).factorial : ℂ)) * (m.factorial : ℂ) := by
          rw [Fin.prod_univ_castSucc]
          simp [αsnoc, Fin.snoc_castSucc, Fin.snoc_last]
        have hmonomial :
            (∏ i : Fin (n + 1), (Fin.snoc Y z i) ^ (αsnoc i)) =
              (∏ i : Fin n, Y i ^ β i) * z ^ m := by
          rw [Fin.prod_univ_castSucc]
          simp [αsnoc, Fin.snoc_castSucc, Fin.snoc_last]
        have hβfact : (∏ i : Fin n, ((β i).factorial : ℂ)) ≠ 0 := by
          apply Finset.prod_ne_zero_iff.mpr
          intro i hi
          exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmfact : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        simp only [pairTerm, polydiscTaylorTerm]
        rw [hjet, hword, hfactorial, hmonomial]
        field_simp [hβfact, hmfact] <;> ring
      have hTaylor : HasSum (polydiscTaylorTerm f (Fin.snoc Y z)) (f (Fin.snoc Y z)) := by
        have hReindex : HasSum (fun α => pairTerm (E.symm α)) (f (Fin.snoc Y z)) :=
          E.symm.hasSum_iff.2 hFlat
        exact HasSum.congr_fun hReindex (fun α => (htermEq α).symm)
      have hNormReindexed : HasSum
          (fun α : Fin (n + 1) → ℕ => ‖polydiscTaylorTerm f (Fin.snoc Y z) α‖)
          (∑' p : Σ m : ℕ, Fin n → ℕ, ‖pairTerm p‖) := by
        have hReindex := E.symm.hasSum_iff.2 hPairNorm.hasSum
        exact HasSum.congr_fun hReindex (fun α => by
          rw [← htermEq α]
          simp)
      have hTaylorNorm : Summable
          (fun α : Fin (n + 1) → ℕ => ‖polydiscTaylorTerm f (Fin.snoc Y z) α‖) :=
        hNormReindexed.summable
      have hTaylorNormBound :
          (∑' α : Fin (n + 1) → ℕ, ‖polydiscTaylorTerm f (Fin.snoc Y z) α‖) ≤ 2 * K * M := by
        calc
          (∑' α : Fin (n + 1) → ℕ, ‖polydiscTaylorTerm f (Fin.snoc Y z) α‖) =
              ∑' p : Σ m : ℕ, Fin n → ℕ, ‖pairTerm p‖ :=
            hTaylorNorm.hasSum.unique hNormReindexed
          _ ≤ 2 * K * M := hTotalNormBound
      have hXeq : Fin.snoc Y z = X := by
        dsimp [Y, z]
        exact Fin.snoc_init_self X
      exact ⟨by simpa [hXeq] using hTaylor,
        by simpa [hXeq] using hTaylorNorm,
        by simpa [hXeq] using hTaylorNormBound⟩

/-- A function analytic near a closed polydisc of radius `R` and bounded there by `M` is
the sum of its multi-index Taylor series on the concentric polydisc of radius `c R`, with a
constant `c` depending only on the dimension. -/
theorem exists_polydisc_taylor (n : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ (f : ComplexSpace n → ℂ) (U : Set (ComplexSpace n)) (R M : ℝ), 0 < R →
      AnalyticOnNhd ℂ f U → Metric.closedBall 0 R ⊆ U →
      (∀ X ∈ Metric.closedBall (0 : ComplexSpace n) R, ‖f X‖ ≤ M) →
      ∀ X : ComplexSpace n, ‖X‖ < c * R →
        HasSum (fun α : Fin n → ℕ =>
          complexProfileJet ((List.finRange n).flatMap (fun i => List.replicate (α i) i)) f 0 /
            (∏ i, ((α i).factorial : ℂ)) * ∏ i, X i ^ α i) (f X) := by
  obtain ⟨c, K, hc, hK, hTaylor⟩ := exists_polydisc_taylor_abs n
  refine ⟨c / 2, by positivity, ?_⟩
  intro f U R M hR hf hball hbound X hX
  let V : Set (ComplexSpace n) := Metric.ball 0 R
  have hV : IsOpen V := Metric.isOpen_ball
  have hVsubset : V ⊆ U := by
    intro Y hY
    exact hball (Metric.ball_subset_closedBall hY)
  have hfV : AnalyticOnNhd ℂ f V := by
    intro Y hY
    exact hf Y (hVsubset hY)
  have hR2 : 0 < R / 2 := by linarith
  have hballHalf : Metric.closedBall 0 (R / 2) ⊆ V := by
    intro Y hY
    rw [Metric.mem_ball, dist_zero_right]
    have hYn : ‖Y‖ ≤ R / 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hY
    linarith
  have hboundHalf : ∀ Y ∈ Metric.closedBall (0 : ComplexSpace n) (R / 2),
      ‖f Y‖ ≤ M := by
    intro Y hY
    exact hbound Y (Metric.closedBall_subset_closedBall (by linarith) hY)
  have hXhalf : ‖X‖ < c * (R / 2) := by
    calc
      ‖X‖ < (c / 2) * R := hX
      _ = c * (R / 2) := by ring
  have hresult := hTaylor f V (R / 2) M hR2 hV hfV hballHalf hboundHalf X hXhalf
  change HasSum (polydiscTaylorTerm f X) (f X)
  exact hresult.1

end Hilbert16.MixedLayers

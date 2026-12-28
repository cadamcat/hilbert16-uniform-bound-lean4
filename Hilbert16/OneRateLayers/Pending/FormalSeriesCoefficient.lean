import Hilbert16.AdditivePrimitives.Holomorphy
import Hilbert16.AdditivePrimitives.PolydiscCauchy
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.SeriesCoefficient
import Hilbert16.OneRateLayers.Pending.SeriesUniqueness
/-!
# Taylor coefficients of slow-fast series
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditivePrimitives.PolydiscCauchy
open scoped Topology

private def slowFastIndexEquiv (n : ℕ) :
    ((Fin (n + 1) → ℕ) ≃ Σ j : ℕ, (Fin n → ℕ)) :=
  ((Fin.snocEquiv (fun _ : Fin (n + 1) => ℕ)).symm).trans
    (Equiv.sigmaEquivProd ℕ (Fin n → ℕ)).symm

private def slowFastCoefficient {n : ℕ} (c : ℕ → (Fin n → ℕ) → ℂ) (J : ℕ)
    (α : Fin (n + 1) → ℕ) : ℂ :=
  if α (Fin.last n) < J then c (α (Fin.last n)) (fun i => α (Fin.castAdd 1 i)) else 0

private theorem slowFastIndexEquiv_symm_apply (n j : ℕ) (ν : Fin n → ℕ) :
    (slowFastIndexEquiv n).symm ⟨j, ν⟩ = Fin.append ν (fun _ : Fin 1 => j) := by
  change Fin.snoc ν j = Fin.append ν (fun _ : Fin 1 => j)
  exact (Fin.append_right_eq_snoc ν (fun _ : Fin 1 => j)).symm

private theorem slowFastCoefficient_append {n : ℕ} (c : ℕ → (Fin n → ℕ) → ℂ)
    (J j : ℕ) (ν : Fin n → ℕ) :
    slowFastCoefficient c J (Fin.append ν (fun _ : Fin 1 => j)) =
      if j < J then c j ν else 0 := by
  have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := by
    ext
    simp [Fin.last]
  rw [slowFastCoefficient, hl]
  simp [Fin.append_left, Fin.append_right]

private theorem additiveFastDegree_append {n : ℕ} (μ : Fin n → ℕ) (j : ℕ) :
    additiveFastDegree (Fin.append μ (fun _ : Fin 1 => j)) = additiveFastDegree μ + j := by
  simp [additiveFastDegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem fastMonomial_append {n : ℕ} (Z : ComplexSpace (n + 1))
    (μ : Fin n → ℕ) (j : ℕ) :
    fastMonomial Z (Fin.append μ (fun _ : Fin 1 => j)) =
      fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ * Z (Fin.last n) ^ j := by
  have hsplit := Fin.prod_univ_add
    (fun i : Fin (n + 1) => Z i ^ Fin.append μ (fun _ : Fin 1 => j) i)
  rw [fastMonomial, hsplit]
  have hleft :
      (∏ i : Fin n, Z (Fin.castAdd 1 i) ^ Fin.append μ (fun _ : Fin 1 => j) (Fin.castAdd 1 i)) =
        fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ := by
    unfold fastMonomial
    apply Finset.prod_congr rfl
    intro i hi
    simp [Fin.append_left]
  have hright :
      (∏ i : Fin 1, Z (Fin.natAdd n i) ^ Fin.append μ (fun _ : Fin 1 => j) (Fin.natAdd n i)) =
        Z (Fin.last n) ^ j := by
    rw [Fin.prod_univ_one]
    have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := by
      ext
      simp [Fin.last]
    rw [hl]
    simp [Fin.append_right]
  rw [hleft, hright]

private theorem slowFastCoefficient_weight_summable {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (c : ℕ → (Fin n → ℕ) → ℂ) (J : ℕ)
    (hc : ∀ j, Summable (fun μ : Fin n → ℕ => ‖c j μ‖ * ρ ^ additiveFastDegree μ)) :
    Summable (fun α : Fin (n + 1) → ℕ =>
      ‖slowFastCoefficient c J α‖ * ρ ^ additiveFastDegree α) := by
  classical
  let F : (Σ j : ℕ, (Fin n → ℕ)) → ℝ := fun p =>
    ‖slowFastCoefficient c J ((slowFastIndexEquiv n).symm p)‖ *
      ρ ^ additiveFastDegree ((slowFastIndexEquiv n).symm p)
  have hinner : ∀ j, Summable (fun μ : Fin n → ℕ => F ⟨j, μ⟩) := by
    intro j
    by_cases hj : j < J
    · have h := (hc j).mul_right (ρ ^ j)
      refine h.congr ?_
      intro μ
      change ‖c j μ‖ * ρ ^ additiveFastDegree μ * ρ ^ j =
        ‖slowFastCoefficient c J ((slowFastIndexEquiv n).symm ⟨j, μ⟩)‖ *
          ρ ^ additiveFastDegree ((slowFastIndexEquiv n).symm ⟨j, μ⟩)
      rw [slowFastIndexEquiv_symm_apply, slowFastCoefficient_append]
      simp only [if_pos hj]
      rw [additiveFastDegree_append, pow_add]
      ring
    · have hz : ∀ μ : Fin n → ℕ, F ⟨j, μ⟩ = 0 := by
        intro μ
        change ‖slowFastCoefficient c J ((slowFastIndexEquiv n).symm ⟨j, μ⟩)‖ *
          ρ ^ additiveFastDegree ((slowFastIndexEquiv n).symm ⟨j, μ⟩) = 0
        rw [slowFastIndexEquiv_symm_apply, slowFastCoefficient_append]
        simp [hj]
      have hz' : ∀ μ : Fin n → ℕ, (0 : ℝ) = F ⟨j, μ⟩ := fun μ => (hz μ).symm
      simpa using (summable_zero : Summable (fun _ : Fin n → ℕ => (0 : ℝ))).congr hz'
  have houter : Summable (fun j : ℕ => ∑' μ : Fin n → ℕ, F ⟨j, μ⟩) := by
    apply summable_of_ne_finset_zero (s := Finset.range J)
    intro j hj
    have hj' : ¬ j < J := by simpa [Finset.mem_range] using hj
    have hzero : ∀ μ : Fin n → ℕ, F ⟨j, μ⟩ = 0 := by
      intro μ
      change ‖slowFastCoefficient c J ((slowFastIndexEquiv n).symm ⟨j, μ⟩)‖ *
        ρ ^ additiveFastDegree ((slowFastIndexEquiv n).symm ⟨j, μ⟩) = 0
      rw [slowFastIndexEquiv_symm_apply, slowFastCoefficient_append]
      simp [hj']
    simp [hzero]
  have hF : Summable F := by
    apply (summable_sigma_of_nonneg (f := F) (fun p => by
      dsimp [F]
      positivity)).2
    exact ⟨hinner, houter⟩
  simpa [F, Function.comp_def] using (slowFastIndexEquiv n).summable_iff.mpr hF

private theorem norm_fastMonomial_le {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (Z : ComplexSpace m) (hZ : ‖Z‖ ≤ ρ) (α : Fin m → ℕ) :
    ‖fastMonomial Z α‖ ≤ ρ ^ additiveFastDegree α := by
  unfold fastMonomial additiveFastDegree
  rw [norm_prod]
  simp_rw [norm_pow]
  calc
    (∏ i : Fin m, ‖Z i‖ ^ α i) ≤ ∏ i : Fin m, ρ ^ α i := by
      apply Finset.prod_le_prod₀
      · intro i hi
        positivity
      · intro i hi
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm Z i |>.trans hZ) _
    _ = ρ ^ ∑ i : Fin m, α i := by rw [Finset.prod_pow_eq_pow_sum]

private theorem analyticOnNhd_weightedFastSeries {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (a : (Fin m → ℕ) → ℂ)
    (ha : Summable (fun α : Fin m → ℕ => ‖a α‖ * ρ ^ additiveFastDegree α)) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace m => ∑' α, a α * fastMonomial Z α)
      (Metric.ball 0 ρ) := by
  classical
  let g : ComplexSpace m → ℂ := fun Z => ∑' α, a α * fastMonomial Z α
  intro x hx
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hx)
  let R : ℝ := r / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hclosed : Metric.closedBall x R ⊆ Metric.ball 0 ρ := by
    intro y hy
    apply hrs
    rw [Metric.mem_ball, dist_eq_norm]
    have hRr : R < r := by dsimp [R]; linarith
    have hy' : ‖y - x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    exact lt_of_le_of_lt hy' hRr
  let fterm : (Fin m → ℕ) → ComplexSpace m → ℂ := fun α y =>
    a α * fastMonomial (x + y) α
  have hfterm : ∀ α, DifferentiableOn ℂ (fterm α) (Metric.closedBall 0 R) := by
    intro α y hy
    have htrans : Differentiable ℂ (fun y : ComplexSpace m => x + y) := by fun_prop
    have hpoly : Differentiable ℂ (fun z : ComplexSpace m => a α * fastMonomial z α) := by
      unfold fastMonomial
      fun_prop
    exact (hpoly (x + y)).comp y htrans.differentiableAt |>.differentiableWithinAt
  have hftermBound : ∀ α y, y ∈ Metric.closedBall 0 R →
      ‖fterm α y‖ ≤ ‖a α‖ * ρ ^ additiveFastDegree α := by
    intro α y hy
    have hxy : x + y ∈ Metric.ball 0 ρ := hclosed (by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [Metric.mem_closedBall, dist_zero_right, dist_eq_norm] using hy)
    have hxy' : ‖x + y‖ ≤ ρ := by
      have hlt : ‖x + y‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hxy
      exact hlt.le
    dsimp [fterm]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fastMonomial_le hρ.le _ hxy' _)
      (norm_nonneg _)
  let B : (Fin m → ℕ) → C((Fin m → RadiusCircle R), ℂ) := fun α =>
    torusBoundary hR.le (fterm α) (hfterm α).continuousOn
  have hBbound : ∀ α, ‖B α‖ ≤ ‖a α‖ * ρ ^ additiveFastDegree α := by
    intro α
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _))).2
    intro ζ
    change ‖fterm α (torusVal m R ζ)‖ ≤ _
    exact hftermBound α _ (torusVal_mem_closedBall hR.le ζ)
  have hBsum : Summable B := ha.of_norm_bounded hBbound
  let Bsum : C((Fin m → RadiusCircle R), ℂ) := ∑' α, B α
  have hpoint : ∀ y, y ∈ Metric.ball 0 R →
      cauchyTransform hR.le Bsum y = g (x + y) := by
    intro y hy
    let K : C((Fin m → RadiusCircle R), ℂ) := ∏ i, torusResolvent i y
    let L : C((Fin m → RadiusCircle R), ℂ) →L[ℂ] ℂ :=
      (iteratedCauchyFunctional R hR.le m).comp
        (ContinuousLinearMap.mulLeftRight ℂ _ (1 : C((Fin m → RadiusCircle R), ℂ)) K)
    have hL (F : C((Fin m → RadiusCircle R), ℂ)) :
        L F = cauchyTransform hR.le F y := by
      simp [L, K, cauchyTransform, ContinuousLinearMap.mulLeftRight_apply, mul_comm]
    have hmap := L.map_tsum hBsum
    have htermEq (α : Fin m → ℕ) : L (B α) = fterm α y := by
      rw [hL]
      exact cauchyTransform_eq hR (hfterm α) hy
    calc
      cauchyTransform hR.le Bsum y = L Bsum := (hL Bsum).symm
      _ = ∑' α, L (B α) := hmap
      _ = ∑' α, fterm α y := tsum_congr htermEq
      _ = g (x + y) := rfl
  have hlocal : (fun y : ComplexSpace m => g (x + y)) =ᶠ[𝓝 0]
      (fun y => cauchyTransform hR.le Bsum y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with y hy
    exact (hpoint y hy).symm
  have hlocalAnalytic : AnalyticAt ℂ (fun y : ComplexSpace m => g (x + y)) 0 :=
    (analyticAt_cauchyTransform hR Bsum (Metric.mem_ball_self hR)).congr hlocal.symm
  have hlocalAnalytic' : AnalyticAt ℂ (fun y : ComplexSpace m => g (x + y)) (x - x) := by
    simpa only [sub_self] using hlocalAnalytic
  have hcomp := hlocalAnalytic'.comp (f := fun y => y - x)
    (analyticAt_id.sub analyticAt_const)
  simpa [Function.comp_def, add_sub_cancel] using hcomp

/- Proof sketch. For `‖Z‖ < ρ` (sup norm) `‖fastMonomial (Z ∘ castAdd 1) μ‖ ≤ ρ ^ additiveFastDegree μ`, so each inner series converges absolutely, uniformly on the ball (Weierstrass M-test, `tendstoUniformlyOn_tsum`). Analyticity: finite partial sums are polynomials in the coordinates; the uniform limit of differentiable functions is differentiable (`TendstoUniformlyOn.differentiableOn`/`TendstoLocallyUniformlyOn.differentiableOn`), and `Hilbert16.AdditivePrimitives.analyticOnNhd_of_differentiableOn_complexSpace` (or `DifferentiableOn.analyticOnNhd` in finite dimension) gives analyticity on the open ball. Coefficients: by `multiTaylorCoefficient_eq_of_hasSum` with `b a = if a (last) < J then c (a last) (a ∘ castAdd 1) else 0`. Reindex `Fin (n + 1) → ℕ ≃ (Fin n → ℕ) × ℕ` (`a ↦ (a ∘ castAdd 1, a last)`, inverse `(ν, j) ↦ Fin.append ν (fun _ => j)`); `fastMonomial Z (Fin.append ν (fun _ => j)) = fastMonomial (Z ∘ castAdd 1) ν * Z last ^ j` (`Fin.prod_univ_castSucc`); the HasSum over the product follows from the finite sum over `j < J` (zero for `j ≥ J`) of the absolutely convergent inner series (`HasSum.mul_left`, `hasSum_sum`, `HasSum.prod_fiberwise` converse via summable norms / `HasSum.sigma`). Finally `b (Fin.append ν (fun _ => j)) = if j < J then c j ν else 0`. -/
/-- A finite sum over slow degrees of absolutely convergent fast series is analytic on the ball of convergence, and its Taylor coefficients are the series coefficients. -/
theorem slowFastSeries_coefficients {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (c : ℕ → (Fin n → ℕ) → ℂ)
    (J : ℕ) (hc : ∀ j, Summable (fun μ : Fin n → ℕ => ‖c j μ‖ * ρ ^ additiveFastDegree μ)) :
    AnalyticOnNhd ℂ (fun Z : ComplexSpace (n + 1) => ∑ j ∈ Finset.range J,
        Z (Fin.last n) ^ j * ∑' μ, c j μ * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ)
      (Metric.ball 0 ρ) ∧
    ∀ (ν : Fin n → ℕ) (j : ℕ), multiTaylorCoefficient (fun Z : ComplexSpace (n + 1) =>
        ∑ j ∈ Finset.range J,
          Z (Fin.last n) ^ j * ∑' μ, c j μ * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ)
        (Fin.append ν (fun _ : Fin 1 => j)) = if j < J then c j ν else 0 := by
  classical
  let b : (Fin (n + 1) → ℕ) → ℂ := slowFastCoefficient c J
  let q : (Fin (n + 1) → ℕ) → ComplexSpace (n + 1) → ℂ :=
    fun α Z => b α * fastMonomial Z α
  let g : ComplexSpace (n + 1) → ℂ := fun Z => ∑' α, q α Z
  have hweight := slowFastCoefficient_weight_summable hρ c J hc
  have hseriesPoint : ∀ Z : ComplexSpace (n + 1), ‖Z‖ < ρ →
      Summable (fun α : Fin (n + 1) → ℕ => b α * fastMonomial Z α) := by
    intro Z hZ
    apply hweight.of_norm_bounded
    intro α
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_fastMonomial_le hρ.le Z hZ.le α) (norm_nonneg _)
  have hg : AnalyticOnNhd ℂ g (Metric.ball 0 ρ) := by
    simpa [g, q, b] using analyticOnNhd_weightedFastSeries hρ b hweight
  have hrepresentation : ∀ Z : ComplexSpace (n + 1), ‖Z‖ < ρ →
      HasSum (fun α => b α * fastMonomial Z α)
        (∑ j ∈ Finset.range J,
          Z (Fin.last n) ^ j * ∑' μ, c j μ *
            fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ) := by
    intro Z hZ
    let E := slowFastIndexEquiv n
    let fσ : (Σ j : ℕ, (Fin n → ℕ)) → ℂ := fun p =>
      b (E.symm p) * fastMonomial Z (E.symm p)
    let outer : ℕ → ℂ := fun j =>
      if j < J then Z (Fin.last n) ^ j *
        ∑' μ : Fin n → ℕ, c j μ * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ else 0
    have hseries := hseriesPoint Z hZ
    have hpointwise (α : Fin (n + 1) → ℕ) :
        b α * fastMonomial Z α = fσ (E α) := by
      change b α * fastMonomial Z α =
        b (E.symm (E α)) * fastMonomial Z (E.symm (E α))
      rw [E.symm_apply_apply]
    have hσsummable : Summable fσ := by
      exact E.summable_iff.mp (hseries.congr hpointwise)
    have houterSummable : Summable outer := by
      apply summable_of_ne_finset_zero (s := Finset.range J)
      intro j hj
      have hj' : ¬ j < J := by simpa [Finset.mem_range] using hj
      simp [outer, hj']
    have houterEq : (∑' j : ℕ, outer j) =
        ∑ j ∈ Finset.range J, Z (Fin.last n) ^ j *
          ∑' μ : Fin n → ℕ, c j μ * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ := by
      calc
        (∑' j : ℕ, outer j) = ∑ j ∈ Finset.range J, outer j :=
          tsum_eq_sum (s := Finset.range J) (fun j hj => by
            have hj' : ¬ j < J := by simpa [Finset.mem_range] using hj
            simp [outer, hj'])
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [outer, Finset.mem_range.mp hj]
    have houter : HasSum outer
        (∑ j ∈ Finset.range J, Z (Fin.last n) ^ j *
          ∑' μ : Fin n → ℕ, c j μ * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ) := by
      rw [← houterEq]
      exact houterSummable.hasSum
    have hinner : ∀ j, HasSum (fun μ : Fin n → ℕ => fσ ⟨j, μ⟩) (outer j) := by
      intro j
      by_cases hj : j < J
      · have hμ : Summable (fun μ : Fin n → ℕ =>
            c j μ * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ) := by
          apply (hc j).of_norm_bounded
          intro μ
          rw [norm_mul]
          have hfast : ‖(fun i => Z (Fin.castAdd 1 i))‖ ≤ ρ := by
            apply (pi_norm_le_iff_of_nonneg hρ.le).2
            intro i
            exact (norm_le_pi_norm Z (Fin.castAdd 1 i)).trans hZ.le
          exact mul_le_mul_of_nonneg_left
            (norm_fastMonomial_le hρ.le _ hfast μ) (norm_nonneg _)
        have hmul := hμ.hasSum.mul_left (Z (Fin.last n) ^ j)
        have heq : (fun μ : Fin n → ℕ => fσ ⟨j, μ⟩) =
            fun μ => Z (Fin.last n) ^ j *
              (c j μ * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ) := by
          funext μ
          change slowFastCoefficient c J ((slowFastIndexEquiv n).symm ⟨j, μ⟩) *
              fastMonomial Z ((slowFastIndexEquiv n).symm ⟨j, μ⟩) = _
          rw [slowFastIndexEquiv_symm_apply, slowFastCoefficient_append]
          simp [hj, fastMonomial_append, mul_assoc, mul_left_comm, mul_comm]
        have hmul' : HasSum (fun μ : Fin n → ℕ => fσ ⟨j, μ⟩) (outer j) := by
          rw [heq]
          simpa [outer, hj] using hmul
        exact hmul'
      · have hzero : (fun μ : Fin n → ℕ => fσ ⟨j, μ⟩) = fun _ => (0 : ℂ) := by
          funext μ
          change slowFastCoefficient c J ((slowFastIndexEquiv n).symm ⟨j, μ⟩) *
              fastMonomial Z ((slowFastIndexEquiv n).symm ⟨j, μ⟩) = 0
          rw [slowFastIndexEquiv_symm_apply, slowFastCoefficient_append]
          simp [hj]
        rw [hzero]
        simp [outer, hj]
    have hσ : HasSum fσ
        (∑ j ∈ Finset.range J, Z (Fin.last n) ^ j *
          ∑' μ : Fin n → ℕ, c j μ * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ) :=
      HasSum.sigma_of_hasSum houter hinner hσsummable
    have htsumEq : (∑' α : Fin (n + 1) → ℕ, b α * fastMonomial Z α) =
        ∑ j ∈ Finset.range J, Z (Fin.last n) ^ j *
          ∑' μ : Fin n → ℕ, c j μ * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ := by
      calc
        (∑' α : Fin (n + 1) → ℕ, b α * fastMonomial Z α) =
            ∑' α : Fin (n + 1) → ℕ, fσ (E α) := tsum_congr hpointwise
        _ = ∑' p : Σ j : ℕ, (Fin n → ℕ), fσ p := E.tsum_eq fσ
        _ = _ := hσ.tsum_eq
    rw [← htsumEq]
    exact hseries.hasSum
  have hcoeff : multiTaylorCoefficient g = b :=
    multiTaylorCoefficient_eq_of_hasSum hρ hg (fun Z hZ => by
      simpa [g, q] using (hseriesPoint Z hZ).hasSum)
  refine ⟨?_, ?_⟩
  · intro Z hZ
    apply (hg Z hZ).congr
    filter_upwards [Metric.isOpen_ball.mem_nhds hZ] with W hW
    exact (hrepresentation W (by simpa [Metric.mem_ball, dist_zero_right] using hW)).tsum_eq
  · intro ν j
    have hTaylor : multiTaylorCoefficient
        (fun Z : ComplexSpace (n + 1) =>
          ∑ k ∈ Finset.range J,
            Z (Fin.last n) ^ k * ∑' μ, c k μ *
              fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ)
        (Fin.append ν (fun _ : Fin 1 => j)) =
        multiTaylorCoefficient g (Fin.append ν (fun _ : Fin 1 => j)) := by
      unfold multiTaylorCoefficient
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_congr Metric.isOpen_ball
        (fun Z hZ => by
          exact (hrepresentation Z (by simpa [Metric.mem_ball, dist_zero_right] using hZ)).tsum_eq.symm)
        _ 0 (Metric.mem_ball_self hρ)]
    calc
      _ = multiTaylorCoefficient g (Fin.append ν (fun _ : Fin 1 => j)) := hTaylor
      _ = b (Fin.append ν (fun _ : Fin 1 => j)) := congrFun hcoeff _
      _ = if j < J then c j ν else 0 := by
        change slowFastCoefficient c J (Fin.append ν (fun _ : Fin 1 => j)) = _
        exact slowFastCoefficient_append c J j ν

end Hilbert16.OneRateLayers

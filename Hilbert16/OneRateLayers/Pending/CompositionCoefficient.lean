import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.OneRateLayers.CoefficientBasics
import Hilbert16.OneRateLayers.FormalBasics
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
import Hilbert16.OneRateLayers.Pending.PolynomialCoefficient
import Hilbert16.OneRateLayers.Pending.TaylorRemainder
import Hilbert16.OneRateLayers.Pending.WeightedVanishing
/-!
# Taylor coefficients of a substitution in the last variable
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Asymptotics Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/- Proof sketch. Let `Y Z = Fin.snoc (Z ∘ castSucc) (φ Z)`, `P = finiteFastPolynomial N (multiTaylorCoefficient F)`, `Q = finiteFastPolynomial N (multiTaylorCoefficient φ)`, `Y' Z = Fin.snoc (Z ∘ castSucc) (eval Z Q)`. (1) `φ 0 = 0` and `φ` differentiable at `0` give `‖Y Z‖ ≤ L ‖Z‖` near `0`, so `Y Z → 0` and the composite is analytic near `0` (`AnalyticAt.comp`). (2) `multiTaylor_remainder_isBigO` for `F`, composed with `Y` (`IsBigO.comp_tendsto` and `‖Y Z‖ ^ (N+1) ≤ L ^ (N+1) ‖Z‖ ^ (N+1)`): `F (Y Z) - eval (Y Z) P = O(‖Z‖ ^ (N + 1))`. (3) `multiTaylor_remainder_isBigO` for `φ`: `‖Y Z - Y' Z‖ = ‖φ Z - eval Z Q‖ = O(‖Z‖ ^ (N + 1))`; polynomial evaluation is locally Lipschitz near `0` (`ContDiff` ⇒ bounded derivative on a ball, `Convex.norm_image_sub_le_of_norm_fderiv_le`), so `eval (Y Z) P - eval (Y' Z) P = O(‖Z‖ ^ (N + 1))`. (4) `eval (Y' Z) P = eval Z (eval₂Hom C (lastSubst Q) P)` (`MvPolynomial.eval₂_comp_left`/`eval_eval₂Hom`-type identity: both are ring homs in `P` agreeing on `C` and on each `X i`, with `lastSubst` and `Fin.snoc` cases `i < n` / `i = last`). (5) The difference of the composite and that polynomial function is `O(‖Z‖ ^ (N + 1))`; `multiTaylorCoefficient_eq_zero_of_weighted` with `w = 1`, `K = N` kills its coefficients of total degree `≤ N`; conclude with `multiTaylorCoefficient_sub` and `multiTaylorCoefficient_eval`. -/
private lemma eval_snoc_lastSubst {n : ℕ} (P Q : MvPolynomial (Fin (n + 1)) ℂ)
    (z : ComplexSpace (n + 1)) :
    MvPolynomial.eval
        (Fin.snoc (α := fun _ : Fin (n + 1) => ℂ)
          (fun i => z (Fin.castSucc i)) (MvPolynomial.eval z Q)) P =
      MvPolynomial.eval z
        (MvPolynomial.eval₂Hom MvPolynomial.C (lastSubst Q) P) := by
  classical
  let Y : ComplexSpace (n + 1) :=
    Fin.snoc (α := fun _ : Fin (n + 1) => ℂ)
      (fun i => z (Fin.castSucc i)) (MvPolynomial.eval z Q)
  have hmap : MvPolynomial.eval Y =
      (MvPolynomial.eval z).comp
        (MvPolynomial.eval₂Hom MvPolynomial.C (lastSubst Q)) := by
    apply MvPolynomial.ringHom_ext'
    · ext c
      simp
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Y, lastSubst]
      · simp [Y, lastSubst]
  change (MvPolynomial.eval Y) P =
    ((MvPolynomial.eval z).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C (lastSubst Q))) P
  exact congrArg (fun f : MvPolynomial (Fin (n + 1)) ℂ →+* ℂ => f P) hmap

private lemma analyticAt_complexCoordinate {m : ℕ} (i : Fin m) (z : ComplexSpace m) :
    AnalyticAt ℂ (fun x : ComplexSpace m => x i) z :=
  (ContinuousLinearMap.proj i : ComplexSpace m →L[ℂ] ℂ).analyticAt z

private lemma analyticAt_eval_mvPolynomial {m : ℕ} (P : MvPolynomial (Fin m) ℂ)
    (z : ComplexSpace m) :
    AnalyticAt ℂ (fun x : ComplexSpace m => MvPolynomial.eval x P) z := by
  classical
  letI : NormedAddCommGroup ℂ := Complex.instNormedAddCommGroup
  letI : NormedSpace ℂ ℂ := RCLike.innerProductSpace.toNormedSpace
  induction P using MvPolynomial.induction_on with
  | C c =>
      simp only [MvPolynomial.eval_C]
      exact analyticAt_const
  | add p q hp hq =>
      simp only [MvPolynomial.eval_add]
      have heq : (fun x : ComplexSpace m => MvPolynomial.eval x p +
          MvPolynomial.eval x q) =
          (fun x : ComplexSpace m => MvPolynomial.eval x p) +
            (fun x : ComplexSpace m => MvPolynomial.eval x q) := by
        funext x
        rfl
      rw [heq]
      exact hp.add hq
  | mul_X p i hp =>
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      have heq : (fun x : ComplexSpace m => MvPolynomial.eval x p * x i) =
          (fun x : ComplexSpace m => MvPolynomial.eval x p) •
            (fun x : ComplexSpace m => x i) := by
        funext x
        simp [smul_eq_mul]
      rw [heq]
      exact hp.smul (analyticAt_complexCoordinate i z)

/-- Substituting an analytic function without constant term for the last variable of an analytic function: below total degree `N` the Taylor coefficients of the composite are those of the substitution of the degree-`N` Taylor polynomials. -/
theorem multiTaylorCoefficient_comp_last {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {F φ : ComplexSpace (n + 1) → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.ball 0 ρ))
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 ρ)) (hφ0 : φ 0 = 0) (N : ℕ)
    (α : Fin (n + 1) → ℕ) (hα : ∑ i, α i ≤ N) :
    multiTaylorCoefficient (fun Z : ComplexSpace (n + 1) =>
        F (Fin.snoc (α := fun _ => ℂ) (fun i => Z (Fin.castSucc i)) (φ Z))) α =
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (lastSubst (finiteFastPolynomial N (multiTaylorCoefficient φ)))
          (finiteFastPolynomial N (multiTaylorCoefficient F))).coeff
        (Finsupp.equivFunOnFinite.symm α) := by
  classical
  let E := ComplexSpace (n + 1)
  let P := finiteFastPolynomial N (multiTaylorCoefficient F)
  let Q := finiteFastPolynomial N (multiTaylorCoefficient φ)
  let Y : E → E := fun z =>
    Fin.snoc (α := fun _ : Fin (n + 1) => ℂ)
      (fun i => z (Fin.castSucc i)) (φ z)
  let Y' : E → E := fun z =>
    Fin.snoc (α := fun _ : Fin (n + 1) => ℂ)
      (fun i => z (Fin.castSucc i)) (MvPolynomial.eval z Q)
  let H : E → ℂ := fun z => MvPolynomial.eval z P
  let W := MvPolynomial.eval₂Hom MvPolynomial.C (lastSubst Q) P
  let R : E → ℂ := fun z => F (Y z) - MvPolynomial.eval z W
  have hφ0coeff : multiTaylorCoefficient φ (fun _ : Fin (n + 1) => 0) = φ 0 := by
    simp [multiTaylorCoefficient, List.flatMap,
      Hilbert16.Blueprint.Elimination.complexProfileJet]
  have hQ0 : MvPolynomial.eval (0 : E) Q = 0 := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    simpa [Q, finiteFastPolynomial_coeff, hφ0coeff, hφ0]
  have hY0 : Y 0 = 0 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Y, Fin.snoc_last, Pi.zero_apply]
      exact hφ0
    · simp [Y, Fin.snoc_castSucc, Pi.zero_apply]
  have hYanalytic0 : AnalyticAt ℂ Y (0 : E) := by
    apply AnalyticAt.pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Y] using hφ 0 (Metric.mem_ball_self hρ)
    · simpa [Y] using analyticAt_complexCoordinate (Fin.castSucc j) (0 : E)
  have hYtendsto : Tendsto Y (𝓝 (0 : E)) (𝓝 (0 : E)) := by
    have hcont : ContinuousAt Y (0 : E) := hYanalytic0.continuousAt
    change Tendsto Y (𝓝 (0 : E)) (𝓝 (Y 0)) at hcont
    rw [hY0] at hcont
    exact hcont
  have hYbigO : (fun z : E => Y z) =O[𝓝 (0 : E)] fun z => z := by
    simpa [hY0] using hYanalytic0.differentiableAt.isBigO_sub
  have hYnorm : (fun z : E => ‖Y z‖) =O[𝓝 (0 : E)] fun z => ‖z‖ :=
    hYbigO.norm_norm
  have hQanalytic : AnalyticOnNhd ℂ (fun z : E => MvPolynomial.eval z Q) Set.univ := by
    intro z hz
    exact analyticAt_eval_mvPolynomial Q z
  have hY'0 : Y' 0 = 0 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Y', Fin.snoc_last, Pi.zero_apply]
      exact hQ0
    · simp [Y', Fin.snoc_castSucc, Pi.zero_apply]
  have hY'analytic0 : AnalyticAt ℂ Y' (0 : E) := by
    apply AnalyticAt.pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Y'] using hQanalytic 0 (Set.mem_univ _)
    · simpa [Y'] using analyticAt_complexCoordinate (Fin.castSucc j) (0 : E)
  have hY'tendsto : Tendsto Y' (𝓝 (0 : E)) (𝓝 (0 : E)) := by
    have hcont : ContinuousAt Y' (0 : E) := hY'analytic0.continuousAt
    change Tendsto Y' (𝓝 (0 : E)) (𝓝 (Y' 0)) at hcont
    rw [hY'0] at hcont
    exact hcont
  have hHanalytic : AnalyticOnNhd ℂ H Set.univ := by
    intro z hz
    exact analyticAt_eval_mvPolynomial P z
  have hHanalytic0 : AnalyticAt ℂ H (0 : E) := hHanalytic 0 (Set.mem_univ _)
  have hHlip := hHanalytic0.contDiffAt.exists_lipschitzOnWith
  rcases hHlip with ⟨K, V, hV, hLip⟩
  have hYV : ∀ᶠ z in 𝓝 (0 : E), Y z ∈ V := hYtendsto.eventually hV
  have hY'V : ∀ᶠ z in 𝓝 (0 : E), Y' z ∈ V := hY'tendsto.eventually hV
  have hLipBound : (fun z : E => H (Y z) - H (Y' z)) =O[𝓝 (0 : E)]
      (fun z => ‖Y z - Y' z‖) := by
    apply IsBigO.of_bound (K : ℝ)
    filter_upwards [hYV, hY'V] with z hz hz'
    have h := hLip.dist_le_mul (Y z) hz (Y' z) hz'
    rw [dist_eq_norm_sub, dist_eq_norm_sub] at h
    simpa using h
  have hYdeltaNorm (z : E) : ‖Y z - Y' z‖ = ‖φ z - MvPolynomial.eval z Q‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change ‖(Fin.snoc (α := fun _ : Fin (n + 1) => ℂ)
          (fun i => z (Fin.castSucc i)) (φ z)) (Fin.last n) -
          (Fin.snoc (α := fun _ : Fin (n + 1) => ℂ)
            (fun i => z (Fin.castSucc i)) (MvPolynomial.eval z Q)) (Fin.last n)‖ ≤ _
        rw [Fin.snoc_last, Fin.snoc_last]
      · change ‖(Fin.snoc (α := fun _ : Fin (n + 1) => ℂ)
          (fun i => z (Fin.castSucc i)) (φ z)) (Fin.castSucc j) -
          (Fin.snoc (α := fun _ : Fin (n + 1) => ℂ)
            (fun i => z (Fin.castSucc i)) (MvPolynomial.eval z Q)) (Fin.castSucc j)‖ ≤ _
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        simp
    · have hlast := norm_le_pi_norm (Y z - Y' z) (Fin.last n)
      change ‖(Y z - Y' z) (Fin.last n)‖ ≤ ‖Y z - Y' z‖ at hlast
      have hcoord : (Y z - Y' z) (Fin.last n) =
          φ z - MvPolynomial.eval z Q := by
        change (Fin.snoc (α := fun _ : Fin (n + 1) => ℂ)
            (fun i => z (Fin.castSucc i)) (φ z)) (Fin.last n) -
          (Fin.snoc (α := fun _ : Fin (n + 1) => ℂ)
            (fun i => z (Fin.castSucc i)) (MvPolynomial.eval z Q)) (Fin.last n) = _
        rw [Fin.snoc_last, Fin.snoc_last]
      rw [hcoord] at hlast
      exact hlast
  have hdeltaNorm : (fun z : E => ‖Y z - Y' z‖) =O[𝓝 (0 : E)]
      (fun z => ‖z‖ ^ (N + 1)) := by
    have heq : (fun z : E => ‖Y z - Y' z‖) =
        fun z => ‖φ z - MvPolynomial.eval z Q‖ := by
      funext z
      exact hYdeltaNorm z
    rw [heq]
    have hremφ : (fun z : E => φ z - MvPolynomial.eval z Q) =O[𝓝 (0 : E)]
        (fun z => ‖z‖ ^ (N + 1)) := by
      simpa [Q] using (multiTaylor_remainder_isBigO hρ hφ N)
    exact hremφ.norm_left
  have hPdiff : (fun z : E => H (Y z) - H (Y' z)) =O[𝓝 (0 : E)]
      (fun z => ‖z‖ ^ (N + 1)) := hLipBound.trans hdeltaNorm
  have hremF : (fun z : E => F z - MvPolynomial.eval z P) =O[𝓝 (0 : E)]
      (fun z => ‖z‖ ^ (N + 1)) := by
    simpa [P] using (multiTaylor_remainder_isBigO hρ hF N)
  have hFcomp : (fun z : E => F (Y z) - H (Y z)) =O[𝓝 (0 : E)]
      (fun z => ‖z‖ ^ (N + 1)) := by
    have hcomp := hremF.comp_tendsto hYtendsto
    have hcomp' : (fun z : E => F (Y z) - H (Y z)) =O[𝓝 (0 : E)]
        (fun z => ‖Y z‖ ^ (N + 1)) := by
      change (fun z : E => F (Y z) - MvPolynomial.eval (Y z) P) =O[𝓝 (0 : E)]
        (fun z => ‖Y z‖ ^ (N + 1))
      exact hcomp
    exact hcomp'.trans (hYnorm.pow (N + 1))
  have hBigO : R =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (N + 1)) := by
    have hsub (z : E) : H (Y' z) = MvPolynomial.eval z W := by
      simpa [H, W, Y'] using eval_snoc_lastSubst P Q z
    have heq : R = fun z : E =>
        (F (Y z) - H (Y z)) + (H (Y z) - H (Y' z)) := by
      funext z
      simp only [R]
      rw [hsub]
      ring
    rw [heq]
    exact hFcomp.add hPdiff
  have hYimage : ∀ᶠ z in 𝓝 (0 : E), Y z ∈ Metric.ball 0 ρ :=
    hYtendsto.eventually (Metric.ball_mem_nhds _ hρ)
  obtain ⟨rY, hrY, hYball⟩ := Metric.eventually_nhds_iff_ball.mp hYimage
  obtain ⟨C, hCpos, hCwith⟩ := hBigO.exists_pos
  have hCevent : ∀ᶠ z in 𝓝 (0 : E), ‖R z‖ ≤ C * ‖‖z‖ ^ (N + 1)‖ :=
    hCwith.bound
  obtain ⟨rB, hrB, hBball⟩ := Metric.eventually_nhds_iff_ball.mp hCevent
  let r : ℝ := min rY (min ρ rB)
  have hr : 0 < r := lt_min hrY (lt_min hρ hrB)
  have hrYle : r ≤ rY := by
    dsimp [r]
    exact min_le_left _ _
  have hrρle : r ≤ ρ := by
    dsimp [r]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hrBle : r ≤ rB := by
    dsimp [r]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hYmaps : Set.MapsTo Y (Metric.ball 0 r) (Metric.ball 0 ρ) := by
    intro z hz
    exact hYball z (Metric.ball_subset_ball hrYle hz)
  have hYanalytic : AnalyticOnNhd ℂ Y (Metric.ball 0 r) := by
    intro z hz
    apply AnalyticAt.pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Y] using hφ z (Metric.ball_subset_ball hrρle hz)
    · simpa [Y] using analyticAt_complexCoordinate (Fin.castSucc j) z
  have hFanalytic : AnalyticOnNhd ℂ (fun z : E => F (Y z)) (Metric.ball 0 r) := by
    change AnalyticOnNhd ℂ (F ∘ Y) (Metric.ball 0 r)
    exact hF.comp hYanalytic hYmaps
  have hWanalytic : AnalyticOnNhd ℂ (fun z : E => MvPolynomial.eval z W)
      (Metric.ball 0 r) := by
    intro z hz
    exact analyticAt_eval_mvPolynomial W z
  have hRanalytic : AnalyticOnNhd ℂ R (Metric.ball 0 r) := by
    change AnalyticOnNhd ℂ (fun z : E => F (Y z) - MvPolynomial.eval z W)
      (Metric.ball 0 r)
    exact hFanalytic.sub hWanalytic
  let rW : ℝ := r / 2
  have hrW : 0 < rW := by dsimp [rW]; linarith
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y : E,
      (∀ i, ‖y i‖ ≤ ε ^ ((fun _ : Fin (n + 1) => 1) i) * rW) →
        y ∈ Metric.ball 0 r ∧ ‖R y‖ ≤ (C * rW ^ (N + 1)) * ε ^ (N + 1) := by
    intro ε hε hε1 y hy
    have hyNorm : ‖y‖ ≤ ε * rW := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      simpa using hy i
    have hylt : ‖y‖ < r := by
      calc
        ‖y‖ ≤ ε * rW := hyNorm
        _ ≤ rW := by nlinarith [hε1, hrW]
        _ < r := by dsimp [rW]; linarith
    have hyball : y ∈ Metric.ball 0 r := by
      simpa [Metric.mem_ball, dist_zero_right] using hylt
    have hyB : y ∈ Metric.ball 0 rB := Metric.ball_subset_ball hrBle hyball
    have hlocal : ‖R y‖ ≤ C * ‖y‖ ^ (N + 1) := by
      simpa using hBball y hyB
    refine ⟨hyball, ?_⟩
    calc
      ‖R y‖ ≤ C * ‖y‖ ^ (N + 1) := hlocal
      _ ≤ C * (ε * rW) ^ (N + 1) := by gcongr
      _ = (C * rW ^ (N + 1)) * ε ^ (N + 1) := by
        rw [mul_pow]
        ring
  have hvanish : multiTaylorCoefficient R α = 0 :=
    multiTaylorCoefficient_eq_zero_of_weighted hRanalytic
      (fun _ : Fin (n + 1) => 1) N hrW hbound (by simpa using hα)
  have hsubcoeff := multiTaylorCoefficient_sub hr hFanalytic hWanalytic α
  change multiTaylorCoefficient (fun z : E => F (Y z) - MvPolynomial.eval z W) α = 0 at hvanish
  rw [hsubcoeff, multiTaylorCoefficient_eval W α] at hvanish
  change multiTaylorCoefficient (fun z : E => F (Y z)) α = _
  exact sub_eq_zero.mp hvanish

end Hilbert16.OneRateLayers

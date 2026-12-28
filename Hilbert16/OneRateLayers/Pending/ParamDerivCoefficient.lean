import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.OneRateLayers.CoefficientBasics
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.JetSliceAnalytic
/-!
# Taylor coefficients commute with a parameter derivative
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private def parameterJointJet {m : ℕ} :
    List (Fin m) → (ℂ × ComplexSpace m → ℂ) → ℂ × ComplexSpace m → ℂ
  | [], F => F
  | i :: word, F => fun p =>
      fderiv ℂ (parameterJointJet word F) p (0, Pi.single i (1 : ℂ))

private theorem parameterJointJet_analyticOnNhd {m : ℕ}
    {F : ℂ × ComplexSpace m → ℂ} {O : Set (ℂ × ComplexSpace m)}
    (hF : AnalyticOnNhd ℂ F O) (word : List (Fin m)) :
    AnalyticOnNhd ℂ (parameterJointJet word F) O := by
  induction word with
  | nil => exact hF
  | cons i word ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (parameterJointJet word F)) O := ih.fderiv
      exact (ContinuousLinearMap.apply ℂ ℂ (0, Pi.single i (1 : ℂ))).comp_analyticOnNhd hderiv

private theorem parameterSlice_deriv_eq {m : ℕ} {H : ℂ × ComplexSpace m → ℂ}
    {s : ℂ} {Z : ComplexSpace m} (hH : AnalyticAt ℂ H (s, Z)) :
    deriv (fun t => H (t, Z)) s = fderiv ℂ H (s, Z) (1, 0) := by
  have hmap : HasFDerivAt (fun t : ℂ => (t, Z))
      (ContinuousLinearMap.inl ℂ ℂ (ComplexSpace m)) s := by
    exact hasFDerivAt_prodMk_left s Z
  have hcomp := hH.differentiableAt.hasFDerivAt.comp s hmap
  calc
    deriv (fun t => H (t, Z)) s =
        ((fderiv ℂ H (s, Z)).comp (ContinuousLinearMap.inl ℂ ℂ (ComplexSpace m))) 1 :=
          hcomp.hasDerivAt.deriv
    _ = fderiv ℂ H (s, Z) (1, 0) := by
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

private theorem parameterJointJet_slice_eq {m : ℕ}
    {F : ℂ × ComplexSpace m → ℂ} {O : Set (ℂ × ComplexSpace m)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) (word : List (Fin m)) :
    ∀ s Z, (s, Z) ∈ O →
      complexProfileJet word (fun Y => F (s, Y)) Z = parameterJointJet word F (s, Z) := by
  induction word with
  | nil =>
      intro s Z hp
      rfl
  | cons i word ih =>
      intro s Z hp
      have hjet : AnalyticOnNhd ℂ (parameterJointJet word F) O :=
        parameterJointJet_analyticOnNhd hF word
      have hsliceOpen : IsOpen {Y : ComplexSpace m | (s, Y) ∈ O} :=
        hO.preimage (continuous_const.prodMk continuous_id)
      have heq : (fun Y => complexProfileJet word (fun X => F (s, X)) Y) =ᶠ[𝓝 Z]
          (fun Y => parameterJointJet word F (s, Y)) := by
        filter_upwards [hsliceOpen.mem_nhds hp] with Y hY
        exact ih s Y hY
      have hmap : HasFDerivAt (fun Y : ComplexSpace m => (s, Y))
          (ContinuousLinearMap.inr ℂ ℂ (ComplexSpace m)) Z := by
        exact hasFDerivAt_prodMk_right s Z
      have hcomp := (hjet (s, Z) hp).differentiableAt.hasFDerivAt.comp Z hmap
      have hcomp' : fderiv ℂ (fun Y => parameterJointJet word F (s, Y)) Z =
          (fderiv ℂ (parameterJointJet word F) (s, Z)).comp
            (ContinuousLinearMap.inr ℂ ℂ (ComplexSpace m)) := hcomp.fderiv
      change fderiv ℂ (complexProfileJet word (fun Y => F (s, Y))) Z
          (Pi.single i (1 : ℂ)) =
        fderiv ℂ (parameterJointJet word F) (s, Z) (0, Pi.single i (1 : ℂ))
      rw [heq.fderiv_eq, hcomp']
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

private theorem analytic_second_fderiv_symmetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x u v : E} (hf : AnalyticAt ℂ f x) :
    fderiv ℂ (fderiv ℂ f) x u v = fderiv ℂ (fderiv ℂ f) x v u := by
  rcases hf with ⟨q, hq⟩
  rcases hq with ⟨r, hq⟩
  have hsecond : fderiv ℂ (fderiv ℂ f) x =
      continuousMultilinearCurryFin1 ℂ E (E →L[ℂ] ℂ) (q.derivSeries 1) := by
    simpa using hq.fderiv.hasFPowerSeriesAt.fderiv_eq
  have hEval (a b : E) :
      fderiv ℂ (fderiv ℂ f) x a b = q.derivSeries 1 (Fin.snoc 0 a) b := by
    rw [hsecond]
    simp
  have hSeries (a b : E) :
      q.derivSeries 1 (Fin.snoc 0 a) b =
        ∑ s : {s : Finset (Fin 2) // s.card = 1},
          q 2 (s.1.piecewise (fun _ => a) (fun _ => b)) := by
    simp only [FormalMultilinearSeries.derivSeries,
      ContinuousLinearMap.compFormalMultilinearSeries_apply,
      FormalMultilinearSeries.changeOriginSeries,
      ContinuousLinearMap.compContinuousMultilinearMap_coe,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_coe,
      Function.comp_apply, map_sum, _root_.sum_apply,
      continuousMultilinearCurryFin1_apply, Fin.snoc_zero,
      FormalMultilinearSeries.changeOriginSeriesTerm_apply]
  classical
  let S : Type := {s : Finset (Fin 2) // s.card = 1}
  let e : S ≃ S :=
    { toFun := fun s => ⟨s.1ᶜ, by rw [Finset.card_compl]; simp [s.2]⟩
      invFun := fun s => ⟨s.1ᶜ, by rw [Finset.card_compl]; simp [s.2]⟩
      left_inv := by intro s; apply Subtype.ext; ext i; simp
      right_inv := by intro s; apply Subtype.ext; ext i; simp }
  have hsum :
      (∑ s : S, q 2 (s.1.piecewise (fun _ => u) (fun _ => v))) =
        ∑ s : S, q 2 (s.1.piecewise (fun _ => v) (fun _ => u)) := by
    apply Fintype.sum_equiv e
    intro s
    change q 2 (s.1.piecewise (fun _ => u) (fun _ => v)) =
      q 2 (s.1ᶜ.piecewise (fun _ => v) (fun _ => u))
    congr 1
    ext i
    by_cases hi : i ∈ s.1 <;> simp [Finset.piecewise, hi]
  calc
    fderiv ℂ (fderiv ℂ f) x u v = q.derivSeries 1 (Fin.snoc 0 u) v := hEval u v
    _ = ∑ s : S, q 2 (s.1.piecewise (fun _ => u) (fun _ => v)) := hSeries u v
    _ = ∑ s : S, q 2 (s.1.piecewise (fun _ => v) (fun _ => u)) := hsum
    _ = q.derivSeries 1 (Fin.snoc 0 v) u := (hSeries v u).symm
    _ = fderiv ℂ (fderiv ℂ f) x v u := (hEval v u).symm

private theorem parameterJointJet_deriv_param {m : ℕ}
    {F : ℂ × ComplexSpace m → ℂ} {O : Set (ℂ × ComplexSpace m)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) (word : List (Fin m)) :
    ∀ p, p ∈ O →
      deriv (fun s => parameterJointJet word F (s, p.2)) p.1 =
        parameterJointJet word (fun q => fderiv ℂ F q (1, 0)) p := by
  induction word with
  | nil =>
      intro p hp
      simpa [parameterJointJet] using parameterSlice_deriv_eq (hF p hp)
  | cons i word ih =>
      intro p hp
      let G : ℂ × ComplexSpace m → ℂ := parameterJointJet word F
      let u : ℂ × ComplexSpace m := (1, 0)
      let v : ℂ × ComplexSpace m := (0, Pi.single i (1 : ℂ))
      have hG : AnalyticOnNhd ℂ G O := parameterJointJet_analyticOnNhd hF word
      have hGv : AnalyticOnNhd ℂ (fun q => fderiv ℂ G q v) O := by
        have hderiv : AnalyticOnNhd ℂ (fderiv ℂ G) O := hG.fderiv
        exact (ContinuousLinearMap.apply ℂ ℂ v).comp_analyticOnNhd hderiv
      have heq : (fun q => fderiv ℂ G q u) =ᶠ[𝓝 p]
          parameterJointJet word (fun q => fderiv ℂ F q (1, 0)) := by
        filter_upwards [hO.mem_nhds hp] with q hq
        have hparam := ih q hq
        rw [parameterSlice_deriv_eq (hG q hq)] at hparam
        exact hparam
      have heval₁ : fderiv ℂ (fun q => fderiv ℂ G q v) p u =
          fderiv ℂ (fderiv ℂ G) p u v := by
        rw [fderiv_clm_apply (hG p hp).fderiv.differentiableAt (differentiableAt_const v)]
        simp
      have heval₂ : fderiv ℂ (fun q => fderiv ℂ G q u) p v =
          fderiv ℂ (fderiv ℂ G) p v u := by
        rw [fderiv_clm_apply (hG p hp).fderiv.differentiableAt (differentiableAt_const u)]
        simp
      have hsym : fderiv ℂ (fderiv ℂ G) p u v =
          fderiv ℂ (fderiv ℂ G) p v u := by
        exact analytic_second_fderiv_symmetric (hG p hp)
      calc
        deriv (fun s => parameterJointJet (i :: word) F (s, p.2)) p.1 =
            fderiv ℂ (fun q => fderiv ℂ G q v) p u :=
              parameterSlice_deriv_eq (hGv p hp)
        _ = fderiv ℂ (fun q => fderiv ℂ G q u) p v := by
              calc
                _ = fderiv ℂ (fderiv ℂ G) p u v := heval₁
                _ = fderiv ℂ (fderiv ℂ G) p v u := hsym
                _ = _ := heval₂.symm
        _ = fderiv ℂ (parameterJointJet word (fun q => fderiv ℂ F q (1, 0))) p v := by
              have h := congrArg (fun L : (ℂ × ComplexSpace m) →L[ℂ] ℂ => L v) heq.fderiv_eq
              simpa using h
        _ = parameterJointJet (i :: word) (fun q => fderiv ℂ F q (1, 0)) p := rfl

/- Proof sketch. Joint jets: put `G [] = F`, `G (i :: w) p = fderiv ℂ (G w) p (0, Pi.single i 1)`, `D p = fderiv ℂ F p (1, 0)`; all analytic on the open product `O` (`AnalyticOnNhd.fderiv`, evaluation CLM). Slice identities (as in `JetSliceAnalytic`): `complexProfileJet w (fun Z => F (s, Z)) Z = G w (s, Z)` and `deriv (fun s => F (s, Z)) s = D (s, Z)` on `O`, so the first claim is analyticity of `Z ↦ D (s₀, Z)`. Second claim, for each word `w`, by induction: `deriv (fun s => G w (s, Z)) s₀ = (joint jet of D along w) (s₀, Z)`; the step is the symmetry of second derivatives of an analytic function, `fderiv (fun p => fderiv H p u) p v = fderiv (fun p => fderiv H p v) p u` (`ContDiffAt.isSymmSndFDerivAt` with `minSmoothness ℂ 2 = ω`, analytic ⇒ `ContDiffAt ℂ ω`), with `u = (1, 0)`, `v = (0, e i)`. Evaluate at `Z = 0` with the word of `α` and divide by `∏ α i !`. -/
/-- For a function analytic in a parameter and the variables, the Taylor coefficients of its parameter derivative are the parameter derivatives of its Taylor coefficients. -/
theorem multiTaylorCoefficient_deriv_param {m : ℕ} {s₀ : ℂ} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {F : ℂ × ComplexSpace m → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball s₀ r ×ˢ Metric.ball (0 : ComplexSpace m) ρ)) :
    AnalyticOnNhd ℂ (fun Z => deriv (fun s => F (s, Z)) s₀) (Metric.ball 0 ρ) ∧
      ∀ α : Fin m → ℕ, multiTaylorCoefficient (fun Z => deriv (fun s => F (s, Z)) s₀) α =
        deriv (fun s => multiTaylorCoefficient (fun Z => F (s, Z)) α) s₀ := by
  let O := Metric.ball s₀ r ×ˢ Metric.ball (0 : ComplexSpace m) ρ
  let D : ℂ × ComplexSpace m → ℂ := fun p => fderiv ℂ F p (1, 0)
  have hO : IsOpen O := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hD : AnalyticOnNhd ℂ D O := by
    have hderiv : AnalyticOnNhd ℂ (fderiv ℂ F) O := hF.fderiv
    exact (ContinuousLinearMap.apply ℂ ℂ (1, 0)).comp_analyticOnNhd hderiv
  have hDslice : AnalyticOnNhd ℂ (fun Z => D (s₀, Z)) (Metric.ball 0 ρ) := by
    intro Z hZ
    have hmap : AnalyticAt ℂ (fun Y : ComplexSpace m => (s₀, Y)) Z :=
      analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp (g := D) (f := fun Y : ComplexSpace m => (s₀, Y))
      (hD (s₀, Z) ⟨Metric.mem_ball_self hr, hZ⟩) hmap
  have hD_eq : Set.EqOn (fun Z => D (s₀, Z))
      (fun Z => deriv (fun s => F (s, Z)) s₀) (Metric.ball 0 ρ) := by
    intro Z hZ
    exact (parameterSlice_deriv_eq (hF (s₀, Z) ⟨Metric.mem_ball_self hr, hZ⟩)).symm
  refine ⟨AnalyticOnNhd.congr' hDslice
    (Filter.eventuallyEq_of_mem Metric.isOpen_ball.mem_nhdsSet_self hD_eq), ?_⟩
  intro α
  let word := (List.finRange m).flatMap fun i => List.replicate (α i) i
  let c : ℂ := ∏ i, ((α i).factorial : ℂ)
  have hzero : (0 : ComplexSpace m) ∈ Metric.ball (0 : ComplexSpace m) ρ :=
    Metric.mem_ball_self hρ
  have hpair : (s₀, (0 : ComplexSpace m)) ∈ O :=
    ⟨Metric.mem_ball_self hr, hzero⟩
  have hcoefEq : (fun s => multiTaylorCoefficient (fun Z => F (s, Z)) α) =ᶠ[𝓝 s₀]
      (fun s => parameterJointJet word F (s, 0) / c) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with s hs
    change complexProfileJet word (fun Z => F (s, Z)) 0 / c =
      parameterJointJet word F (s, 0) / c
    rw [parameterJointJet_slice_eq hO hF word s 0 ⟨hs, hzero⟩]
  have hcoefDeriv := hcoefEq.deriv_eq
  calc
    multiTaylorCoefficient (fun Z => deriv (fun s => F (s, Z)) s₀) α =
        multiTaylorCoefficient (fun Z => D (s₀, Z)) α := by
          apply multiTaylorCoefficient_congr hρ
          intro Z hZ
          exact (parameterSlice_deriv_eq (hF (s₀, Z) ⟨Metric.mem_ball_self hr,
            mem_ball_zero_iff.mpr hZ⟩))
    _ = parameterJointJet word D (s₀, 0) / c := by
          change complexProfileJet word (fun Z => D (s₀, Z)) 0 / c = _
          rw [parameterJointJet_slice_eq hO hD word s₀ 0 hpair]
    _ = deriv (fun s => multiTaylorCoefficient (fun Z => F (s, Z)) α) s₀ := by
          rw [hcoefDeriv, deriv_div_const]
          rw [parameterJointJet_deriv_param hO hF word (s₀, 0) hpair]

end Hilbert16.OneRateLayers

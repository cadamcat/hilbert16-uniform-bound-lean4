import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.Pending.CompositionCongr
import Hilbert16.MixedLayers.Pending.FastBetaInverseSlopeGerm
import Hilbert16.MixedLayers.Pending.FastFiberUniformGerm
import Hilbert16.MixedLayers.Pending.IteratedDerivSndAnalytic
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

section

open MvPolynomial

private theorem analyticOnNhd_coeff_finiteFastPolynomial_uniformLocal {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E} (N : ℕ)
    (c : (Fin n → ℕ) → E → ℂ) (hc : ∀ ν, AnalyticOnNhd ℂ (c ν) V)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => c ν x)).coeff m) V := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ ν ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun ν => (∑ i, (ν i).val) ≤ N),
        fun x => if Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
          then c (fun i => (ν i).val) x else 0) V := by
    apply Finset.analyticOnNhd_sum
    intro ν hν
    by_cases h : Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
    · simpa [h] using hc (fun i => (ν i).val)
    · simpa [h] using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) V)
  simpa only [finiteFastPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    ← Finset.sum_fn] using hsum

private theorem analyticOnNhd_coeff_mul_family_uniformLocal {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E}
    (P Q : E → MvPolynomial (Fin n) ℂ)
    (hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) V)
    (hQ : ∀ k, AnalyticOnNhd ℂ (fun x => (Q x).coeff k) V)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (P x * Q x).coeff m) V := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        fun x => (P x).coeff p.1 * (Q x).coeff p.2) V := by
    apply Finset.analyticOnNhd_sum
    intro p hp
    exact (hP p.1).mul (hQ p.2)
  simpa only [← Finset.sum_fn, MvPolynomial.coeff_mul] using hsum

private theorem eval₂Hom_fastLast_monomial_uniformLocal {n : ℕ}
    (P : MvPolynomial (Fin n) ℂ) (g : Fin (n + 1) → MvPolynomial (Fin n) ℂ)
    (hg : ∀ i, g (Fin.castSucc i) = MvPolynomial.X i)
    (hlast : g (Fin.last n) = P) (ν : Fin (n + 1) →₀ ℕ) (c : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last n) := by
  classical
  let fast := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  have hmon : MvPolynomial.monomial fast c =
      MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype fast (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [fast, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last n) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
      rw [Finsupp.prod_fintype ν (fun i e => g i ^ e) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hg, hlast]
      ac_rfl
    _ = MvPolynomial.monomial fast c * P ^ ν (Fin.last n) := by rw [← hmon]

private theorem analyticOnNhd_coeff_eval₂_fastLast_uniformLocal {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E} (N : ℕ)
    (w : (Fin (n + 1) → ℕ) → E → ℂ) (τ : (Fin n → ℕ) → E → ℂ)
    (hw : ∀ ν, AnalyticOnNhd ℂ (w ν) V) (hτ : ∀ ν, AnalyticOnNhd ℂ (τ ν) V)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ
      (fun x =>
        let P := finiteFastPolynomial N (fun ν => τ ν x)
        let g := fun i : Fin (n + 1) =>
          if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
        (MvPolynomial.eval₂Hom MvPolynomial.C g
          (finiteFastPolynomial N (fun ν => w ν x))).coeff m) V := by
  classical
  let P : E → MvPolynomial (Fin n) ℂ := fun x =>
    finiteFastPolynomial N (fun ν => τ ν x)
  have hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) V := by
    intro k
    exact analyticOnNhd_coeff_finiteFastPolynomial_uniformLocal N τ hτ k
  have hpow : ∀ j k, AnalyticOnNhd ℂ (fun x => ((P x) ^ j).coeff k) V := by
    intro j
    induction j with
    | zero =>
        intro k
        simpa using (analyticOnNhd_const :
          AnalyticOnNhd ℂ (fun _ : E => ((1 : MvPolynomial (Fin n) ℂ).coeff k)) V)
    | succ j ih =>
        intro k
        simpa only [pow_succ] using
          (analyticOnNhd_coeff_mul_family_uniformLocal (fun x => (P x) ^ j) P ih hP k)
  let s : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun ν => (∑ i, (ν i).val) ≤ N)
  let g : E → Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun x i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P x
  have hg (x : E) (i : Fin n) : g x (Fin.castSucc i) = MvPolynomial.X i := by
    simp [g]
  have hlast (x : E) : g x (Fin.last n) = P x := by
    simp [g]
  have hterm (ν : Fin (n + 1) → ℕ) : AnalyticOnNhd ℂ
      (fun x =>
        (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x))).coeff m) V := by
    let fast := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
    have hmono : ∀ k, AnalyticOnNhd ℂ
        (fun x => (MvPolynomial.monomial fast (w ν x)).coeff k) V := by
      intro k
      by_cases hk : fast = k
      · simpa [hk] using hw ν
      · simpa [hk] using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) V)
    have heval : ∀ x,
        MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x)) =
        MvPolynomial.monomial fast (w ν x) * (P x) ^ ν (Fin.last n) := by
      intro x
      simpa [fast] using
        (eval₂Hom_fastLast_monomial_uniformLocal (P x) (g x) (hg x) (hlast x)
          (Finsupp.equivFunOnFinite.symm ν) (w ν x))
    have hmul := analyticOnNhd_coeff_mul_family_uniformLocal
      (fun x => MvPolynomial.monomial fast (w ν x))
      (fun x => (P x) ^ ν (Fin.last n)) hmono (hpow _) m
    simpa only [← heval] using hmul
  have hsum : AnalyticOnNhd ℂ
      (fun x => (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
        (finiteFastPolynomial N (fun ν => w ν x))).coeff m) V := by
    change AnalyticOnNhd ℂ
      (fun x =>
        (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (∑ ν ∈ s, MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (fun i => (ν i).val))
            (w (fun i => (ν i).val) x))).coeff m) V
    simp only [map_sum, MvPolynomial.coeff_sum, ← Finset.sum_fn]
    apply Finset.analyticOnNhd_sum
    intro ν hν
    exact hterm (fun i => (ν i).val)
  simpa only [P, g] using hsum

private theorem analyticOnNhd_mixedStateComposition_uniformLocal (S : MixedSpec) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    {F : E → MixedFastIndex S → ℂ → ℂ} {φ : E → MixedFastIndex S → ℂ}
    {μ : MixedFastIndex S}
    (hF : ∀ κ, κ ≤ μ → ∀ j,
      AnalyticOnNhd ℂ (fun x => iteratedDeriv j (F x κ) 0) U)
    (hφ : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (fun x => φ x ν) U) :
    AnalyticOnNhd ℂ (fun x => mixedStateComposition S (F x) (φ x) μ) U := by
  classical
  let F₀ : E → MixedFastIndex S → ℂ → ℂ := fun x κ v => if κ ≤ μ then F x κ v else 0
  let φ₀ : E → MixedFastIndex S → ℂ := fun x ν => if ν ≤ μ then φ x ν else 0
  have hF₀ : ∀ κ j, AnalyticOnNhd ℂ
      (fun x => iteratedDeriv j (F₀ x κ) 0) U := by
    intro κ j
    by_cases hκ : κ ≤ μ
    · simpa [F₀, hκ] using hF κ hκ j
    · simpa [F₀, hκ] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hφ₀ : ∀ ν, AnalyticOnNhd ℂ (φ₀ · ν) U := by
    intro ν
    by_cases hν : ν ≤ μ
    · simpa [φ₀, hν] using hφ ν hν
    · simpa [φ₀, hν] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hred : AnalyticOnNhd ℂ
      (fun x => mixedStateComposition S (F₀ x) (φ₀ x) μ) U := by
    let n := S.left.count + S.right.count
    let N := additiveFastDegree μ
    have hw : ∀ ν : Fin (n + 1) → ℕ,
        AnalyticOnNhd ℂ
          (fun x => iteratedDeriv (ν (Fin.last n))
            (F₀ x (fun i => ν (Fin.castAdd 1 i))) 0 /
              ((ν (Fin.last n)).factorial : ℂ)) U := by
      intro ν
      exact (hF₀ (fun i => ν (Fin.castAdd 1 i)) (ν (Fin.last n))).div_const
        (c := ((ν (Fin.last n)).factorial : ℂ))
    have hτ : ∀ ν : Fin n → ℕ, AnalyticOnNhd ℂ (φ₀ · ν) U := by
      intro ν
      exact hφ₀ ν
    have h := analyticOnNhd_coeff_eval₂_fastLast_uniformLocal N
      (fun ν x => iteratedDeriv (ν (Fin.last n))
        (F₀ x (fun i => ν (Fin.castAdd 1 i))) 0 /
          ((ν (Fin.last n)).factorial : ℂ))
      (fun ν x => φ₀ x ν) hw hτ (Finsupp.equivFunOnFinite.symm μ)
    simpa [mixedStateComposition, mixedStateTaylorPolynomial, n, N] using h
  have hcongr (x : E) :
      mixedStateComposition S (F x) (φ x) μ =
        mixedStateComposition S (F₀ x) (φ₀ x) μ := by
    apply mixedStateComposition_congr
    · intro κ hκ j
      simp [F₀, hκ]
    · intro ν hν
      simp [φ₀, hν]
  rw [show (fun x => mixedStateComposition S (F x) (φ x) μ) =
      (fun x => mixedStateComposition S (F₀ x) (φ₀ x) μ) from funext hcongr]
  exact hred

end

/-- Each fixed coefficient of an output fiber with the balanced detuning substituted, read in the inverse slope, extends
analytically across zero jointly with the field parameters, on disks of radius proportional to the reciprocal of the
fast degree, with a radius constant independent of the order. Source: `08-mixed.tex:918–927,1073–1137`. -/
theorem fastFiberSubstitution_inverseSlope_germ_uniform (S : MixedSpec) (h : S.damped = true) {rv reta : ℝ}
    (hreta : reta ≤ S.parameterRadius) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ (m : ℕ) (c : ℝ), 0 < c → c ≤ c0 → ∀ μ : MixedFastIndex S,
      ∃ g : ℂ × FastEndpointOrdinaryPoint S → ℂ,
        AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) ×ˢ
          fastEndpointOrdinaryRoom S rv reta) ∧
        ∀ z y, z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) → z ≠ 0 →
          y ∈ fastEndpointOrdinaryRoom S rv reta →
            g (z, y) = mixedDetuningSubstitution S (fastFiber S m) (fastBeta S) (z⁻¹, 0, y.2) μ := by
  classical
  obtain ⟨cFiber, hcFiber, hFiberUniform⟩ := fastFiber_inverseSlope_germ_uniform S h hreta
  let Λ : ℝ := (fastImbalanceSize S : ℝ)
  let c0 : ℝ := min cFiber (1 / (2 * Λ + 1))
  have hΛ : 0 ≤ Λ := by
    dsimp [Λ]
    positivity
  have hc0 : 0 < c0 := by
    dsimp [c0]
    positivity
  refine ⟨c0, hc0, ?_⟩
  intro m c hc hcc μ
  have hcFiber' : c ≤ cFiber := hcc.trans (min_le_left _ _)
  have hcSmall : c ≤ 1 / (2 * Λ + 1) := hcc.trans (min_le_right _ _)
  have hcΛ : 2 * c * Λ ≤ 1 := by
    calc
      2 * c * Λ ≤ 2 * (1 / (2 * Λ + 1)) * Λ := by
        gcongr
      _ = (2 * Λ) / (2 * Λ + 1) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  let D : ℕ := additiveFastDegree μ
  let r : ℝ := c / ((D : ℝ) + 1)
  let U : Set (ℂ × FastEndpointOrdinaryPoint S) :=
    Metric.ball (0 : ℂ) r ×ˢ fastEndpointOrdinaryRoom S rv reta
  have hdeg {κ : MixedFastIndex S} (hκ : κ ≤ μ) : additiveFastDegree κ ≤ D := by
    dsimp [D, additiveFastDegree]
    exact Finset.sum_le_sum fun i _ => hκ i
  have hrad {κ : MixedFastIndex S} (hκ : κ ≤ μ) :
      r ≤ c / ((additiveFastDegree κ : ℝ) + 1) := by
    have hdegR : (additiveFastDegree κ : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast hdeg hκ
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hFiberSpec : ∀ κ : MixedFastIndex S, ∃ f : ℂ × (ℂ × FastEndpointOrdinaryPoint S) → ℂ,
      AnalyticOnNhd ℂ f
        (Metric.ball (0 : ℂ) (c / ((additiveFastDegree κ : ℝ) + 1)) ×ˢ
          (Metric.ball (0 : ℂ) 1 ×ˢ fastEndpointOrdinaryRoom S rv reta)) ∧
      ∀ z z' y, z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree κ : ℝ) + 1)) → z ≠ 0 →
        z' ∈ Metric.ball (0 : ℂ) 1 → y ∈ fastEndpointOrdinaryRoom S rv reta →
          f (z, (z', y)) = fastFiber S m κ (z⁻¹, z', y.2) := by
    intro κ
    exact hFiberUniform m c hc hcFiber' κ
  choose f hf hfeq using hFiberSpec
  have hBetaSpec : ∀ κ : MixedFastIndex S, ∃ b : ℂ × FastEndpointOrdinaryPoint S → ℂ,
      AnalyticOnNhd ℂ b
        (Metric.ball (0 : ℂ) (c / ((additiveFastDegree κ : ℝ) + 1)) ×ˢ
          fastEndpointOrdinaryRoom S rv reta) ∧
      ∀ z y, z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree κ : ℝ) + 1)) → z ≠ 0 →
        y ∈ fastEndpointOrdinaryRoom S rv reta →
          b (z, y) = fastBeta S κ (z⁻¹, 0, y.2) := by
    intro κ
    exact fastBeta_inverseSlope_germ S h hreta hc hcΛ κ
  choose b hb hbeq using hBetaSpec
  let fiberRows : (ℂ × FastEndpointOrdinaryPoint S) → MixedFastIndex S → ℂ → ℂ :=
    fun p κ v => f κ (p.1, (v, p.2))
  let betaRows : (ℂ × FastEndpointOrdinaryPoint S) → MixedFastIndex S → ℂ :=
    fun p κ => b κ p
  have hRoomOpen : IsOpen (fastEndpointOrdinaryRoom S rv reta) := by
    change IsOpen
      ({x : ℂ | ‖x - (S.stateCenter : ℂ)‖ < rv} ×ˢ
        {η : ComplexSpace S.ordinaryDimension |
          ‖η - complexify S.parameterCenter‖ < reta})
    exact
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).prod
        (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  have hUopen : IsOpen U := by
    dsimp [U]
    exact Metric.isOpen_ball.prod hRoomOpen
  let e : ((ℂ × FastEndpointOrdinaryPoint S) × ℂ) ≃L[ℂ]
      ℂ × (ℂ × FastEndpointOrdinaryPoint S) :=
    (ContinuousLinearEquiv.prodAssoc ℂ ℂ (FastEndpointOrdinaryPoint S) ℂ).trans
      ((ContinuousLinearEquiv.refl ℂ ℂ).prodCongr
        (ContinuousLinearEquiv.prodComm ℂ (FastEndpointOrdinaryPoint S) ℂ))
  have he (p : ℂ × FastEndpointOrdinaryPoint S) (v : ℂ) :
      e (p, v) = (p.1, (v, p.2)) := by
    simp [e]
  have hWopen : IsOpen (U ×ˢ Metric.ball (0 : ℂ) 1) := by
    exact hUopen.prod Metric.isOpen_ball
  have hFiberTaylor : ∀ κ, κ ≤ μ → ∀ j,
      AnalyticOnNhd ℂ (fun p => iteratedDeriv j (fiberRows p κ) 0) U := by
    intro κ hκ j
    let V : Set (ℂ × (ℂ × FastEndpointOrdinaryPoint S)) :=
      Metric.ball (0 : ℂ) (c / ((additiveFastDegree κ : ℝ) + 1)) ×ˢ
        (Metric.ball (0 : ℂ) 1 ×ˢ fastEndpointOrdinaryRoom S rv reta)
    have hV : AnalyticOnNhd ℂ (f κ) V := by
      simpa [V] using hf κ
    have hcomp : AnalyticOnNhd ℂ ((f κ) ∘ e) (e ⁻¹' V) := by
      change AnalyticOnNhd ℂ ((f κ) ∘ e.toContinuousLinearMap)
        (e.toContinuousLinearMap ⁻¹' V)
      exact hV.compContinuousLinearMap (u := e.toContinuousLinearMap)
    have hWsub : U ×ˢ Metric.ball (0 : ℂ) 1 ⊆ e ⁻¹' V := by
      intro q hq
      rcases q with ⟨p, v⟩
      rcases hq with ⟨hp, hv⟩
      rcases hp with ⟨hz, hy⟩
      have hzκ : p.1 ∈ Metric.ball (0 : ℂ)
          (c / ((additiveFastDegree κ : ℝ) + 1)) :=
        Metric.ball_subset_ball (hrad hκ) hz
      change e (p, v) ∈ V
      rw [he]
      exact ⟨hzκ, hv, hy⟩
    have hG : AnalyticOnNhd ℂ (fun q => f κ (e q))
        (U ×ˢ Metric.ball (0 : ℂ) 1) := by
      have hEq : (f κ) ∘ e = fun q => f κ (e q) := rfl
      rw [← hEq]
      exact hcomp.mono hWsub
    have hTaylor := analyticOnNhd_iteratedDeriv_snd hWopen hG j
    have hslice : U ⊆ {p | (p, (0 : ℂ)) ∈ U ×ˢ Metric.ball (0 : ℂ) 1} := by
      intro p hp
      exact ⟨hp, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)⟩
    have hTaylor' := hTaylor.mono hslice
    have hfun : (fun p => iteratedDeriv j (fun v => f κ (e (p, v))) 0) =
        (fun p => iteratedDeriv j (fiberRows p κ) 0) := by
      funext p
      simp [fiberRows, he]
    rw [← hfun]
    exact hTaylor'
  have hBetaAnalytic : ∀ κ, κ ≤ μ → AnalyticOnNhd ℂ (betaRows · κ) U := by
    intro κ hκ
    have hUsub : U ⊆
        Metric.ball (0 : ℂ) (c / ((additiveFastDegree κ : ℝ) + 1)) ×ˢ
          fastEndpointOrdinaryRoom S rv reta := by
      intro p hp
      rcases hp with ⟨hz, hy⟩
      exact ⟨Metric.ball_subset_ball (hrad hκ) hz, hy⟩
    exact (hb κ).mono hUsub
  have hcomp : AnalyticOnNhd ℂ
      (fun p => mixedStateComposition S (fiberRows p) (betaRows p) μ) U :=
    analyticOnNhd_mixedStateComposition_uniformLocal S hFiberTaylor hBetaAnalytic
  refine ⟨fun p => mixedStateComposition S (fiberRows p) (betaRows p) μ, hcomp, ?_⟩
  intro z y hz hzne hy
  change mixedStateComposition S (fiberRows (z, y)) (betaRows (z, y)) μ =
    mixedStateComposition S
      (fun κ v => fastFiber S m κ (z⁻¹, v, y.2))
      (fun κ => fastBeta S κ (z⁻¹, 0, y.2)) μ
  apply mixedStateComposition_congr
  · intro κ hκ j
    have hnear : (fun v => fiberRows (z, y) κ v) =ᶠ[𝓝 (0 : ℂ)]
        (fun v => fastFiber S m κ (z⁻¹, v, y.2)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)]
        with v hv
      exact hfeq κ z v y (Metric.ball_subset_ball (hrad hκ) hz) hzne hv hy
    exact hnear.iteratedDeriv_eq j
  · intro κ hκ
    exact hbeq κ z y (Metric.ball_subset_ball (hrad hκ) hz) hzne hy

end Hilbert16.MixedLayers

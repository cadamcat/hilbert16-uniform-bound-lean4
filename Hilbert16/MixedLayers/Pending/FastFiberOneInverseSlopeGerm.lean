import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.Pending.AnalyticCongr
import Hilbert16.MixedLayers.Pending.CompositionCongr
import Hilbert16.MixedLayers.Pending.FastBetaInverseSlopeGerm
import Hilbert16.MixedLayers.Pending.FastGraphInverseSlopeGerm
import Hilbert16.MixedLayers.Pending.FastInputCoeffEquation
import Hilbert16.MixedLayers.Pending.FastInputLogInverseSlopeGerm
import Hilbert16.MixedLayers.Pending.FastSeedSeries
import Hilbert16.MixedLayers.Pending.FastUnitConstants
import Hilbert16.MixedLayers.Pending.FieldTaylorAnalytic
import Hilbert16.MixedLayers.Pending.IteratedDerivSndAnalytic
import Hilbert16.MixedLayers.Pending.OperationAnalytic
import Hilbert16.MixedLayers.Pending.ProductAnalytic
import Hilbert16.MixedLayers.Pending.ProductCongr
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private theorem mixedCoefficientAnalytic_zero_here {n : ℕ} (f : ℂ → ℂ)
    (a : (Fin n → ℕ) → ℂ) :
    mixedCoefficientAnalytic f a (0 : Fin n → ℕ) = f (a 0) := by
  have hidx : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
    ext i
    simp
  rw [mixedCoefficientAnalytic, hidx, ← MvPolynomial.constantCoeff_eq]
  simp [additiveFastDegree]

private theorem finiteFastPolynomial_constantCoeff_here {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℂ) :
    MvPolynomial.constantCoeff (finiteFastPolynomial N c) = c 0 := by
  rw [MvPolynomial.constantCoeff_eq, Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
  simp
  congr 1

private theorem mixedCoefficientProduct_zero_here {n : ℕ}
    (a b : (Fin n → ℕ) → ℂ) :
    mixedCoefficientProduct a b (0 : Fin n → ℕ) = a 0 * b 0 := by
  have hidx : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
    ext i
    simp
  rw [mixedCoefficientProduct, hidx, ← MvPolynomial.constantCoeff_eq]
  simp [additiveFastDegree, finiteFastPolynomial_constantCoeff_here]

private theorem mixedStateComposition_zero_here (S : MixedSpec)
    (F : MixedFastIndex S → ℂ → ℂ) (φ : MixedFastIndex S → ℂ) (hφ : φ 0 = 0) :
    mixedStateComposition S F φ 0 = F 0 0 := by
  classical
  have hdegree : additiveFastDegree (0 : MixedFastIndex S) = 0 := by
    simp [additiveFastDegree]
  have hidx : Finsupp.equivFunOnFinite.symm (0 : MixedFastIndex S) = 0 := by
    ext i
    simp
  rw [mixedStateComposition, hdegree, hidx, ← MvPolynomial.constantCoeff_eq]
  rw [MvPolynomial.map_eval₂Hom]
  have hsubs : (fun i : Fin (S.left.count + S.right.count + 1) =>
      MvPolynomial.constantCoeff
        (if h : i.val < S.left.count + S.right.count then
          MvPolynomial.X ⟨i.val, h⟩ else finiteFastPolynomial 0 φ)) = 0 := by
    funext i
    by_cases hi : i.val < S.left.count + S.right.count
    · simp [hi]
    · simp [hi, finiteFastPolynomial_constantCoeff_here, hφ]
  rw [hsubs]
  simp [mixedStateTaylorPolynomial, finiteFastPolynomial_constantCoeff_here]
  have hzero : (fun i : Fin (S.left.count + S.right.count) => (0 : ℕ)) =
      (0 : MixedFastIndex S) := by
    funext i
    rfl
  rw [hzero]

private theorem fastGraph_zero_here (S : MixedSpec) (x : MixedChartParameter S) :
    fastGraph S 0 x = 0 := by
  change fastGraphCoeff S x.1 x.2.2 0 = 0
  simp [fastGraphCoeff, triangularFix, Function.iterate_succ_apply', fastGraphStep]

private theorem fastInputCoeff_zero_here (S : MixedSpec) (c : ℂ)
    (η : ComplexSpace S.ordinaryDimension) (m : ℕ) :
    fastInputCoeff S c η 0 m = 0 := by
  simp [fastInputCoeff, triangularFix, Function.iterate_succ_apply', fastInputStep]

private theorem fastInputLog_zero_here (S : MixedSpec) (x : MixedChartParameter S)
    (v : ℂ) : fastInputLog S 0 (x, v) = 0 := by
  simp [fastInputLog, fastInputCoeff_zero_here]

private theorem fastInputUnit_zero_here (S : MixedSpec) (x : MixedChartParameter S)
    (v : ℂ) : mixedInputUnit (fastInputLog S) x v 0 = 1 := by
  rw [mixedInputUnit, mixedCoefficientAnalytic_zero_here]
  have hzero : fastInputLog S 0 (x, v) = 0 := fastInputLog_zero_here S x v
  rw [hzero]
  simp

private theorem fastInputGraph_zero_here (S : MixedSpec) (x : MixedChartParameter S) :
    fastInputGraph S x 0 = 1 := by
  unfold fastInputGraph
  have hφ : fastGraphCoeff S x.1 x.2.2 0 = 0 := by
    simpa [fastGraph] using fastGraph_zero_here S x
  change mixedStateComposition S (fun κ v => mixedInputUnit (fastInputLog S) x v κ)
    (fastGraphCoeff S x.1 x.2.2) 0 = 1
  rw [mixedStateComposition_zero_here S _ _ hφ]
  exact fastInputUnit_zero_here S x 0

private theorem fastLinearLog_zero_here (S : MixedSpec) (x : MixedChartParameter S) :
    fastLinearLog S x 0 = 0 := by
  simp [fastLinearLog, mixedChartImbalance, mixedChartLeftCharge, mixedChartRightCharge,
    mixedLeftCost, mixedRightCost]

private theorem fastLinearSeed_zero_here (S : MixedSpec) (x : MixedChartParameter S) :
    fastLinearSeed S x 0 = 1 := by
  rw [fastLinearSeed, mixedCoefficientAnalytic_zero_here, fastLinearLog_zero_here]
  simp

private theorem fastLinearDefect_zero_here (S : MixedSpec) (x : MixedChartParameter S) :
    fastLinearDefect S x 0 = 1 := by
  rw [fastLinearDefect, mixedCoefficientProduct_zero_here,
    fastInputGraph_zero_here, fastLinearSeed_zero_here]
  norm_num

private theorem analyticOnNhd_coeff_finiteFastPolynomial_here {n : ℕ} {E : Type*}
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

private theorem analyticOnNhd_coeff_mul_family_here {n : ℕ} {E : Type*}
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

private theorem eval₂Hom_fastLast_monomial_here {n : ℕ}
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

private theorem analyticOnNhd_coeff_eval₂_fastLast_here {n : ℕ} {E : Type*}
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
    exact analyticOnNhd_coeff_finiteFastPolynomial_here N τ hτ k
  have hpow : ∀ j k, AnalyticOnNhd ℂ (fun x => ((P x) ^ j).coeff k) V := by
    intro j
    induction j with
    | zero =>
        intro k
        simpa using (analyticOnNhd_const : AnalyticOnNhd ℂ
          (fun _ : E => ((1 : MvPolynomial (Fin n) ℂ).coeff k)) V)
    | succ j ih =>
        intro k
        simpa only [pow_succ] using
          (analyticOnNhd_coeff_mul_family_here (fun x => (P x) ^ j) P ih hP k)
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
      · simpa [hk] using (analyticOnNhd_const : AnalyticOnNhd ℂ
          (fun _ : E => (0 : ℂ)) V)
    have heval : ∀ x,
        MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x)) =
        MvPolynomial.monomial fast (w ν x) * (P x) ^ ν (Fin.last n) := by
      intro x
      simpa [fast] using
        (eval₂Hom_fastLast_monomial_here (P x) (g x) (hg x) (hlast x)
          (Finsupp.equivFunOnFinite.symm ν) (w ν x))
    have hmul := analyticOnNhd_coeff_mul_family_here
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

private theorem analyticOnNhd_mixedStateComposition_here (S : MixedSpec) {E : Type*}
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
    have h := analyticOnNhd_coeff_eval₂_fastLast_here N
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

set_option maxHeartbeats 0 in
/-- Each fixed coefficient of the normalized linear output fiber, read in the inverse slope, extends
analytically across zero jointly with the field parameters, on disks of radius proportional to the
reciprocal of the fast degree. Source: `08-mixed.tex:878–905,1073–1137`. -/
theorem fastFiberOne_inverseSlope_germ (S : MixedSpec) (h : S.damped = true) {rv reta : ℝ}
    (hreta : reta ≤ S.parameterRadius) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ c : ℝ, 0 < c → c ≤ c0 → ∀ μ : MixedFastIndex S,
      ∃ g : ℂ × FastEndpointOrdinaryPoint S → ℂ,
        AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) ×ˢ
          fastEndpointOrdinaryRoom S rv reta) ∧
        ∀ z y, z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) → z ≠ 0 →
          y ∈ fastEndpointOrdinaryRoom S rv reta → g (z, y) = fastFiberOne S μ (z⁻¹, 0, y.2) := by
  classical
  let Λ : ℝ := (fastImbalanceSize S : ℝ)
  let L : ℝ := 32 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
    (2 / S.stateRadius + 1) / S.stateRadius
  let K : ℝ := 2 * Λ + L
  let c0 : ℝ := 1 / (K + 1)
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; positivity
  have hL : 0 ≤ L := by
    have hstate : 0 < S.stateRadius := S.stateRadius_positive
    have hfield : 0 < S.field.bound := S.field.bound_positive
    have hscale : 0 < 2 / S.stateRadius + 1 := by positivity
    have hpow : 0 < (2 : ℝ) ^ (S.left.count + S.right.count) :=
      pow_pos (by norm_num) _
    dsimp [L]
    positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKpos : 0 < K + 1 := by linarith [hK]
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  refine ⟨c0, hc0, ?_⟩
  intro c hc hc0 μ
  let D : ℕ := additiveFastDegree μ
  let r : ℝ := c / ((D : ℝ) + 1)
  let rState : ℝ := S.stateRadius / 16
  let EtaRoom : Set (ComplexSpace S.ordinaryDimension) :=
    {η | ‖η - complexify S.parameterCenter‖ < reta}
  let Core := ℂ × ComplexSpace S.ordinaryDimension
  let V : Set Core := Metric.ball (0 : ℂ) r ×ˢ EtaRoom
  let W : Set (Core × ℂ) := V ×ˢ Metric.ball (0 : ℂ) rState
  have hrState : 0 < rState := by
    dsimp [rState]
    exact div_pos S.stateRadius_positive (by norm_num)
  have hKnn : 0 ≤ K := hK
  have hcK : c * K ≤ 1 := by
    have hmul : c * K ≤ c0 * K := mul_le_mul_of_nonneg_right hc0 hKnn
    have hc0K : c0 * K ≤ 1 := by
      dsimp [c0]
      have heq : (1 / (K + 1)) * K = K / (K + 1) := by ring
      rw [heq, div_le_iff₀ hKpos]
      linarith
    exact hmul.trans hc0K
  have hcLambda : 2 * c * Λ ≤ 1 := by
    have hsmall : c * (2 * Λ) ≤ c * K := by
      have hKlower : 2 * Λ ≤ K := by
        dsimp [K]
        linarith [hL]
      exact mul_le_mul_of_nonneg_left hKlower hc.le
    nlinarith [hcK, hsmall]
  have hcInput : c * (2 * Λ + L) ≤ 1 := by
    simpa [K] using hcK
  have hcL : c * (2 * Λ +
      32 * S.field.bound * 2 ^ (S.left.count + S.right.count) *
        (2 / S.stateRadius + 1) / S.stateRadius) ≤ 1 := by
      simpa [L, Λ] using hcInput
  have hD : (D : ℝ) = additiveFastDegree μ := by rfl
  have hrpos : 0 < r := by
    dsimp [r, D]
    positivity
  have hrad {ν : MixedFastIndex S} (hν : ν ≤ μ) :
      r ≤ c / ((additiveFastDegree ν : ℝ) + 1) := by
    have hdeg : additiveFastDegree ν ≤ additiveFastDegree μ := by
      unfold additiveFastDegree
      exact Finset.sum_le_sum (fun i _ => hν i)
    have hdeg' : (additiveFastDegree ν : ℝ) ≤ (additiveFastDegree μ : ℝ) := by
      exact_mod_cast hdeg
    dsimp [r, D]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hc, hdeg']
  have hEtaOpen : IsOpen EtaRoom := by
    dsimp [EtaRoom]
    exact isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  have hVopen : IsOpen V := by
    dsimp [V]
    exact (Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℂ) r)).prod hEtaOpen
  have hWopen : IsOpen W := by
    dsimp [W]
    exact hVopen.prod (Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℂ) rState))
  have hEmbedAnalytic : AnalyticOnNhd ℂ
      (fun q : Core => (q.1, ((0 : ℂ), q.2))) V := by
    let e : Core →L[ℂ] ℂ × (ℂ × ComplexSpace S.ordinaryDimension) :=
      (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).prod
        ((0 : Core →L[ℂ] ℂ).prod
          (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)))
    have hlin : AnalyticOnNhd ℂ (fun q => e q) V := e.analyticOnNhd V
    have heq : V.EqOn (fun q => e q) (fun q => (q.1, ((0 : ℂ), q.2))) := by
      intro q hq
      change (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension) q,
        ((0 : Core →L[ℂ] ℂ) q,
          ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension) q)) =
        (q.1, ((0 : ℂ), q.2))
      simp
    exact AnalyticOnNhd.congr hVopen hlin heq
  have hcenter : S.stateCenter = 0 := S.damped_center h
  have hEmbedRoom (q : Core) (hq : q ∈ V) :
      ((0 : ℂ), q.2) ∈ fastEndpointOrdinaryRoom S rState reta := by
    change ‖(0 : ℂ) - (S.stateCenter : ℂ)‖ < rState ∧
      ‖q.2 - complexify S.parameterCenter‖ < reta
    rw [hcenter]
    exact ⟨by simpa using hrState, hq.2⟩
  have hGraphSpec (ν : MixedFastIndex S) :=
      fastGraph_inverseSlope_germ S h (rv := rState) (reta := reta) (c := c)
        hreta hc hcLambda ν
  have hBetaSpec (ν : MixedFastIndex S) :=
      fastBeta_inverseSlope_germ S h (rv := rState) (reta := reta) (c := c)
        hreta hc hcLambda ν
  have hInputSpec (ν : MixedFastIndex S) :=
      fastInputLog_inverseSlope_germ S h (rv := rState) (reta := reta) (c := c)
        (by dsimp [rState]; rfl) hreta hc hcL ν
  let graphGerm : MixedFastIndex S → Core → ℂ := fun ν q =>
    if ν = 0 then 0 else Classical.choose (hGraphSpec ν) (q.1, ((0 : ℂ), q.2))
  let betaGerm : MixedFastIndex S → Core → ℂ := fun ν q =>
    if ν = 0 then 0 else Classical.choose (hBetaSpec ν) (q.1, ((0 : ℂ), q.2))
  let inputGerm : MixedFastIndex S → Core → ℂ → ℂ := fun ν q v =>
    if ν = 0 then 0 else Classical.choose (hInputSpec ν) (q.1, (v, q.2))
  have hGraphAnalytic : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (graphGerm ν) V := by
    intro ν hν
    by_cases hν0 : ν = 0
    · simpa [graphGerm, hν0] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : Core => (0 : ℂ)) V)
    · have hmaps : Set.MapsTo (fun q : Core => (q.1, ((0 : ℂ), q.2))) V
          (Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) ×ˢ
            fastEndpointOrdinaryRoom S rState reta) := by
        intro q hq
        exact ⟨Metric.ball_subset_ball (hrad hν) hq.1, hEmbedRoom q hq⟩
      have hcomp := (Classical.choose_spec (hGraphSpec ν)).1.comp hEmbedAnalytic hmaps
      have hEq : V.EqOn
          (fun q => Classical.choose (hGraphSpec ν) (q.1, ((0 : ℂ), q.2)))
          (graphGerm ν) := by
        intro q hq
        simp [graphGerm, hν0]
      exact AnalyticOnNhd.congr hVopen hcomp hEq
  have hBetaAnalytic : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (betaGerm ν) V := by
    intro ν hν
    by_cases hν0 : ν = 0
    · simpa [betaGerm, hν0] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : Core => (0 : ℂ)) V)
    · have hmaps : Set.MapsTo (fun q : Core => (q.1, ((0 : ℂ), q.2))) V
          (Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) ×ˢ
            fastEndpointOrdinaryRoom S rState reta) := by
        intro q hq
        exact ⟨Metric.ball_subset_ball (hrad hν) hq.1, hEmbedRoom q hq⟩
      have hcomp := (Classical.choose_spec (hBetaSpec ν)).1.comp hEmbedAnalytic hmaps
      have hEq : V.EqOn
          (fun q => Classical.choose (hBetaSpec ν) (q.1, ((0 : ℂ), q.2)))
          (betaGerm ν) := by
        intro q hq
        simp [betaGerm, hν0]
      exact AnalyticOnNhd.congr hVopen hcomp hEq
  have hInputMapAnalytic : AnalyticOnNhd ℂ
      (fun p : Core × ℂ => (p.1.1, (p.2, p.1.2))) W := by
    let pz : (Core × ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
        (ContinuousLinearMap.fst ℂ Core ℂ)
    let pv : (Core × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ Core ℂ
    let pη : (Core × ℂ) →L[ℂ] ComplexSpace S.ordinaryDimension :=
      (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
        (ContinuousLinearMap.fst ℂ Core ℂ)
    let e : (Core × ℂ) →L[ℂ] ℂ × (ℂ × ComplexSpace S.ordinaryDimension) :=
      pz.prod (pv.prod pη)
    have hlin : AnalyticOnNhd ℂ (fun p => e p) W := e.analyticOnNhd W
    have heq : W.EqOn (fun p => e p) (fun p => (p.1.1, (p.2, p.1.2))) := by
      intro p hp
      simp [e, pz, pv, pη, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply]
    exact AnalyticOnNhd.congr hWopen hlin heq
  have hInputMap : ∀ p : Core × ℂ, p ∈ W →
      (p.1.1, (p.2, p.1.2)) ∈
        Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) ×ˢ
          fastEndpointOrdinaryRoom S rState reta := by
    intro p hp
    rcases hp with ⟨⟨hz, hη⟩, hv⟩
    have hstate : ‖p.2 - (S.stateCenter : ℂ)‖ < rState := by
      simpa [hcenter] using hv
    exact ⟨by simpa [D, r] using hz,
      ⟨hstate, by simpa [EtaRoom] using hη⟩⟩
  have hInputAnalytic : ∀ ν, ν ≤ μ →
      AnalyticOnNhd ℂ (fun p : Core × ℂ => inputGerm ν p.1 p.2) W := by
    intro ν hν
    by_cases hν0 : ν = 0
    · simpa [inputGerm, hν0] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : Core × ℂ => (0 : ℂ)) W)
    · have hmaps : Set.MapsTo (fun p : Core × ℂ => (p.1.1, (p.2, p.1.2))) W
          (Metric.ball (0 : ℂ) (c / ((additiveFastDegree ν : ℝ) + 1)) ×ˢ
            fastEndpointOrdinaryRoom S rState reta) := by
        intro p hp
        rcases hp with ⟨⟨hz, hη⟩, hv⟩
        have hstate : ‖p.2 - (S.stateCenter : ℂ)‖ < rState := by
          simpa [hcenter] using hv
        exact ⟨Metric.ball_subset_ball (hrad hν) hz, ⟨hstate, hη⟩⟩
      have hcomp := (Classical.choose_spec (hInputSpec ν)).1.comp hInputMapAnalytic hmaps
      have hEq : W.EqOn
          (fun p => Classical.choose (hInputSpec ν) (p.1.1, (p.2, p.1.2)))
          (fun p => inputGerm ν p.1 p.2) := by
        intro p hp
        simp [inputGerm, hν0]
      exact AnalyticOnNhd.congr hWopen hcomp hEq
  have hInputValue : ∀ ν q v, ν ≤ μ → q ∈ V → q.1 ≠ 0 →
      v ∈ Metric.ball (0 : ℂ) rState →
      inputGerm ν q v = fastInputLog S ν ((q.1⁻¹, 0, q.2), v) := by
    intro ν q v hν hq hz hv
    by_cases hν0 : ν = 0
    · simp [inputGerm, hν0, fastInputLog_zero_here]
    · have hroom := hEmbedRoom q hq
      have hroom' : (v, q.2) ∈ fastEndpointOrdinaryRoom S rState reta := by
        change ‖v - (S.stateCenter : ℂ)‖ < rState ∧
          ‖q.2 - complexify S.parameterCenter‖ < reta
        rw [hcenter]
        have hv' : ‖v‖ < rState := by simpa [Metric.mem_ball, dist_eq_norm] using hv
        simpa [hcenter] using ⟨hv', hq.2⟩
      simpa [inputGerm, hν0] using
        (Classical.choose_spec (hInputSpec ν)).2 q.1 (v, q.2)
          (Metric.ball_subset_ball (hrad hν) hq.1) hz hroom'
  have hGraphValue : ∀ ν q, ν ≤ μ → q ∈ V → q.1 ≠ 0 →
      graphGerm ν q = fastGraph S ν (q.1⁻¹, 0, q.2) := by
    intro ν q hν hq hz
    by_cases hν0 : ν = 0
    · simp [graphGerm, hν0, fastGraph_zero_here]
    · have hroom := hEmbedRoom q hq
      simpa [graphGerm, hν0] using
        (Classical.choose_spec (hGraphSpec ν)).2 q.1 ((0 : ℂ), q.2)
          (Metric.ball_subset_ball (hrad hν) hq.1) hz hroom
  have hBetaValue : ∀ ν q, ν ≤ μ → q ∈ V → q.1 ≠ 0 →
      betaGerm ν q = fastBeta S ν (q.1⁻¹, 0, q.2) := by
    intro ν q hν hq hz
    by_cases hν0 : ν = 0
    · simp [betaGerm, hν0, fastBeta]
    · have hroom := hEmbedRoom q hq
      simpa [betaGerm, hν0] using
        (Classical.choose_spec (hBetaSpec ν)).2 q.1 ((0 : ℂ), q.2)
          (Metric.ball_subset_ball (hrad hν) hq.1) hz hroom
  let unitGerm : MixedFastIndex S → Core → ℂ → ℂ := fun κ q v =>
    mixedCoefficientAnalytic Complex.exp (fun ν => inputGerm ν q v) κ
  have hUnitAnalytic : ∀ κ, κ ≤ μ →
      AnalyticOnNhd ℂ (fun p : Core × ℂ => unitGerm κ p.1 p.2) W := by
    intro κ hκ
    unfold unitGerm
    apply analyticOnNhd_mixedCoefficientAnalytic
    · intro ν hν
      exact hInputAnalytic ν (hν.trans hκ)
    · intro j
      have hExp : iteratedDeriv j Complex.exp = Complex.exp := by
        simpa using (iteratedDeriv_cexp_const_mul j (1 : ℂ))
      rw [hExp]
      have hconst : (fun p : Core × ℂ => Complex.exp (inputGerm 0 p.1 p.2)) =
          fun _ => (1 : ℂ) := by
        funext p
        simp [inputGerm]
      rw [hconst]
      exact analyticOnNhd_const
  have hUnitJointOpen : ∀ κ, κ ≤ μ →
      AnalyticOnNhd ℂ (fun p : Core × ℂ => unitGerm κ p.1 p.2) W := hUnitAnalytic
  have hUnitTaylor : ∀ κ, κ ≤ μ → ∀ j,
      AnalyticOnNhd ℂ (fun q : Core => iteratedDeriv j (unitGerm κ q) 0) V := by
    intro κ hκ j
    have h := analyticOnNhd_iteratedDeriv_snd hWopen (hUnitJointOpen κ hκ) j
    apply h.mono
    intro q hq
    change (q, (0 : ℂ)) ∈ W
    exact ⟨hq, Metric.mem_ball.2 (by simpa using hrState)⟩
  have hUnitValue : ∀ κ q, κ ≤ μ → q ∈ V → q.1 ≠ 0 → ∀ v,
      v ∈ Metric.ball (0 : ℂ) rState →
        unitGerm κ q v = mixedInputUnit (fastInputLog S)
          (q.1⁻¹, 0, q.2) v κ := by
    intro κ q hκ hq hz v hv
    by_cases hκ0 : κ = 0
    · subst κ
      simp [unitGerm, mixedInputUnit, mixedCoefficientAnalytic_zero_here, inputGerm,
        fastInputLog_zero_here]
    · unfold unitGerm mixedInputUnit
      apply mixedCoefficientAnalytic_congr
      intro ν hν
      exact hInputValue ν q v (hν.trans hκ) hq hz hv
  let inputGraphGerm : MixedFastIndex S → Core → ℂ := fun ν q =>
    mixedStateComposition S (fun κ v => unitGerm κ q v) (fun κ => graphGerm κ q) ν
  have hInputGraphAnalytic : ∀ ν, ν ≤ μ →
      AnalyticOnNhd ℂ (inputGraphGerm ν) V := by
    intro ν hν
    unfold inputGraphGerm
    apply analyticOnNhd_mixedStateComposition_here S
    · intro κ hκ j
      exact hUnitTaylor κ (hκ.trans hν) j
    · intro κ hκ
      exact hGraphAnalytic κ (hκ.trans hν)
  have hInputGraphValue : ∀ ν q, ν ≤ μ → q ∈ V → q.1 ≠ 0 →
      inputGraphGerm ν q = fastInputGraph S (q.1⁻¹, 0, q.2) ν := by
    intro ν q hν hq hz
    change mixedStateComposition S (fun κ v => unitGerm κ q v)
        (fun κ => graphGerm κ q) ν =
      mixedStateComposition S
        (fun κ v => mixedInputUnit (fastInputLog S) (q.1⁻¹, 0, q.2) v κ)
        (fun κ => fastGraph S κ (q.1⁻¹, 0, q.2)) ν
    apply mixedStateComposition_congr
    · intro κ hκ j
      have hnear : (fun v => unitGerm κ q v) =ᶠ[𝓝 (0 : ℂ)]
          (fun v => mixedInputUnit (fastInputLog S) (q.1⁻¹, 0, q.2) v κ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrState] with v hv
        exact hUnitValue κ q (hκ.trans hν) hq hz v hv
      exact hnear.iteratedDeriv_eq j
    · intro κ hκ
      exact hGraphValue κ q (hκ.trans hν) hq hz
  have hEtaAnalytic : AnalyticOnNhd ℂ (fun q : Core => q.2) V :=
    analyticOnNhd_snd
  have hEtaMaps : Set.MapsTo (fun q : Core => q.2) V
      {η | ‖η - complexify S.parameterCenter‖ < S.parameterRadius} := by
    intro q hq
    exact lt_of_lt_of_le hq.2 hreta
  have hFieldTaylor : ∀ κ j,
      AnalyticOnNhd ℂ
        (fun q : Core => iteratedDeriv j
          (fun v => deriv (mixedChartField S q.2 κ) v) 0) V := by
    intro κ j
    have ht := (mixedChartField_taylor_analytic S h κ (j + 1)).comp
      hEtaAnalytic hEtaMaps
    have ht' : AnalyticOnNhd ℂ
        (fun q : Core => iteratedDeriv (j + 1) (mixedChartField S q.2 κ) 0) V := by
      simpa only [Function.comp_def] using ht
    simpa only [iteratedDeriv_succ'] using ht'
  let linearLogGerm : MixedFastIndex S → Core → ℂ := fun ν q =>
    if mixedChartImbalance S ν = 0 then 0 else
      (mixedStateComposition S (fun κ v => deriv (mixedChartField S q.2 κ) v)
        (fun κ => graphGerm κ q) ν - betaGerm ν q) /
          (mixedChartImbalance S ν : ℂ)
  have hLinearLogAnalytic : ∀ ν, ν ≤ μ →
      AnalyticOnNhd ℂ (linearLogGerm ν) V := by
    intro ν hν
    by_cases hbal : mixedChartImbalance S ν = 0
    · simpa [linearLogGerm, hbal] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : Core => (0 : ℂ)) V)
    · have hcomp : AnalyticOnNhd ℂ
          (fun q : Core => mixedStateComposition S
            (fun κ v => deriv (mixedChartField S q.2 κ) v)
            (fun κ => graphGerm κ q) ν) V := by
        apply analyticOnNhd_mixedStateComposition_here S
        · intro κ hκ j
          exact hFieldTaylor κ j
        · intro κ hκ
          exact hGraphAnalytic κ (hκ.trans hν)
      have hnum := hcomp.sub (hBetaAnalytic ν hν)
      simpa [linearLogGerm, hbal] using hnum.div_const
  have hLinearLogValue : ∀ ν q, ν ≤ μ → q ∈ V → q.1 ≠ 0 →
      linearLogGerm ν q = fastLinearLog S (q.1⁻¹, 0, q.2) ν := by
    intro ν q hν hq hz
    by_cases hbal : mixedChartImbalance S ν = 0
    · simp [linearLogGerm, fastLinearLog, hbal]
    · have hcomp : mixedStateComposition S
          (fun κ v => deriv (mixedChartField S q.2 κ) v)
          (fun κ => graphGerm κ q) ν =
        mixedStateComposition S
          (fun κ v => deriv (mixedChartField S q.2 κ) v)
          (fun κ => fastGraph S κ (q.1⁻¹, 0, q.2)) ν := by
        apply mixedStateComposition_congr
        · intro κ hκ j
          rfl
        · intro κ hκ
          exact hGraphValue κ q (hκ.trans hν) hq hz
      simp only [linearLogGerm, fastLinearLog, fastDerivComposition, if_neg hbal]
      rw [hcomp, hBetaValue ν q hν hq hz]
  have hLinearLogZero : ∀ q : Core, linearLogGerm 0 q = 0 := by
    intro q
    simp [linearLogGerm, mixedChartImbalance, mixedChartLeftCharge,
      mixedChartRightCharge, mixedLeftCost, mixedRightCost]
  let seedGerm : MixedFastIndex S → Core → ℂ := fun ν q =>
    mixedCoefficientAnalytic Complex.exp (fun κ => linearLogGerm κ q) ν
  have hSeedAnalytic : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (seedGerm ν) V := by
    intro ν hν
    unfold seedGerm
    apply analyticOnNhd_mixedCoefficientAnalytic
    · intro κ hκ
      exact hLinearLogAnalytic κ (hκ.trans hν)
    · intro j
      have hconst : (fun q : Core =>
          iteratedDeriv j Complex.exp (linearLogGerm 0 q)) =
          fun _ => iteratedDeriv j Complex.exp 0 := by
        funext q
        rw [hLinearLogZero]
      rw [hconst]
      exact analyticOnNhd_const
  have hSeedValue : ∀ ν q, ν ≤ μ → q ∈ V → q.1 ≠ 0 →
      seedGerm ν q = fastLinearSeed S (q.1⁻¹, 0, q.2) ν := by
    intro ν q hν hq hz
    unfold seedGerm fastLinearSeed
    apply mixedCoefficientAnalytic_congr
    intro κ hκ
    exact hLinearLogValue κ q (hκ.trans hν) hq hz
  let defectGerm : MixedFastIndex S → Core → ℂ := fun ν q =>
    if ν = 0 then 1 else
      mixedCoefficientProduct (fun κ => inputGraphGerm κ q) (fun κ => seedGerm κ q) ν
  have hDefectAnalytic : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (defectGerm ν) V := by
    intro ν hν
    by_cases hν0 : ν = 0
    · simpa [defectGerm, hν0] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : Core => (1 : ℂ)) V)
    · have hprod : AnalyticOnNhd ℂ
          (fun q : Core => mixedCoefficientProduct
            (fun κ => inputGraphGerm κ q) (fun κ => seedGerm κ q) ν) V := by
        apply analyticOnNhd_mixedCoefficientProduct
        · intro κ hκ
          exact hInputGraphAnalytic κ (hκ.trans hν)
        · intro κ hκ
          exact hSeedAnalytic κ (hκ.trans hν)
      simpa [defectGerm, hν0] using hprod
  have hDefectValue : ∀ ν q, ν ≤ μ → q ∈ V → q.1 ≠ 0 →
      defectGerm ν q = fastLinearDefect S (q.1⁻¹, 0, q.2) ν := by
    intro ν q hν hq hz
    by_cases hν0 : ν = 0
    · simp [defectGerm, hν0, fastLinearDefect_zero_here]
    · unfold defectGerm
      rw [if_neg hν0]
      apply mixedCoefficientProduct_congr
      · intro κ hκ
        exact hInputGraphValue κ q (hκ.trans hν) hq hz
      · intro κ hκ
        exact hSeedValue κ q (hκ.trans hν) hq hz
  let reciprocalGerm : MixedFastIndex S → Core → ℂ := fun ν q =>
    if mixedChartImbalance S ν = 0 then
      mixedCoefficientAnalytic (fun z : ℂ => z⁻¹) (fun κ => defectGerm κ q) ν
    else 0
  have hReciprocalAnalytic : ∀ ν, ν ≤ μ →
      AnalyticOnNhd ℂ (reciprocalGerm ν) V := by
    intro ν hν
    by_cases hbal : mixedChartImbalance S ν = 0
    · unfold reciprocalGerm
      have hrec : AnalyticOnNhd ℂ
          (fun q : Core => mixedCoefficientAnalytic (fun z : ℂ => z⁻¹)
            (fun κ => defectGerm κ q) ν) V := by
        apply analyticOnNhd_mixedCoefficientAnalytic
        · intro κ hκ
          exact hDefectAnalytic κ (hκ.trans hν)
        · intro j
          have hconst : (fun q : Core =>
              iteratedDeriv j (fun z : ℂ => z⁻¹) (defectGerm 0 q)) =
              fun _ => iteratedDeriv j (fun z : ℂ => z⁻¹) 1 := by
            funext q
            simp [defectGerm]
          rw [hconst]
          exact analyticOnNhd_const
      simpa [reciprocalGerm, hbal] using hrec
    · simpa [reciprocalGerm, hbal] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : Core => (0 : ℂ)) V)
  have hReciprocalValue : ∀ ν q, ν ≤ μ → q ∈ V → q.1 ≠ 0 →
      reciprocalGerm ν q = fastBalancedReciprocal S (q.1⁻¹, 0, q.2) ν := by
    intro ν q hν hq hz
    by_cases hbal : mixedChartImbalance S ν = 0
    · unfold reciprocalGerm fastBalancedReciprocal
      rw [if_pos hbal, if_pos hbal]
      apply mixedCoefficientAnalytic_congr
      intro κ hκ
      exact hDefectValue κ q (hκ.trans hν) hq hz
    · simp [reciprocalGerm, fastBalancedReciprocal, hbal]
  let fiberGerm : Core → ℂ := fun q =>
    mixedCoefficientProduct (fun ν => seedGerm ν q) (fun ν => reciprocalGerm ν q) μ
  have hFiberAnalytic : AnalyticOnNhd ℂ fiberGerm V := by
    unfold fiberGerm
    apply analyticOnNhd_mixedCoefficientProduct
    · intro ν hν
      exact hSeedAnalytic ν hν
    · intro ν hν
      exact hReciprocalAnalytic ν hν
  have hFiberValue : ∀ q, q ∈ V → q.1 ≠ 0 →
      fiberGerm q = fastFiberOne S μ (q.1⁻¹, 0, q.2) := by
    intro q hq hz
    unfold fiberGerm fastFiberOne
    apply mixedCoefficientProduct_congr
    · intro ν hν
      exact hSeedValue ν q hν hq hz
    · intro ν hν
      exact hReciprocalValue ν q hν hq hz
  let project : ℂ × FastEndpointOrdinaryPoint S →L[ℂ] Core :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ComplexSpace S.ordinaryDimension)).prod
      ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × ComplexSpace S.ordinaryDimension)))
  let g : ℂ × FastEndpointOrdinaryPoint S → ℂ := fun p => fiberGerm (project p)
  refine ⟨g, ?_, ?_⟩
  · have hproject : AnalyticOnNhd ℂ project
        (Metric.ball (0 : ℂ) r ×ˢ fastEndpointOrdinaryRoom S rv reta) :=
      project.analyticOnNhd _
    have hmaps : Set.MapsTo (fun p => project p)
        (Metric.ball (0 : ℂ) r ×ˢ fastEndpointOrdinaryRoom S rv reta) V := by
      intro p hp
      have heq : project p = (p.1, p.2.2) := by
        dsimp [project]
        rfl
      change project p ∈ V
      rw [heq]
      exact ⟨hp.1, hp.2.2⟩
    simpa [g, project, Function.comp_def, r, D] using hFiberAnalytic.comp hproject hmaps
  · intro z y hz hzne hy
    exact hFiberValue (z, y.2) ⟨hz, hy.2⟩ hzne

end Hilbert16.MixedLayers

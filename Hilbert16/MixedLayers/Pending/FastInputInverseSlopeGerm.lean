import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.FieldTaylorAnalytic
import Hilbert16.MixedLayers.Pending.ImbalanceDegreeBound
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- Each fixed input coefficient, read in the inverse slope, extends analytically across zero jointly
with the field parameters, on a disk of radius proportional to the reciprocal of its fast degree.
Source: `08-mixed.tex:836–850,1073–1137`. -/
private theorem norm_mixedChartImbalance_le_fastImbalanceSize_degree
    (S : MixedSpec) (μ : MixedFastIndex S) :
    ‖(mixedChartImbalance S μ : ℂ)‖ ≤
      (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
  classical
  have hleft (j : Fin S.left.count) :
      ‖(S.left.intercept j : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) := by
    have hsingle : ‖(S.left.intercept j : ℂ)‖₊ ≤
        ∑ i, ‖(S.left.intercept i : ℂ)‖₊ :=
      Finset.single_le_sum (f := fun i : Fin S.left.count =>
        ‖(S.left.intercept i : ℂ)‖₊) (fun i hi => by positivity) (Finset.mem_univ j)
    have htotal : (∑ i, ‖(S.left.intercept i : ℂ)‖₊) ≤ fastImbalanceSize S := by
      unfold fastImbalanceSize
      have hpos : (0 : NNReal) ≤ ∑ i : Fin S.right.count,
          ‖(S.right.intercept i : ℂ)‖₊ :=
        Finset.sum_nonneg (fun i hi => by positivity)
      calc
        (∑ i, ‖(S.left.intercept i : ℂ)‖₊) = 0 +
            ∑ i, ‖(S.left.intercept i : ℂ)‖₊ := by simp
        _ ≤ 1 + ∑ i, ‖(S.left.intercept i : ℂ)‖₊ :=
          by
            simpa [add_comm] using
              add_le_add_right (by norm_num : (0 : NNReal) ≤ 1)
                (∑ i, ‖(S.left.intercept i : ℂ)‖₊)
        _ ≤ 1 + (∑ i, ‖(S.left.intercept i : ℂ)‖₊) +
            ∑ i, ‖(S.right.intercept i : ℂ)‖₊ := by
          simpa using add_le_add_left hpos (1 + ∑ i, ‖(S.left.intercept i : ℂ)‖₊)
    have hNN : ‖(S.left.intercept j : ℂ)‖₊ ≤ fastImbalanceSize S := hsingle.trans htotal
    have hNNR : (‖(S.left.intercept j : ℂ)‖₊ : ℝ) ≤ (fastImbalanceSize S : ℝ) :=
      NNReal.coe_le_coe.mpr hNN
    simpa only [coe_nnnorm, Complex.norm_ratCast, ← Rat.norm_cast_real,
      Real.norm_eq_abs] using hNNR
  have hright (j : Fin S.right.count) :
      ‖(S.right.intercept j : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) := by
    have hsingle : ‖(S.right.intercept j : ℂ)‖₊ ≤
        ∑ i, ‖(S.right.intercept i : ℂ)‖₊ :=
      Finset.single_le_sum (f := fun i : Fin S.right.count =>
        ‖(S.right.intercept i : ℂ)‖₊) (fun i hi => by positivity) (Finset.mem_univ j)
    have htotal : (∑ i, ‖(S.right.intercept i : ℂ)‖₊) ≤ fastImbalanceSize S := by
      unfold fastImbalanceSize
      have hpos : (0 : NNReal) ≤ ∑ i : Fin S.left.count,
          ‖(S.left.intercept i : ℂ)‖₊ :=
        Finset.sum_nonneg (fun i hi => by positivity)
      calc
        (∑ i, ‖(S.right.intercept i : ℂ)‖₊) = 0 +
            ∑ i, ‖(S.right.intercept i : ℂ)‖₊ := by simp
        _ ≤ 1 + (∑ i, ‖(S.left.intercept i : ℂ)‖₊) +
            ∑ i, ‖(S.right.intercept i : ℂ)‖₊ := by
          simpa only [zero_add, add_assoc, add_comm] using
            add_le_add_right (show (0 : NNReal) ≤
              1 + ∑ i, ‖(S.left.intercept i : ℂ)‖₊ by positivity)
              (∑ i, ‖(S.right.intercept i : ℂ)‖₊)
    have hNN : ‖(S.right.intercept j : ℂ)‖₊ ≤ fastImbalanceSize S := hsingle.trans htotal
    have hNNR : (‖(S.right.intercept j : ℂ)‖₊ : ℝ) ≤ (fastImbalanceSize S : ℝ) :=
      NNReal.coe_le_coe.mpr hNN
    simpa only [coe_nnnorm, Complex.norm_ratCast, ← Rat.norm_cast_real,
      Real.norm_eq_abs] using hNNR
  have hleftCost :
      ‖(mixedLeftCost S false μ : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) *
        (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
    change ‖((∑ j : Fin S.left.count,
        S.left.intercept j * (μ (Fin.castAdd S.right.count j) : ℚ) : ℚ) : ℂ)‖ ≤ _
    rw [Rat.cast_sum]
    push_cast
    calc
      _ ≤ ∑ j : Fin S.left.count,
          ‖(S.left.intercept j : ℂ) * (μ (Fin.castAdd S.right.count j) : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : Fin S.left.count,
          (fastImbalanceSize S : ℝ) * (μ (Fin.castAdd S.right.count j) : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hcast :
            ‖(S.left.intercept j : ℂ) * (μ (Fin.castAdd S.right.count j) : ℂ)‖ =
              ‖(S.left.intercept j : ℂ)‖ * (μ (Fin.castAdd S.right.count j) : ℝ) := by
          rw [norm_mul]
          simp
        rw [hcast]
        exact mul_le_mul_of_nonneg_right (hleft j) (Nat.cast_nonneg _)
      _ = (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by
        rw [← Finset.mul_sum]
  have hrightCost :
      ‖(mixedRightCost S false μ : ℂ)‖ ≤ (fastImbalanceSize S : ℝ) *
        (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) := by
    change ‖((∑ j : Fin S.right.count,
        S.right.intercept j * (μ (Fin.natAdd S.left.count j) : ℚ) : ℚ) : ℂ)‖ ≤ _
    rw [Rat.cast_sum]
    push_cast
    calc
      _ ≤ ∑ j : Fin S.right.count,
          ‖(S.right.intercept j : ℂ) * (μ (Fin.natAdd S.left.count j) : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j : Fin S.right.count,
          (fastImbalanceSize S : ℝ) * (μ (Fin.natAdd S.left.count j) : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hcast :
            ‖(S.right.intercept j : ℂ) * (μ (Fin.natAdd S.left.count j) : ℂ)‖ =
              ‖(S.right.intercept j : ℂ)‖ * (μ (Fin.natAdd S.left.count j) : ℝ) := by
          rw [norm_mul]
          simp
        rw [hcast]
        exact mul_le_mul_of_nonneg_right (hright j) (Nat.cast_nonneg _)
      _ = (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) := by
        rw [← Finset.mul_sum]
  change ‖((mixedRightCost S false μ - mixedLeftCost S false μ : ℚ) : ℂ)‖ ≤ _
  rw [Rat.cast_sub]
  calc
    _ ≤ ‖(mixedRightCost S false μ : ℂ)‖ +
        ‖(mixedLeftCost S false μ : ℂ)‖ := norm_sub_le _ _
    _ ≤ (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) +
        (fastImbalanceSize S : ℝ) *
          (∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) :=
      add_le_add hrightCost hleftCost
    _ = (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
      calc
        _ = (fastImbalanceSize S : ℝ) *
            ((∑ j : Fin S.right.count, (μ (Fin.natAdd S.left.count j) : ℝ)) +
              ∑ j : Fin S.left.count, (μ (Fin.castAdd S.right.count j) : ℝ)) := by ring
        _ = (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) := by
          congr 1
          simp only [additiveFastDegree, Fin.sum_univ_add, Nat.cast_sum, Nat.cast_add,
            Fin.append_left, Fin.append_right]
          ring

private def inverseSlopeFastInputStep (S : MixedSpec)
    (x : ℂ × FastEndpointOrdinaryPoint S)
    (u : MixedFastIndex S × ℕ → ℂ) (p : MixedFastIndex S × ℕ) : ℂ := by
  classical
  exact if p.1 = 0 ∨ (p.2 = 0 ∧ mixedChartImbalance S p.1 = 0) then 0
    else if p.2 = 0 then
      fastInputRhs S x.2.2 (fun μ m => u (μ, m)) p.1 p.2 /
        (mixedChartImbalance S p.1 : ℂ)
    else
      x.1 / ((mixedChartImbalance S p.1 : ℂ) * x.1 - (p.2 : ℂ)) *
        fastInputRhs S x.2.2 (fun μ m => u (μ, m)) p.1 p.2

private def inverseSlopeFastInputIter (S : MixedSpec) :
    ℕ → (ℂ × FastEndpointOrdinaryPoint S) → MixedFastIndex S × ℕ → ℂ
  | 0 => fun _ _ => 0
  | k + 1 => fun x p => inverseSlopeFastInputStep S x (inverseSlopeFastInputIter S k x) p

private theorem inverseSlopeFastTaylor_analytic (S : MixedSpec) (h : S.damped = true)
    {rv reta : ℝ} (hreta : reta ≤ S.parameterRadius)
    (U : Set (ℂ × FastEndpointOrdinaryPoint S))
    (hU : U ⊆ Set.univ ×ˢ fastEndpointOrdinaryRoom S rv reta)
    (κ : MixedFastIndex S) (j : ℕ) :
    AnalyticOnNhd ℂ (fun x => fastTaylor S x.2.2 κ j) U := by
  by_cases hκ : κ = 0
  · simp [fastTaylor, fastField, hκ]
    exact analyticOnNhd_const
  · have hη : AnalyticOnNhd ℂ (fun x : ℂ × FastEndpointOrdinaryPoint S => x.2.2) U := by
      let π₁ : ℂ × FastEndpointOrdinaryPoint S →L[ℂ] FastEndpointOrdinaryPoint S :=
        ContinuousLinearMap.snd ℂ ℂ (FastEndpointOrdinaryPoint S)
      let π₂ : FastEndpointOrdinaryPoint S →L[ℂ] ComplexSpace S.ordinaryDimension :=
        ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)
      change AnalyticOnNhd ℂ (fun x => (π₂.comp π₁) x) U
      exact (π₂.comp π₁).analyticOnNhd U
    have hτ := mixedChartField_taylor_analytic S h κ j
    have hτ' : AnalyticOnNhd ℂ
        (fun x : ℂ × FastEndpointOrdinaryPoint S =>
          iteratedDeriv j (mixedChartField S x.2.2 κ) 0) U := by
      apply hτ.comp hη
      intro x hx
      have hxroom := hU hx
      exact lt_of_lt_of_le hxroom.2.2 hreta
    simpa [fastTaylor, fastField, hκ] using
      (hτ'.div_const (c := (j.factorial : ℂ)))

private theorem inverseSlope_analyticOnNhd_coeff_finiteFastPolynomial
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (N : ℕ)
    (a : (Fin n → ℕ) → E → ℂ) (ha : ∀ ν, AnalyticOnNhd ℂ (a ν) U)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => a ν x)).coeff m) U := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ ν ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun ν => (∑ i, (ν i).val) ≤ N),
        fun x => if Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
          then a (fun i => (ν i).val) x else 0) U := by
    apply Finset.analyticOnNhd_sum
    intro ν hν
    by_cases hm : Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
    · simpa [hm] using ha (fun i => (ν i).val)
    · simpa [hm] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  simpa only [finiteFastPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    ← Finset.sum_fn] using hsum

private theorem inverseSlope_analyticOnNhd_coeff_mul_finiteFast
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (N : ℕ)
    (a b : (Fin n → ℕ) → E → ℂ)
    (ha : ∀ ν, AnalyticOnNhd ℂ (a ν) U) (hb : ∀ ν, AnalyticOnNhd ℂ (b ν) U)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x =>
      (finiteFastPolynomial N (fun ν => a ν x) *
        finiteFastPolynomial N (fun ν => b ν x)).coeff m) U := by
  classical
  have ha' : ∀ k : Fin n →₀ ℕ,
      AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => a ν x)).coeff k) U := by
    intro k
    exact inverseSlope_analyticOnNhd_coeff_finiteFastPolynomial N a ha k
  have hb' : ∀ k : Fin n →₀ ℕ,
      AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => b ν x)).coeff k) U := by
    intro k
    exact inverseSlope_analyticOnNhd_coeff_finiteFastPolynomial N b hb k
  have hsum : AnalyticOnNhd ℂ
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        fun x => (finiteFastPolynomial N (fun ν => a ν x)).coeff p.1 *
          (finiteFastPolynomial N (fun ν => b ν x)).coeff p.2) U := by
    apply Finset.analyticOnNhd_sum
    intro p hp
    exact (ha' p.1).mul (hb' p.2)
  simpa only [← Finset.sum_fn, MvPolynomial.coeff_mul] using hsum

private theorem inverseSlope_finiteFastPolynomial_coeff {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℂ) (m : Fin n →₀ ℕ) :
    (finiteFastPolynomial N c).coeff m =
      if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let T : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun ν => (∑ i, (ν i).val) ≤ N)
  let e (ν : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (ν i).val)
  change (∑ ν ∈ T,
    MvPolynomial.monomial (e ν) (c (fun i => (ν i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · rw [if_pos hN]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let νm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : νm ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [νm] using hN
    have hexp : e νm = m := by
      ext i
      simp [e, νm, Finsupp.equivFunOnFinite]
    have huniq {ν : Fin n → Fin (N + 1)} (he : e ν = m) : ν = νm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, νm] using hi
    rw [Finset.sum_eq_single νm]
    · simp [hexp, νm]
    · intro ν hν hne
      have hnot : e ν ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · rw [if_neg hN]
    apply Finset.sum_eq_zero
    intro ν hν
    have hνN : (∑ i, (ν i).val) ≤ N := by simpa [T] using hν
    have hnot : e ν ≠ m := by
      intro he
      have hcoord (i : Fin n) : (ν i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (ν i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hνN
      exact hN hνN
    simp [hnot]

private theorem inverseSlope_mixedCoefficientProduct_congr_direct {n : ℕ}
    {a a' b b' : (Fin n → ℕ) → ℂ} {μ : Fin n → ℕ}
    (ha : ∀ ν, ν ≤ μ → a ν = a' ν) (hb : ∀ ν, ν ≤ μ → b ν = b' ν) :
    mixedCoefficientProduct a b μ = mixedCoefficientProduct a' b' μ := by
  classical
  let N := additiveFastDegree μ
  let m := Finsupp.equivFunOnFinite.symm μ
  have hdegree (k : Fin n →₀ ℕ) (hk : k ≤ m) : ∑ i, k i ≤ N := by
    have hcoord (i : Fin n) : k i ≤ μ i := by
      have hi := hk i
      simpa [m, Finsupp.equivFunOnFinite] using hi
    calc
      (∑ i : Fin n, k i) ≤ ∑ i, μ i :=
        Finset.sum_le_sum (fun i _ => hcoord i)
      _ = N := by simp [N, additiveFastDegree]
  have hcoeffA (k : Fin n →₀ ℕ) (hk : k ≤ m) :
      (finiteFastPolynomial N a).coeff k = (finiteFastPolynomial N a').coeff k := by
    have hkN := hdegree k hk
    rw [inverseSlope_finiteFastPolynomial_coeff,
      inverseSlope_finiteFastPolynomial_coeff, if_pos hkN, if_pos hkN]
    exact ha (fun i => k i) (by
      intro i
      have hi := hk i
      simpa [m, Finsupp.equivFunOnFinite] using hi)
  have hcoeffB (k : Fin n →₀ ℕ) (hk : k ≤ m) :
      (finiteFastPolynomial N b).coeff k = (finiteFastPolynomial N b').coeff k := by
    have hkN := hdegree k hk
    rw [inverseSlope_finiteFastPolynomial_coeff,
      inverseSlope_finiteFastPolynomial_coeff, if_pos hkN, if_pos hkN]
    exact hb (fun i => k i) (by
      intro i
      have hi := hk i
      simpa [m, Finsupp.equivFunOnFinite] using hi)
  change (finiteFastPolynomial N a * finiteFastPolynomial N b).coeff m =
    (finiteFastPolynomial N a' * finiteFastPolynomial N b').coeff m
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro q hq
  have hqadd : q.1 + q.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  have hq1 : q.1 ≤ m := by
    intro i
    have hi := congrArg (fun v : Fin n →₀ ℕ => v i) hqadd
    have hi' : q.1 i + q.2 i = μ i := by
      simpa [m, Finsupp.equivFunOnFinite] using hi
    have hm : m i = μ i := by simp [m, Finsupp.equivFunOnFinite]
    rw [hm]
    omega
  have hq2 : q.2 ≤ m := by
    intro i
    have hi := congrArg (fun v : Fin n →₀ ℕ => v i) hqadd
    have hi' : q.1 i + q.2 i = μ i := by
      simpa [m, Finsupp.equivFunOnFinite] using hi
    have hm : m i = μ i := by simp [m, Finsupp.equivFunOnFinite]
    rw [hm]
    omega
  rw [hcoeffA q.1 hq1, hcoeffB q.2 hq2]

private theorem inverseSlope_analyticOnNhd_mixedCoefficientProduct
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    {a b : (Fin n → ℕ) → E → ℂ} {μ : Fin n → ℕ}
    (ha : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (a ν) U)
    (hb : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ (b ν) U) :
    AnalyticOnNhd ℂ
      (fun x => mixedCoefficientProduct (fun ν => a ν x) (fun ν => b ν x) μ) U := by
  classical
  let a' : (Fin n → ℕ) → E → ℂ := fun ν x => if ν ≤ μ then a ν x else 0
  let b' : (Fin n → ℕ) → E → ℂ := fun ν x => if ν ≤ μ then b ν x else 0
  have ha' : ∀ ν, AnalyticOnNhd ℂ (a' ν) U := by
    intro ν
    by_cases hν : ν ≤ μ
    · simpa [a', hν] using ha ν hν
    · simpa [a', hν] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hb' : ∀ ν, AnalyticOnNhd ℂ (b' ν) U := by
    intro ν
    by_cases hν : ν ≤ μ
    · simpa [b', hν] using hb ν hν
    · simpa [b', hν] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) U)
  have hEq :
      (fun x => mixedCoefficientProduct (fun ν => a ν x) (fun ν => b ν x) μ) =
        (fun x => mixedCoefficientProduct (fun ν => a' ν x) (fun ν => b' ν x) μ) := by
    funext x
    apply inverseSlope_mixedCoefficientProduct_congr_direct
    · intro ν hν
      simp [a', hν]
    · intro ν hν
      simp [b', hν]
  rw [hEq]
  exact inverseSlope_analyticOnNhd_coeff_mul_finiteFast
    (N := additiveFastDegree μ) a' b' ha' hb'
    (Finsupp.equivFunOnFinite.symm μ)

private theorem fastInputRhs_inverseSlope_analytic (S : MixedSpec)
    (h : S.damped = true) {rv reta : ℝ} (D : ℕ)
    (hreta : reta ≤ S.parameterRadius)
    (U : Set (ℂ × FastEndpointOrdinaryPoint S))
    (hU : U ⊆ Set.univ ×ˢ fastEndpointOrdinaryRoom S rv reta)
    (u : (ℂ × FastEndpointOrdinaryPoint S) → MixedFastIndex S × ℕ → ℂ)
    (hu : ∀ κ j, additiveFastDegree κ ≤ D →
      AnalyticOnNhd ℂ (fun x => u x (κ, j)) U)
    (μ : MixedFastIndex S) (hμ : additiveFastDegree μ ≤ D) (m : ℕ) :
    AnalyticOnNhd ℂ
      (fun x => fastInputRhs S x.2.2 (fun κ j => u x (κ, j)) μ m) U := by
  classical
  let p := jointIndex S μ m
  let a : (Fin (S.left.count + S.right.count + 1) → ℕ) →
      (ℂ × FastEndpointOrdinaryPoint S) → ℂ := fun ν x =>
    fastTaylor S x.2.2 (jointFront S ν) (jointLast S ν)
  let b : (Fin (S.left.count + S.right.count + 1) → ℕ) →
      (ℂ × FastEndpointOrdinaryPoint S) → ℂ := fun ν x =>
    ((jointLast S ν : ℂ) + 1) * u x (jointFront S ν, jointLast S ν + 1)
  have hfront (ν : Fin (S.left.count + S.right.count + 1) → ℕ) (hν : ν ≤ p) :
      jointFront S ν ≤ μ := by
    intro i
    have hi := hν (Fin.castAdd 1 i)
    dsimp [jointFront, p, jointIndex] at hi ⊢
    rw [Fin.append_left] at hi
    exact hi
  have hdegree (ν : Fin (S.left.count + S.right.count + 1) → ℕ) (hν : ν ≤ p) :
      additiveFastDegree (jointFront S ν) ≤ D := by
    apply le_trans ?_ hμ
    unfold additiveFastDegree
    exact Finset.sum_le_sum (fun i _ => hfront ν hν i)
  have ha : ∀ ν, ν ≤ p → AnalyticOnNhd ℂ (a ν) U := by
    intro ν hν
    exact inverseSlopeFastTaylor_analytic S h hreta U hU
      (jointFront S ν) (jointLast S ν)
  have hb : ∀ ν, ν ≤ p → AnalyticOnNhd ℂ (b ν) U := by
    intro ν hν
    have hbase := hu (jointFront S ν) (jointLast S ν + 1) (hdegree ν hν)
    have hconst : AnalyticOnNhd ℂ
        (fun _ : ℂ × FastEndpointOrdinaryPoint S => ((jointLast S ν : ℂ) + 1)) U :=
      analyticOnNhd_const
    simpa [b] using hconst.mul hbase
  have hprod : AnalyticOnNhd ℂ
      (fun x => mixedCoefficientProduct (fun ν => a ν x) (fun ν => b ν x) p) U :=
    inverseSlope_analyticOnNhd_mixedCoefficientProduct ha hb
  have hfirst : AnalyticOnNhd ℂ
      (fun x : ℂ × FastEndpointOrdinaryPoint S =>
        -(((m : ℂ) + 1) * fastTaylor S x.2.2 μ (m + 1))) U := by
    have hconst : AnalyticOnNhd ℂ
        (fun _ : ℂ × FastEndpointOrdinaryPoint S => ((m : ℂ) + 1)) U :=
      analyticOnNhd_const
    exact (hconst.mul (inverseSlopeFastTaylor_analytic S h hreta U hU μ (m + 1))).neg
  have hresult := hfirst.sub hprod
  convert hresult using 1 <;> ext x <;> simp [fastInputRhs, a, b, p]

private theorem inverseSlopeFastInputDen_ne (S : MixedSpec) {D : ℕ} {c : ℝ}
    (hc : 0 < c) (hcΛ : 2 * c * (fastImbalanceSize S : ℝ) ≤ 1)
    (μ : MixedFastIndex S) (hμ : additiveFastDegree μ ≤ D)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)))
    (m : ℕ) (hm : 1 ≤ m) :
    (mixedChartImbalance S μ : ℂ) * z - (m : ℂ) ≠ 0 := by
  have hdegree : (additiveFastDegree μ : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hμ
  have hΔ : ‖(mixedChartImbalance S μ : ℂ)‖ ≤
      (fastImbalanceSize S : ℝ) * (D : ℝ) := by
    calc
      _ ≤ (fastImbalanceSize S : ℝ) * (additiveFastDegree μ : ℝ) :=
        norm_mixedChartImbalance_le_fastImbalanceSize_degree S μ
      _ ≤ _ := mul_le_mul_of_nonneg_left hdegree (by positivity)
  have hznorm : ‖z‖ < c / ((D : ℝ) + 1) := by
    simpa using Metric.mem_ball.mp hz
  have hden : 0 < (D : ℝ) + 1 := by positivity
  have hfrac : (D : ℝ) / ((D : ℝ) + 1) ≤ 1 := by
    apply (div_le_one₀ hden).2
    linarith
  have hcΛ' : c * (fastImbalanceSize S : ℝ) ≤ 1 / 2 := by
    nlinarith [hcΛ]
  have hsmall : ‖(mixedChartImbalance S μ : ℂ) * z‖ ≤ 1 / 2 := by
    calc
      _ = ‖(mixedChartImbalance S μ : ℂ)‖ * ‖z‖ := norm_mul _ _
      _ ≤ ((fastImbalanceSize S : ℝ) * (D : ℝ)) *
          (c / ((D : ℝ) + 1)) := by
        apply mul_le_mul
        · exact hΔ
        · exact hznorm.le
        · exact norm_nonneg _
        · positivity
      _ = (c * (fastImbalanceSize S : ℝ)) *
          ((D : ℝ) / ((D : ℝ) + 1)) := by
        field_simp [ne_of_gt hden]
        <;> ring
      _ ≤ (c * (fastImbalanceSize S : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ ≤ 1 / 2 := by simpa using hcΛ'
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have htri : ‖(m : ℂ)‖ ≤
      ‖(m : ℂ) - (mixedChartImbalance S μ : ℂ) * z‖ +
        ‖(mixedChartImbalance S μ : ℂ) * z‖ := by
    calc
      ‖(m : ℂ)‖ = ‖((m : ℂ) - (mixedChartImbalance S μ : ℂ) * z) +
          (mixedChartImbalance S μ : ℂ) * z‖ := by congr 1 <;> ring
      _ ≤ _ := norm_add_le _ _
  have hnormrev :
      ‖(mixedChartImbalance S μ : ℂ) * z - (m : ℂ)‖ =
        ‖(m : ℂ) - (mixedChartImbalance S μ : ℂ) * z‖ := by
    have hneg : (mixedChartImbalance S μ : ℂ) * z - (m : ℂ) =
        -((m : ℂ) - (mixedChartImbalance S μ : ℂ) * z) := by ring
    rw [hneg, norm_neg]
  have hpos : 0 < ‖(mixedChartImbalance S μ : ℂ) * z - (m : ℂ)‖ := by
    have hnormm : ‖(m : ℂ)‖ = (m : ℝ) := by simp
    rw [hnormrev]
    nlinarith [htri, hsmall]
  exact norm_pos_iff.mp hpos

private theorem inverseSlopeFastInputIter_analytic (S : MixedSpec) (h : S.damped = true)
    {rv reta c : ℝ} (hreta : reta ≤ S.parameterRadius) (hc : 0 < c)
    (hcΛ : 2 * c * (fastImbalanceSize S : ℝ) ≤ 1) (D : ℕ)
    (U : Set (ℂ × FastEndpointOrdinaryPoint S))
    (hU : U ⊆ Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)) ×ˢ
      fastEndpointOrdinaryRoom S rv reta) :
    ∀ n (p : MixedFastIndex S × ℕ),
      additiveFastDegree p.1 ≤ D →
      AnalyticOnNhd ℂ (fun x => inverseSlopeFastInputIter S n x p) U := by
  have hUroom : U ⊆ Set.univ ×ˢ fastEndpointOrdinaryRoom S rv reta := by
    intro x hx
    exact ⟨Set.mem_univ _, (hU hx).2⟩
  intro n
  induction n with
  | zero =>
      intro p hp
      simpa [inverseSlopeFastInputIter] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ
          (fun _ : ℂ × FastEndpointOrdinaryPoint S => (0 : ℂ)) U)
  | succ n ih =>
      intro p hp
      by_cases hg : p.1 = 0 ∨ (p.2 = 0 ∧ mixedChartImbalance S p.1 = 0)
      · simpa [inverseSlopeFastInputIter, inverseSlopeFastInputStep, hg] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : ℂ × FastEndpointOrdinaryPoint S => (0 : ℂ)) U)
      · have hrow : p.1 ≠ 0 := by
          intro he
          exact hg (Or.inl he)
        have hu : ∀ κ j, additiveFastDegree κ ≤ D →
            AnalyticOnNhd ℂ
              (fun x => inverseSlopeFastInputIter S n x (κ, j)) U := by
          intro κ j hκ
          exact ih (κ, j) hκ
        have hrhs := fastInputRhs_inverseSlope_analytic S h D hreta U hUroom
          (fun x q => inverseSlopeFastInputIter S n x q) hu p.1 hp p.2
        by_cases hm : p.2 = 0
        · have himb : mixedChartImbalance S p.1 ≠ 0 := by
            intro he
            exact hg (Or.inr ⟨hm, he⟩)
          have hΔ : (mixedChartImbalance S p.1 : ℂ) ≠ 0 := by exact_mod_cast himb
          have hden : AnalyticOnNhd ℂ
              (fun _ : ℂ × FastEndpointOrdinaryPoint S =>
                (mixedChartImbalance S p.1 : ℂ)) U := analyticOnNhd_const
          simpa [inverseSlopeFastInputIter, inverseSlopeFastInputStep, hrow, himb, hm] using
            hrhs.div hden (by intro x hx; exact hΔ)
        · have hmpos : 1 ≤ p.2 := Nat.one_le_iff_ne_zero.mpr hm
          have hfst : AnalyticOnNhd ℂ
              (fun x : ℂ × FastEndpointOrdinaryPoint S => x.1) U := by
            simpa only [ContinuousLinearMap.coe_fst'] using
              (ContinuousLinearMap.fst ℂ ℂ (FastEndpointOrdinaryPoint S)).analyticOnNhd U
          have hden : AnalyticOnNhd ℂ
              (fun x : ℂ × FastEndpointOrdinaryPoint S =>
                (mixedChartImbalance S p.1 : ℂ) * x.1 - (p.2 : ℂ)) U := by
            have hmul := (analyticOnNhd_const : AnalyticOnNhd ℂ
              (fun _ : ℂ × FastEndpointOrdinaryPoint S =>
                (mixedChartImbalance S p.1 : ℂ)) U).mul hfst
            exact hmul.sub (analyticOnNhd_const : AnalyticOnNhd ℂ
              (fun _ : ℂ × FastEndpointOrdinaryPoint S => (p.2 : ℂ)) U)
          have hden_ne (x : ℂ × FastEndpointOrdinaryPoint S) (hx : x ∈ U) :
              (mixedChartImbalance S p.1 : ℂ) * x.1 - (p.2 : ℂ) ≠ 0 := by
            exact inverseSlopeFastInputDen_ne S hc hcΛ p.1 hp (z := x.1)
              (hU hx).1 p.2 hmpos
          have hfactor : AnalyticOnNhd ℂ
              (fun x : ℂ × FastEndpointOrdinaryPoint S =>
                x.1 / ((mixedChartImbalance S p.1 : ℂ) * x.1 - (p.2 : ℂ))) U :=
            hfst.div hden hden_ne
          simpa [inverseSlopeFastInputIter, inverseSlopeFastInputStep, hrow, hm] using
            hfactor.mul hrhs

private theorem inverseSlopeFastInputStep_eq (S : MixedSpec)
    {z : ℂ} (hz : z ≠ 0) (y : FastEndpointOrdinaryPoint S)
    (u : MixedFastIndex S × ℕ → ℂ) (p : MixedFastIndex S × ℕ) :
    inverseSlopeFastInputStep S (z, y) u p =
      fastInputStep S z⁻¹ y.2 u p := by
  classical
  by_cases hg : p.1 = 0 ∨ (p.2 = 0 ∧ mixedChartImbalance S p.1 = 0)
  · simp [inverseSlopeFastInputStep, fastInputStep, hg]
  · by_cases hm : p.2 = 0
    · have himb : mixedChartImbalance S p.1 ≠ 0 := by
        intro he
        exact hg (Or.inr ⟨hm, he⟩)
      have hrow : p.1 ≠ 0 := by intro he; exact hg (Or.inl he)
      simp [inverseSlopeFastInputStep, fastInputStep, hrow, hm, himb]
    · have hfactor :
          (mixedChartImbalance S p.1 : ℂ) * z - (p.2 : ℂ) =
            ((mixedChartImbalance S p.1 : ℂ) - (p.2 : ℂ) * z⁻¹) * z := by
        field_simp [hz]
        <;> ring
      have hratio : z /
          ((mixedChartImbalance S p.1 : ℂ) * z - (p.2 : ℂ)) =
            ((mixedChartImbalance S p.1 : ℂ) - (p.2 : ℂ) * z⁻¹)⁻¹ := by
        rw [hfactor]
        by_cases hden : (mixedChartImbalance S p.1 : ℂ) - (p.2 : ℂ) * z⁻¹ = 0
        · simp [hden, hz]
        · field_simp [hz, hden]
          <;> ring
      simp only [inverseSlopeFastInputStep, fastInputStep, if_neg hg, if_neg hm]
      calc
        z / ((mixedChartImbalance S p.1 : ℂ) * z - (p.2 : ℂ)) *
            fastInputRhs S y.2 (fun μ m => u (μ, m)) p.1 p.2 =
            ((mixedChartImbalance S p.1 : ℂ) - (p.2 : ℂ) * z⁻¹)⁻¹ *
              fastInputRhs S y.2 (fun μ m => u (μ, m)) p.1 p.2 := by rw [hratio]
        _ = fastInputRhs S y.2 (fun μ m => u (μ, m)) p.1 p.2 /
              ((mixedChartImbalance S p.1 : ℂ) - (p.2 : ℂ) * z⁻¹) := by
          rw [div_eq_mul_inv]
          ring

private theorem inverseSlopeFastInputIter_eq_iterate (S : MixedSpec)
    {z : ℂ} (hz : z ≠ 0) (y : FastEndpointOrdinaryPoint S) :
    ∀ n, inverseSlopeFastInputIter S n (z, y) =
      (fastInputStep S z⁻¹ y.2)^[n] 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      funext p
      simp only [inverseSlopeFastInputIter, Function.iterate_succ_apply']
      calc
        inverseSlopeFastInputStep S (z, y) (inverseSlopeFastInputIter S n (z, y)) p =
            fastInputStep S z⁻¹ y.2 (inverseSlopeFastInputIter S n (z, y)) p :=
          inverseSlopeFastInputStep_eq S hz y _ _
        _ = fastInputStep S z⁻¹ y.2 ((fastInputStep S z⁻¹ y.2)^[n] 0) p := by rw [ih]

private theorem inverseSlopeFastInputIter_eq_coeff (S : MixedSpec)
    {z : ℂ} (hz : z ≠ 0) (y : FastEndpointOrdinaryPoint S)
    (μ : MixedFastIndex S) (m : ℕ) :
    inverseSlopeFastInputIter S (additiveFastDegree μ + 1) (z, y) (μ, m) =
      fastInputCoeff S z⁻¹ y.2 μ m := by
  rw [inverseSlopeFastInputIter_eq_iterate S hz y]
  rfl

theorem fastInputCoeff_inverseSlope_germ (S : MixedSpec) (h : S.damped = true) {rv reta c : ℝ}
    (hreta : reta ≤ S.parameterRadius) (hc : 0 < c) (hcΛ : 2 * c * (fastImbalanceSize S : ℝ) ≤ 1)
    (μ : MixedFastIndex S) (m : ℕ) :
    ∃ g : ℂ × FastEndpointOrdinaryPoint S → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) ×ˢ
        fastEndpointOrdinaryRoom S rv reta) ∧
      ∀ z y, z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) → z ≠ 0 →
        y ∈ fastEndpointOrdinaryRoom S rv reta → g (z, y) = fastInputCoeff S z⁻¹ y.2 μ m := by
  let D : ℕ := additiveFastDegree μ
  let U : Set (ℂ × FastEndpointOrdinaryPoint S) :=
    Metric.ball (0 : ℂ) (c / ((D : ℝ) + 1)) ×ˢ fastEndpointOrdinaryRoom S rv reta
  let g : ℂ × FastEndpointOrdinaryPoint S → ℂ :=
    fun x => inverseSlopeFastInputIter S (D + 1) x (μ, m)
  refine ⟨g, ?_, ?_⟩
  · have h := inverseSlopeFastInputIter_analytic S h hreta hc hcΛ D U
        (by intro x hx; exact hx) (D + 1) (μ, m) (by simp [D])
    simpa [g, U, D] using h
  · intro z y hz hzne hy
    change inverseSlopeFastInputIter S (D + 1) (z, y) (μ, m) = _
    exact inverseSlopeFastInputIter_eq_coeff S hzne y μ m

end Hilbert16.MixedLayers

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.Pending.FastInputInverseSlopeGerm
import Hilbert16.MixedLayers.Pending.FieldTaylorAnalytic
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter MvPolynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

private theorem finiteFastPolynomial_coeff_beta {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℂ) (m : Fin n →₀ ℕ) :
    (finiteFastPolynomial N c).coeff m = if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let T : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ T, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · rw [if_pos hN]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hN
    have hexp : e μm = m := by
      ext i
      simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, μm] using hi
    rw [Finset.sum_eq_single μm]
    · simp [hexp, μm]
    · intro μ hμ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · rw [if_neg hN]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by
      simpa [T] using hμ
    have hnot : e μ ≠ m := by
      intro he
      have hcoord (i : Fin n) : (μ i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (μ i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hμN
      exact hN hμN
    simp [hnot]

private theorem analyticOnNhd_coeff_finiteFastPolynomial_beta {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E} (N : ℕ)
    (c : (Fin n → ℕ) → E → ℂ) (hc : ∀ ν, AnalyticOnNhd ℂ (c ν) V)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => c ν x)).coeff m) V := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ μ ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun μ => (∑ i, (μ i).val) ≤ N),
        fun x => if Finsupp.equivFunOnFinite.symm (fun i => (μ i).val) = m
          then c (fun i => (μ i).val) x else 0) V := by
    apply Finset.analyticOnNhd_sum
    intro μ hμ
    by_cases hμm : Finsupp.equivFunOnFinite.symm (fun i => (μ i).val) = m
    · simpa [hμm] using hc (fun i => (μ i).val)
    · simpa [hμm] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) V)
  simpa only [finiteFastPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    ← Finset.sum_fn] using hsum

private theorem analyticOnNhd_coeff_mul_finiteFast_beta {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E} (N : ℕ)
    (a b : (Fin n → ℕ) → E → ℂ)
    (ha : ∀ ν, AnalyticOnNhd ℂ (a ν) V) (hb : ∀ ν, AnalyticOnNhd ℂ (b ν) V)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => a ν x) *
      finiteFastPolynomial N (fun ν => b ν x)).coeff m) V := by
  classical
  have ha' : ∀ k : Fin n →₀ ℕ,
      AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => a ν x)).coeff k) V := by
    intro k
    exact analyticOnNhd_coeff_finiteFastPolynomial_beta N (fun ν => a ν) (fun ν => ha ν) k
  have hb' : ∀ k : Fin n →₀ ℕ,
      AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => b ν x)).coeff k) V := by
    intro k
    exact analyticOnNhd_coeff_finiteFastPolynomial_beta N (fun ν => b ν) (fun ν => hb ν) k
  have hsum : AnalyticOnNhd ℂ
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        fun x => (finiteFastPolynomial N (fun ν => a ν x)).coeff p.1 *
          (finiteFastPolynomial N (fun ν => b ν x)).coeff p.2) V := by
    apply Finset.analyticOnNhd_sum
    intro p hp
    exact (ha' p.1).mul (hb' p.2)
  simpa only [← Finset.sum_fn, MvPolynomial.coeff_mul] using hsum

private theorem mixedCoefficientProduct_congr_beta {n : ℕ}
    {a a' b b' : (Fin n → ℕ) → ℂ} {μ : Fin n → ℕ}
    (ha : ∀ ν, ν ≤ μ → a ν = a' ν) (hb : ∀ ν, ν ≤ μ → b ν = b' ν) :
    mixedCoefficientProduct a b μ = mixedCoefficientProduct a' b' μ := by
  classical
  unfold mixedCoefficientProduct
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro pq hpq
  rcases pq with ⟨p, q⟩
  have hpq' : p + q = Finsupp.equivFunOnFinite.symm μ :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
  have hp : p ≤ Finsupp.equivFunOnFinite.symm μ := by
    rw [← hpq']
    exact le_add_right le_rfl
  have hq : q ≤ Finsupp.equivFunOnFinite.symm μ := by
    rw [← hpq']
    exact le_add_left le_rfl
  have hpcoord : ∀ i, p i ≤ μ i := by
    intro i
    simpa using hp i
  have hqcoord : ∀ i, q i ≤ μ i := by
    intro i
    simpa using hq i
  have hpdeg : (∑ i : Fin n, p i) ≤ additiveFastDegree μ := by
    calc
      (∑ i : Fin n, p i) ≤ ∑ i : Fin n, (Finsupp.equivFunOnFinite.symm μ) i :=
        Finset.sum_le_sum fun i _ => hp i
      _ = additiveFastDegree μ := by simp [additiveFastDegree]
  have hqdeg : (∑ i : Fin n, q i) ≤ additiveFastDegree μ := by
    calc
      (∑ i : Fin n, q i) ≤ ∑ i : Fin n, (Finsupp.equivFunOnFinite.symm μ) i :=
        Finset.sum_le_sum fun i _ => hq i
      _ = additiveFastDegree μ := by simp [additiveFastDegree]
  simp only [finiteFastPolynomial_coeff_beta]
  simp only [if_pos hpdeg, if_pos hqdeg]
  rw [ha (fun i => p i) hpcoord, hb (fun i => q i) hqcoord]

private theorem analyticOnNhd_mixedCoefficientProduct_beta {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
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
    apply mixedCoefficientProduct_congr_beta
    · intro ν hν
      simp [a', hν]
    · intro ν hν
      simp [b', hν]
  rw [hEq]
  exact analyticOnNhd_coeff_mul_finiteFast_beta
    (N := additiveFastDegree μ) a' b' ha' hb' (Finsupp.equivFunOnFinite.symm μ)

/-- Each fixed balanced detuning coefficient, read in the inverse slope, extends analytically across
zero jointly with the field parameters, on a disk of radius proportional to the reciprocal of its fast
degree. Source: `08-mixed.tex:836–877,1073–1137`. -/
theorem fastBeta_inverseSlope_germ (S : MixedSpec) (h : S.damped = true) {rv reta c : ℝ}
    (hreta : reta ≤ S.parameterRadius) (hc : 0 < c) (hcΛ : 2 * c * (fastImbalanceSize S : ℝ) ≤ 1)
    (μ : MixedFastIndex S) :
    ∃ g : ℂ × FastEndpointOrdinaryPoint S → ℂ,
      AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) ×ˢ
        fastEndpointOrdinaryRoom S rv reta) ∧
      ∀ z y, z ∈ Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) → z ≠ 0 →
        y ∈ fastEndpointOrdinaryRoom S rv reta → g (z, y) = fastBeta S μ (z⁻¹, 0, y.2) := by
  by_cases hguard : μ ≠ 0 ∧ mixedChartImbalance S μ = 0
  · rcases hguard with ⟨hμ, hbal⟩
    let U : Set (ℂ × FastEndpointOrdinaryPoint S) :=
      Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) ×ˢ
        fastEndpointOrdinaryRoom S rv reta
    have hproj : AnalyticOnNhd ℂ (fun p : ℂ × FastEndpointOrdinaryPoint S => p.2.2) U := by
      have houter : AnalyticOnNhd ℂ (fun p : ℂ × FastEndpointOrdinaryPoint S => p.2) U :=
        analyticOnNhd_snd
      have hinner : AnalyticOnNhd ℂ
          (fun y : ℂ × ComplexSpace S.ordinaryDimension => y.2) Set.univ := analyticOnNhd_snd
      exact hinner.comp houter (Set.mapsTo_univ _ _)
    have hprojMap : Set.MapsTo (fun p : ℂ × FastEndpointOrdinaryPoint S => p.2.2) U
        {η | ‖η - complexify S.parameterCenter‖ < S.parameterRadius} := by
      intro p hp
      exact lt_of_lt_of_le hp.2.2 hreta
    have htaylor (κ : MixedFastIndex S) (j : ℕ) :
        AnalyticOnNhd ℂ (fun p : ℂ × FastEndpointOrdinaryPoint S =>
          fastTaylor S p.2.2 κ j) U := by
      by_cases hκ : κ = 0
      · subst κ
        simpa [fastTaylor, fastField, iteratedDeriv_const_zero] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : ℂ × FastEndpointOrdinaryPoint S => (0 : ℂ)) U)
      · have hderiv : AnalyticOnNhd ℂ
            (fun p : ℂ × FastEndpointOrdinaryPoint S =>
              iteratedDeriv j (mixedChartField S p.2.2 κ) 0) U := by
          exact (mixedChartField_taylor_analytic S h κ j).comp hproj hprojMap
        simpa [fastTaylor, fastField, hκ] using hderiv.div_const

    have hinput : ∀ ν : Fin (S.left.count + S.right.count + 1) → ℕ,
        ∃ q : ℂ × FastEndpointOrdinaryPoint S → ℂ,
          AnalyticOnNhd ℂ q
            (Metric.ball (0 : ℂ) (c / ((additiveFastDegree (jointFront S ν) : ℝ) + 1)) ×ˢ
              fastEndpointOrdinaryRoom S rv reta) ∧
          ∀ z y, z ∈ Metric.ball (0 : ℂ)
              (c / ((additiveFastDegree (jointFront S ν) : ℝ) + 1)) → z ≠ 0 →
            y ∈ fastEndpointOrdinaryRoom S rv reta →
              q (z, y) = fastInputCoeff S z⁻¹ y.2 (jointFront S ν) (jointLast S ν + 1) := by
      intro ν
      exact fastInputCoeff_inverseSlope_germ S h hreta hc hcΛ (jointFront S ν) (jointLast S ν + 1)
    choose q hq hqeq using hinput

    have hfront (ν : Fin (S.left.count + S.right.count + 1) → ℕ)
        (hν : ν ≤ jointIndex S μ 0) : jointFront S ν ≤ μ := by
      intro i
      simpa [jointFront, jointIndex] using hν (Fin.castAdd 1 i)
    have hlastIdx : Fin.natAdd (S.left.count + S.right.count) (Fin.last 0) =
        Fin.last (S.left.count + S.right.count) := by
      apply Fin.ext
      rfl
    have hlast (ν : Fin (S.left.count + S.right.count + 1) → ℕ)
        (hν : ν ≤ jointIndex S μ 0) : jointLast S ν = 0 := by
      have hle : jointLast S ν ≤ 0 := by
        simpa [jointLast, jointIndex, ← hlastIdx, Fin.append_right] using
          hν (Fin.last (S.left.count + S.right.count))
      exact Nat.eq_zero_of_le_zero hle
    have hball (ν : Fin (S.left.count + S.right.count + 1) → ℕ)
        (hν : ν ≤ jointIndex S μ 0) :
        Metric.ball (0 : ℂ) (c / ((additiveFastDegree μ : ℝ) + 1)) ⊆
          Metric.ball (0 : ℂ) (c / ((additiveFastDegree (jointFront S ν) : ℝ) + 1)) := by
      apply Metric.ball_subset_ball
      have hdegree : additiveFastDegree (jointFront S ν) ≤ additiveFastDegree μ :=
        Finset.sum_le_sum (fun i _ => hfront ν hν i)
      have hdegree' : (additiveFastDegree (jointFront S ν) : ℝ) ≤ additiveFastDegree μ := by
        exact_mod_cast hdegree
      have hpos : 0 < (additiveFastDegree (jointFront S ν) : ℝ) + 1 := by positivity
      exact div_le_div_of_nonneg_left hc.le hpos (by linarith)

    have hqU (ν : Fin (S.left.count + S.right.count + 1) → ℕ)
        (hν : ν ≤ jointIndex S μ 0) :
        AnalyticOnNhd ℂ (q ν) U := by
      exact (hq ν).mono (Set.prod_mono (hball ν hν) Set.Subset.rfl)
    have hprod : AnalyticOnNhd ℂ
        (fun p : ℂ × FastEndpointOrdinaryPoint S =>
          mixedCoefficientProduct
            (fun ν => fastTaylor S p.2.2 (jointFront S ν) (jointLast S ν))
            (fun ν => ((jointLast S ν : ℂ) + 1) * q ν p)
            (jointIndex S μ 0)) U := by
      apply analyticOnNhd_mixedCoefficientProduct_beta
      · intro ν _
        exact htaylor (jointFront S ν) (jointLast S ν)
      · intro ν hν
        exact (analyticOnNhd_const : AnalyticOnNhd ℂ
          (fun _ : ℂ × FastEndpointOrdinaryPoint S => ((jointLast S ν : ℂ) + 1)) U).mul
            (hqU ν hν)
    let g : ℂ × FastEndpointOrdinaryPoint S → ℂ := fun p =>
      fastTaylor S p.2.2 μ 1 +
        mixedCoefficientProduct
          (fun ν => fastTaylor S p.2.2 (jointFront S ν) (jointLast S ν))
          (fun ν => ((jointLast S ν : ℂ) + 1) * q ν p)
          (jointIndex S μ 0)
    refine ⟨g, ?_, ?_⟩
    · change AnalyticOnNhd ℂ
        ((fun p : ℂ × FastEndpointOrdinaryPoint S => fastTaylor S p.2.2 μ 1) +
          fun p => mixedCoefficientProduct
            (fun ν => fastTaylor S p.2.2 (jointFront S ν) (jointLast S ν))
            (fun ν => ((jointLast S ν : ℂ) + 1) * q ν p)
            (jointIndex S μ 0)) U
      exact (htaylor μ 1).add hprod
    · intro z y hz hz0 hy
      have hproductEq :
          mixedCoefficientProduct
              (fun ν => fastTaylor S y.2 (jointFront S ν) (jointLast S ν))
              (fun ν => ((jointLast S ν : ℂ) + 1) * q ν (z, y))
              (jointIndex S μ 0) =
            mixedCoefficientProduct
              (fun ν => fastTaylor S y.2 (jointFront S ν) (jointLast S ν))
              (fun ν => ((jointLast S ν : ℂ) + 1) *
                fastInputCoeff S z⁻¹ y.2 (jointFront S ν) (jointLast S ν + 1))
              (jointIndex S μ 0) := by
        apply mixedCoefficientProduct_congr_beta
        · intro ν _
          rfl
        · intro ν hν
          have hqval := hqeq ν z y ((hball ν hν) hz) hz0 hy
          simpa [hlast ν hν] using congrArg
            (fun w : ℂ => ((jointLast S ν : ℂ) + 1) * w) hqval
      have hbeta : fastBeta S μ (z⁻¹, 0, y.2) =
          -fastInputRhs S y.2 (fastInputCoeff S z⁻¹ y.2) μ 0 := by
        simp [fastBeta, hμ, hbal]
      rw [hbeta]
      change fastTaylor S y.2 μ 1 +
          mixedCoefficientProduct
            (fun ν => fastTaylor S y.2 (jointFront S ν) (jointLast S ν))
            (fun ν => ((jointLast S ν : ℂ) + 1) * q ν (z, y))
            (jointIndex S μ 0) =
        -fastInputRhs S y.2 (fastInputCoeff S z⁻¹ y.2) μ 0
      rw [hproductEq]
      simp [fastInputRhs]
      ring
  · refine ⟨fun _ => 0, analyticOnNhd_const, ?_⟩
    intro z y hz hz0 hy
    simp [fastBeta, hguard]

end Hilbert16.MixedLayers

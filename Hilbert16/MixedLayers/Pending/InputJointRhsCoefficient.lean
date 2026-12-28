import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastHomologicalDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.JointProductSeries
import Hilbert16.MixedLayers.Pending.ProductCongr
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Pending.TaylorDeriv
import Hilbert16.MixedLayers.Pending.TaylorProduct
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

private theorem inputRhs_cf_coeff_taylorSeries {n : ℕ}
    (F : (Fin n → ℕ) → ℂ → ℂ) (j : ℕ) (κ : Fin n → ℕ) :
    cf (PowerSeries.coeff j (taylorSeries F)) κ =
      iteratedDeriv j (F κ) 0 / (j.factorial : ℂ) := by
  simp [taylorSeries, cf_ser]

private theorem inputRhs_normalized_deriv {f : ℂ → ℂ} (j : ℕ) :
    iteratedDeriv j (deriv f) 0 / (j.factorial : ℂ) =
      ((j : ℂ) + 1) *
        (iteratedDeriv (j + 1) f 0 / ((j + 1).factorial : ℂ)) := by
  rw [iteratedDeriv_succ']
  have hfac : ((j + 1).factorial : ℂ) = (j.factorial : ℂ) * (j + 1) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac]
  have hne : (j.factorial : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos j).ne'
  field_simp [hne]

private theorem inputRhs_iteratedDeriv_neg_deriv_sub {f p : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hp : AnalyticAt ℂ p 0) (j : ℕ) :
    iteratedDeriv j (fun z => -deriv f z - p z) 0 =
      -iteratedDeriv (j + 1) f 0 - iteratedDeriv j p 0 := by
  have hdf : AnalyticAt ℂ (deriv f) 0 := hf.deriv
  have hneg : ContDiffAt ℂ j (fun z : ℂ => -deriv f z) 0 := by
    have hmul : ContDiffAt ℂ j (fun z : ℂ => (-1 : ℂ) * deriv f z) 0 :=
      contDiffAt_const.mul hdf.contDiffAt
    simpa using hmul
  have hsub : ContDiffAt ℂ j p 0 := hp.contDiffAt
  have hfun : (fun z : ℂ => -deriv f z - p z) = (fun z => -deriv f z) - p := rfl
  rw [hfun, iteratedDeriv_sub hneg hsub, iteratedDeriv_fun_neg, ← iteratedDeriv_succ']

private theorem inputRhs_analyticAt_mixedCoefficientProduct {n : ℕ}
    {a b : (Fin n → ℕ) → ℂ → ℂ} {μ : Fin n → ℕ}
    (ha : ∀ ν, ν ≤ μ → AnalyticAt ℂ (a ν) 0)
    (hb : ∀ ν, ν ≤ μ → AnalyticAt ℂ (b ν) 0) :
    AnalyticAt ℂ
      (fun v => mixedCoefficientProduct (fun ν => a ν v) (fun ν => b ν v) μ) 0 := by
  classical
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let I := Finset.HasAntidiagonal.antidiagonal d
  have hfun :
      (fun v => mixedCoefficientProduct (fun ν => a ν v) (fun ν => b ν v) μ) =
        fun v => ∑ p ∈ I,
          a (Finsupp.equivFunOnFinite p.1) v * b (Finsupp.equivFunOnFinite p.2) v := by
    funext v
    rw [mixedCoefficientProduct_eq_cf]
    change MvPowerSeries.coeff d
      (ser (fun ν => a ν v) * ser (fun ν => b ν v)) = _
    rw [MvPowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rfl
  have hsum : AnalyticAt ℂ
      (∑ p ∈ I, fun v =>
        a (Finsupp.equivFunOnFinite p.1) v * b (Finsupp.equivFunOnFinite p.2) v) 0 := by
    apply I.analyticAt_sum
    intro pq hpq
    rcases pq with ⟨p, q⟩
    have hpq' : p + q = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    have hp : p ≤ d := by rw [← hpq']; exact le_add_right le_rfl
    have hq : q ≤ d := by rw [← hpq']; exact le_add_left le_rfl
    have hpcoord : ∀ i, p i ≤ μ i := by
      intro i
      simpa [d, Finsupp.equivFunOnFinite] using hp i
    have hqcoord : ∀ i, q i ≤ μ i := by
      intro i
      simpa [d, Finsupp.equivFunOnFinite] using hq i
    exact (ha (fun i => p i) hpcoord).mul (hb (fun i => q i) hqcoord)
  have hsum_apply :
      (∑ p ∈ I, fun v =>
        a (Finsupp.equivFunOnFinite p.1) v * b (Finsupp.equivFunOnFinite p.2) v) =
        fun v => ∑ p ∈ I,
          a (Finsupp.equivFunOnFinite p.1) v * b (Finsupp.equivFunOnFinite p.2) v := by
    funext v
    simp
  rw [hfun, ← hsum_apply]
  exact hsum

/-- Source: `08-mixed.tex:1–39,836–850,1084–1092`.

Use existing taylorSeries_deriv and taylorSeries_product to convert the state derivative and product into their normalized Cauchy coefficients. The field coefficients are exactly fastTaylor. The input derivative contributes(j+1)*H_(j+1), producing the original fastInputRhs formula at jointIndex μ m via jointProduct_eq_cf. Hypotheses are only for ν<=μ: truncate both fast arrays outside this downset to0, use mixedCoefficientProduct_congr to keep coefficient μ unchanged, and apply the global Taylor-series product theorem to the analytic truncated arrays. No whole-room analytic assumption or canonical-germ identity is used.
Constants: exact original RHS coefficient with its(m+1) and(j+1) factors; finite predecessor hypotheses only. -/
theorem inputJointRhs_stateCoefficient (S : MixedSpec)
    (u : MixedFastIndex S → StateHomologicalPoint S → ℂ) (μ : MixedFastIndex S)
    (y : ℂ × ComplexSpace S.ordinaryDimension)
    (hField : ∀ ν, ν ≤ μ → AnalyticAt ℂ (fastField S y.2 ν) 0)
    (hInput : ∀ ν, ν ≤ μ → AnalyticAt ℂ (fun v => u ν (y.1, v, y.2)) 0) (m : ℕ) :
    stateJointTaylorCoefficient S (inputJointRhs S u μ) m y =
      fastInputRhs S y.2 (fun ν j => stateJointTaylorCoefficient S (u ν) j y) μ m := by
  classical
  let A : MixedFastIndex S → ℂ → ℂ := fun ν v => fastField S y.2 ν v
  let U : MixedFastIndex S → ℂ → ℂ := fun ν v => u ν (y.1, v, y.2)
  let At : MixedFastIndex S → ℂ → ℂ := fun ν v => if ν ≤ μ then A ν v else 0
  let Ut : MixedFastIndex S → ℂ → ℂ := fun ν v => if ν ≤ μ then U ν v else 0
  have hAt : ∀ ν, AnalyticAt ℂ (At ν) 0 := by
    intro ν
    by_cases hν : ν ≤ μ
    · simpa [At, hν, A] using hField ν hν
    · simpa [At, hν] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) 0)
  have hUt : ∀ ν, AnalyticAt ℂ (Ut ν) 0 := by
    intro ν
    by_cases hν : ν ≤ μ
    · simpa [Ut, hν, U] using hInput ν hν
    · simpa [Ut, hν] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) 0)
  have hAtMu : At μ = A μ := by
    funext v
    simp [At]
  have hUtEq (ν : MixedFastIndex S) (hν : ν ≤ μ) : Ut ν = U ν := by
    funext v
    simp [Ut, hν]
  let D : MixedFastIndex S → ℂ → ℂ := fun ν v => deriv (Ut ν) v
  have hD : ∀ ν, AnalyticAt ℂ (D ν) 0 := by
    intro ν
    exact (hUt ν).deriv
  let P : MixedFastIndex S → ℂ → ℂ := fun κ v =>
    mixedCoefficientProduct (fun ν => At ν v) (fun ν => D ν v) κ
  have hP : AnalyticAt ℂ (P μ) 0 := by
    apply inputRhs_analyticAt_mixedCoefficientProduct
    · exact fun ν hν => hAt ν
    · exact fun ν hν => hD ν
  have hProductCongr (v : ℂ) :
      mixedCoefficientProduct (fun ν => A ν v) (fun ν => deriv (U ν) v) μ = P μ v := by
    dsimp [P, D]
    apply mixedCoefficientProduct_congr
    · intro ν hν
      simp [At, hν]
    · intro ν hν
      rw [hUtEq ν hν]
  have hSlice :
      (fun v : ℂ => inputJointRhs S u μ (y.1, v, y.2)) =
        fun v => -deriv (At μ) v - P μ v := by
    funext v
    simp [inputJointRhs, stateJointDerivative, A, U, At, D, P, hProductCongr v]
  let a : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℂ := fun ξ =>
    iteratedDeriv (jointLast S ξ) (At (jointFront S ξ)) 0 /
      ((jointLast S ξ).factorial : ℂ)
  let b : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℂ := fun ξ =>
    ((jointLast S ξ : ℂ) + 1) *
      (iteratedDeriv (jointLast S ξ + 1) (Ut (jointFront S ξ)) 0 /
        ((jointLast S ξ + 1).factorial : ℂ))
  have hFrontAppend (κ : MixedFastIndex S) (j : ℕ) :
      jointFront S (Fin.append κ (fun _ : Fin 1 => j)) = κ := by
    funext i
    exact Fin.append_left κ (fun _ : Fin 1 => j) i
  have hLastAppend (κ : MixedFastIndex S) (j : ℕ) :
      jointLast S (Fin.append κ (fun _ : Fin 1 => j)) = j := by
    have hindex : Fin.last (S.left.count + S.right.count) =
        Fin.natAdd (S.left.count + S.right.count) (0 : Fin 1) := by
      apply Fin.ext
      rfl
    rw [jointLast, hindex, Fin.append_right]
  have hAser : jser a = taylorSeries At := by
    apply PowerSeries.ext
    intro j
    apply MvPowerSeries.ext
    intro d
    simp [jser, a, taylorSeries, hFrontAppend, hLastAppend]
  have hBser : jser b = PowerSeries.derivative (taylorSeries Ut) := by
    apply PowerSeries.ext
    intro j
    apply MvPowerSeries.ext
    intro d
    rw [PowerSeries.coeff_derivative]
    simp only [jser, PowerSeries.coeff_mk, b, hFrontAppend, hLastAppend,
      taylorSeries, PowerSeries.coeff_mk]
    have hcast :
        (↑(j + 1) : FastSeries (S.left.count + S.right.count)) =
          MvPowerSeries.C (↑(j + 1) : ℂ) := by
      exact (map_natCast (MvPowerSeries.C) (j + 1)).symm
    conv_rhs => rw [← Nat.cast_add_one]
    rw [hcast, MvPowerSeries.coeff_mul_C]
    simp only [MvPowerSeries.coeff_apply, ser]
    push_cast
    ring
  have hPanalyticProduct := taylorSeries_product
    (A := At) (B := fun ν v => deriv (Ut ν) v) hAt hD
  rw [taylorSeries_deriv] at hPanalyticProduct
  have hPcoeff := congrArg
    (fun F : StateSeries (S.left.count + S.right.count) =>
      cf (PowerSeries.coeff m F) μ) hPanalyticProduct
  rw [inputRhs_cf_coeff_taylorSeries] at hPcoeff
  rw [← hAser, ← hBser] at hPcoeff
  rw [← jointProduct_eq_cf a b μ m] at hPcoeff
  have hPcoeff' :
      iteratedDeriv m (P μ) 0 / (m.factorial : ℂ) =
        mixedCoefficientProduct a b (jointIndex S μ m) := by
    simpa [jointIndex] using hPcoeff
  have hfront_le (ξ : Fin (S.left.count + S.right.count + 1) → ℕ)
      (hξ : ξ ≤ jointIndex S μ m) : jointFront S ξ ≤ μ := by
    intro i
    have hi := hξ (Fin.castAdd 1 i)
    simpa [jointIndex, jointFront] using hi
  have hjoint :
      mixedCoefficientProduct a b (jointIndex S μ m) =
        mixedCoefficientProduct
          (fun ξ => fastTaylor S y.2 (jointFront S ξ) (jointLast S ξ))
          (fun ξ => ((jointLast S ξ : ℂ) + 1) *
            stateJointTaylorCoefficient S (u (jointFront S ξ)) (jointLast S ξ + 1) y)
          (jointIndex S μ m) := by
    apply mixedCoefficientProduct_congr
    · intro ξ hξ
      have hν := hfront_le ξ hξ
      simp [a, At, A, fastTaylor, hν]
    · intro ξ hξ
      have hν := hfront_le ξ hξ
      have hUeq := hUtEq (jointFront S ξ) hν
      simp [b, hUeq, stateJointTaylorCoefficient, U]
  have hfieldCoeff :
      iteratedDeriv (m + 1) (At μ) 0 / (m.factorial : ℂ) =
        ((m : ℂ) + 1) * fastTaylor S y.2 μ (m + 1) := by
    rw [iteratedDeriv_succ', inputRhs_normalized_deriv, hAtMu]
    rfl
  calc
    stateJointTaylorCoefficient S (inputJointRhs S u μ) m y =
        iteratedDeriv m (fun v : ℂ => -deriv (At μ) v - P μ v) 0 /
          (m.factorial : ℂ) := by
      rw [stateJointTaylorCoefficient, hSlice]
    _ = -(((m : ℂ) + 1) * fastTaylor S y.2 μ (m + 1)) -
          mixedCoefficientProduct a b (jointIndex S μ m) := by
      rw [inputRhs_iteratedDeriv_neg_deriv_sub (hAt μ) hP m, sub_div, neg_div,
        hfieldCoeff, hPcoeff']
    _ = fastInputRhs S y.2
          (fun ν j => stateJointTaylorCoefficient S (u ν) j y) μ m := by
      rw [hjoint]
      rfl

end Hilbert16.MixedLayers

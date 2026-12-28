import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Joint coefficient products are state series products
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem jointAntidiagonal_reindex {n : ℕ}
    (a b : (Fin (n + 1) → ℕ) → ℂ) (μ : Fin n → ℕ) (m : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal
      (Finsupp.equivFunOnFinite.symm (Fin.snoc μ m)),
        a (Fin.snoc (fun i => p.1 (Fin.castSucc i)) (p.1 (Fin.last n))) *
          b (Fin.snoc (fun i => p.2 (Fin.castSucc i)) (p.2 (Fin.last n)))) =
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal m ×ˢ
        Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
          a (Fin.snoc (q.2.1 : Fin n → ℕ) q.1.1) *
            b (Fin.snoc (q.2.2 : Fin n → ℕ) q.1.2)) := by
  classical
  let idx : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.snoc μ m)
  let fastIdx : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let fastPart : (Fin (n + 1) →₀ ℕ) → (Fin n →₀ ℕ) :=
    fun p => Finsupp.equivFunOnFinite.symm (fun i => p (Fin.castSucc i))
  let f : ((Fin (n + 1) →₀ ℕ) × (Fin (n + 1) →₀ ℕ)) →
      ((ℕ × ℕ) × ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))) :=
    fun p => ((p.1 (Fin.last n), p.2 (Fin.last n)), (fastPart p.1, fastPart p.2))
  apply Finset.sum_bij (fun p _ => f p)
  · intro p hp
    have hp' : p.1 + p.2 = idx := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      have h := congrArg (fun z : Fin (n + 1) →₀ ℕ => z (Fin.last n)) hp'
      simpa [idx, Finsupp.add_apply, Finsupp.equivFunOnFinite, Fin.snoc_last] using h
    · apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      apply Finsupp.ext
      intro i
      have h := congrArg (fun z : Fin (n + 1) →₀ ℕ => z (Fin.castSucc i)) hp'
      simpa [f, fastPart, idx, fastIdx, Finsupp.add_apply,
        Finsupp.equivFunOnFinite, Fin.snoc_castSucc] using h
  · intro p hp q hq h
    have hs : (p.1 (Fin.last n), p.2 (Fin.last n)) =
        (q.1 (Fin.last n), q.2 (Fin.last n)) := congrArg Prod.fst h
    have hf : (fastPart p.1, fastPart p.2) = (fastPart q.1, fastPart q.2) :=
        congrArg Prod.snd h
    apply Prod.ext
    · apply Finsupp.ext
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact congrArg Prod.fst hs
      · have hi := congrArg (fun g : Fin n →₀ ℕ => g i) (congrArg Prod.fst hf)
        simpa [fastPart] using hi
    · apply Finsupp.ext
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact congrArg Prod.snd hs
      · have hi := congrArg (fun g : Fin n →₀ ℕ => g i) (congrArg Prod.snd hf)
        simpa [fastPart] using hi
  · intro q hq
    rcases q with ⟨⟨j, k⟩, ⟨u, v⟩⟩
    have hq' := Finset.mem_product.mp hq
    have hjk : j + k = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hq'.1
    have huv : u + v = fastIdx := Finset.HasAntidiagonal.mem_antidiagonal.mp hq'.2
    let p : (Fin (n + 1) →₀ ℕ) × (Fin (n + 1) →₀ ℕ) :=
      (Finsupp.equivFunOnFinite.symm (Fin.snoc (u : Fin n → ℕ) j),
       Finsupp.equivFunOnFinite.symm (Fin.snoc (v : Fin n → ℕ) k))
    refine ⟨p, ?_, ?_⟩
    · apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      apply Finsupp.ext
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [p, idx, Finsupp.add_apply, Finsupp.equivFunOnFinite,
          Fin.snoc_last] using hjk
      · have hi := congrArg (fun g : Fin n →₀ ℕ => g i) huv
        simpa [p, idx, fastIdx, Finsupp.add_apply,
          Finsupp.equivFunOnFinite, Fin.snoc_castSucc] using hi
    · apply Prod.ext
      · exact Prod.ext (by simp [f, p, Finsupp.equivFunOnFinite, Fin.snoc_last])
          (by simp [f, p, Finsupp.equivFunOnFinite, Fin.snoc_last])
      · apply Prod.ext <;> apply Finsupp.ext <;> intro i <;>
          simp [f, fastPart, p, Finsupp.equivFunOnFinite, Fin.snoc_castSucc]
  · intro p hp
    simp [f, fastPart, Finsupp.equivFunOnFinite]

/- Proof sketch. By `mixedCoefficientProduct_eq_cf` (in `n + 1` variables) the left side is a
sum over the antidiagonal of the joint index `(μ, m)`. Split joint indices into fast and state
parts (`Fin.append`, `Fin.castAdd`, `Fin.last`; an antidiagonal pair of `(μ, m)` is a pair of
antidiagonal pairs of `μ` and of `m`), and compare with
`PowerSeries.coeff_mul` (sum over `antidiagonal m`) followed by `MvPowerSeries.coeff_mul`
(sum over `antidiagonal μ`): `Finset.sum_product'`/`Finset.sum_bij` with the bijection
`((κ₁, j), (κ₂, k)) ↦ ((j, k), (κ₁, κ₂))`. -/
private theorem mixedCoefficientProduct_eq_cf_local {k : ℕ}
    (a b : (Fin k → ℕ) → ℂ) (μ : Fin k → ℕ) :
    mixedCoefficientProduct a b μ = cf (ser a * ser b) μ := by
  classical
  let d : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  change (finiteFastPolynomial (additiveFastDegree μ) a *
      finiteFastPolynomial (additiveFastDegree μ) b).coeff d =
    MvPowerSeries.coeff d (ser a * ser b)
  rw [MvPolynomial.coeff_mul, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hsum : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hp₁ : p.1 ≤ d := by rw [← hsum]; exact le_add_right le_rfl
  have hp₂ : p.2 ≤ d := by rw [← hsum]; exact le_add_left le_rfl
  have hdegree₁ : (∑ i : Fin k, p.1 i) ≤ additiveFastDegree μ := by
    calc
      (∑ i : Fin k, p.1 i) ≤ ∑ i : Fin k, d i :=
        Finset.sum_le_sum (fun i _ => hp₁ i)
      _ = additiveFastDegree μ := by simp [d, additiveFastDegree]
  have hdegree₂ : (∑ i : Fin k, p.2 i) ≤ additiveFastDegree μ := by
    calc
      (∑ i : Fin k, p.2 i) ≤ ∑ i : Fin k, d i :=
        Finset.sum_le_sum (fun i _ => hp₂ i)
      _ = additiveFastDegree μ := by simp [d, additiveFastDegree]
  simp only [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
  rw [if_pos hdegree₁, if_pos hdegree₂]
  simp [ser, MvPowerSeries.coeff_apply]

/-- A joint fast/state coefficient product is the coefficient of the state series product. -/
theorem jointProduct_eq_cf {n : ℕ} (a b : (Fin (n + 1) → ℕ) → ℂ) (μ : Fin n → ℕ) (m : ℕ) :
    mixedCoefficientProduct a b (Fin.append μ (fun _ : Fin 1 => m)) =
      cf (PowerSeries.coeff m (jser a * jser b)) μ := by
  classical
  rw [mixedCoefficientProduct_eq_cf_local]
  have hjoint : Fin.append μ (fun _ : Fin 1 => m) = Fin.snoc μ m := by
    simpa using (Fin.append_right_eq_snoc μ (fun _ : Fin 1 => m))
  rw [hjoint]
  calc
    cf (ser a * ser b) (Fin.snoc μ m) =
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal
          (Finsupp.equivFunOnFinite.symm (Fin.snoc μ m)),
            a (Fin.snoc (fun i => p.1 (Fin.castSucc i)) (p.1 (Fin.last n))) *
              b (Fin.snoc (fun i => p.2 (Fin.castSucc i)) (p.2 (Fin.last n)))) := by
        change MvPowerSeries.coeff
          (Finsupp.equivFunOnFinite.symm (Fin.snoc μ m)) (ser a * ser b) = _
        rw [MvPowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have h₁ : Fin.snoc (fun i => p.1 (Fin.castSucc i)) (p.1 (Fin.last n)) =
            Finsupp.equivFunOnFinite p.1 := by
          funext i
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc]
        have h₂ : Fin.snoc (fun i => p.2 (Fin.castSucc i)) (p.2 (Fin.last n)) =
            Finsupp.equivFunOnFinite p.2 := by
          funext i
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc]
        rw [MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
        change a (Finsupp.equivFunOnFinite p.1) * b (Finsupp.equivFunOnFinite p.2) = _
        rw [← h₁, ← h₂]
    _ = (∑ q ∈ Finset.HasAntidiagonal.antidiagonal m ×ˢ
          Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
            a (Fin.snoc (q.2.1 : Fin n → ℕ) q.1.1) *
              b (Fin.snoc (q.2.2 : Fin n → ℕ) q.1.2)) :=
        jointAntidiagonal_reindex a b μ m
    _ = cf (PowerSeries.coeff m (jser a * jser b)) μ := by
        simp only [cf, PowerSeries.coeff_mul, map_sum]
        simp_rw [MvPowerSeries.coeff_mul]
        rw [← Finset.sum_product']
        simp [jser, ser, MvPowerSeries.coeff_apply, Fin.append_right_eq_snoc]

end Hilbert16.MixedLayers

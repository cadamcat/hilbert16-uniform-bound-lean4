import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionCostValues
import Hilbert16.Blueprint.Elimination.MixedConvolution.ConvolutionMultiplicity
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Partial fractions of a product of simple linear factors
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex Hilbert16.Blueprint.Elimination
open scoped BigOperators

private def partialFractionDomain (V : Finset ℂ) (m : ℂ → ℕ) :
    Finset (Σ v : ℂ, ℕ) := V.sigma (fun v => Finset.Icc 1 (m v))

private def partialFractionKernel (s : ℂ) (p : Σ v : ℂ, ℕ) : ℂ :=
  ((s + p.1) ^ p.2)⁻¹

private def partialFractionContribution (x : ℂ) (c : ℂ → ℕ → ℂ)
    (q p : Σ v : ℂ, ℕ) : ℂ :=
  if q.1 = x then
    if p = ⟨x, q.2 + 1⟩ then c q.1 q.2 else 0
  else
    (if p = ⟨x, 1⟩ then c q.1 q.2 * (q.1 - x)⁻¹ ^ q.2 else 0) +
      (if p.1 = q.1 ∧ p.2 ≤ q.2 then
        -(c q.1 q.2 * (q.1 - x)⁻¹ ^ (q.2 - p.2 + 1)) else 0)

private def partialFractionStepCoeff (V : Finset ℂ) (m : ℂ → ℕ) (x : ℂ)
    (c : ℂ → ℕ → ℂ) (p : Σ v : ℂ, ℕ) : ℂ :=
  ∑ q ∈ partialFractionDomain V m, partialFractionContribution x c q p

private theorem sum_range_succ_eq_Icc (n : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ Finset.range n, f (i + 1) = ∑ k ∈ Finset.Icc 1 n, f k := by
  refine Finset.sum_bij' (fun i _ => i + 1) (fun k _ => k - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    simp only [Finset.mem_Icc]
    omega
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    simp only [Finset.mem_range]
    omega
  · intro i hi
    simp
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    omega
  · intro i hi
    rfl

private theorem inverse_two_linear_factors (x v s : ℂ) (hxs : s + x ≠ 0)
    (hvs : s + v ≠ 0) (hxv : x ≠ v) (k : ℕ) :
    (s + x)⁻¹ * ((s + v) ^ k)⁻¹ =
      (v - x)⁻¹ ^ k * (s + x)⁻¹ -
        ∑ i ∈ Finset.range k, (v - x)⁻¹ ^ (k - i) * ((s + v) ^ (i + 1))⁻¹ := by
  have hd : v - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxv)
  induction k with
  | zero => simp
  | succ k ih =>
      have hrec :
          (s + x)⁻¹ * ((s + v) ^ (k + 1))⁻¹ =
            (v - x)⁻¹ * ((s + x)⁻¹ * ((s + v) ^ k)⁻¹ - ((s + v) ^ (k + 1))⁻¹) := by
        field_simp [hxs, hvs, hd]
        <;> ring
      have hsum : (v - x)⁻¹ *
          (∑ i ∈ Finset.range k, (v - x)⁻¹ ^ (k - i) * ((s + v) ^ (i + 1))⁻¹) =
          ∑ i ∈ Finset.range k, (v - x)⁻¹ ^ (k + 1 - i) * ((s + v) ^ (i + 1))⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hik : i < k := Finset.mem_range.mp hi
        have he : k - i + 1 = k + 1 - i := by omega
        calc
          (v - x)⁻¹ * ((v - x)⁻¹ ^ (k - i) * ((s + v) ^ (i + 1))⁻¹) =
              ((v - x)⁻¹ * (v - x)⁻¹ ^ (k - i)) * ((s + v) ^ (i + 1))⁻¹ := by ring
          _ = (v - x)⁻¹ ^ (k - i + 1) * ((s + v) ^ (i + 1))⁻¹ := by rw [← pow_succ']
          _ = (v - x)⁻¹ ^ (k + 1 - i) * ((s + v) ^ (i + 1))⁻¹ := by rw [he]
      rw [hrec, ih, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel_left]
      simp only [mul_sub]
      rw [hsum]
      simp only [pow_succ']
      ring_nf

private theorem partialFraction_step_term (V : Finset ℂ) (m : ℂ → ℕ)
    (c : ℂ → ℕ → ℂ) (x s : ℂ) (q : Σ v : ℂ, ℕ)
    (hq : q ∈ partialFractionDomain V m) (hxs : s + x ≠ 0)
    (hqne : s + q.1 ≠ 0) :
    ∑ p ∈ partialFractionDomain (insert x V) (fun v => m v + if v = x then 1 else 0),
        partialFractionContribution x c q p * partialFractionKernel s p =
      c q.1 q.2 * partialFractionKernel s q * (s + x)⁻¹ := by
  classical
  let D := partialFractionDomain (insert x V) (fun v => m v + if v = x then 1 else 0)
  have hqv : q.1 ∈ V := (Finset.mem_sigma.mp hq).1
  have hqk : q.2 ∈ Finset.Icc 1 (m q.1) := (Finset.mem_sigma.mp hq).2
  have hqlo : 1 ≤ q.2 := (Finset.mem_Icc.mp hqk).1
  have hqhi : q.2 ≤ m q.1 := (Finset.mem_Icc.mp hqk).2
  by_cases hqx : q.1 = x
  · let p₀ : Σ v : ℂ, ℕ := ⟨x, q.2 + 1⟩
    have hqhi' : q.2 ≤ m x := by simpa [hqx] using hqhi
    have hp₀ : p₀ ∈ D := by
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_insert_self x V, ?_⟩
      change q.2 + 1 ∈ Finset.Icc 1 (m x + if x = x then 1 else 0)
      have hxif : (if x = x then 1 else 0) = 1 := by simp
      rw [hxif]
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_succ hqhi'⟩
    simp [D, partialFractionContribution, hqx, p₀, partialFractionKernel, hp₀,
      pow_succ, mul_assoc, mul_comm, mul_left_comm]
  · let p₀ : Σ v : ℂ, ℕ := ⟨x, 1⟩
    have hp₀ : p₀ ∈ D := by
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_insert_self x V, ?_⟩
      change 1 ∈ Finset.Icc 1 (m x + if x = x then 1 else 0)
      have hxif : (if x = x then 1 else 0) = 1 := by simp
      rw [hxif]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hfilter : D.filter (fun p => p.1 = q.1 ∧ p.2 ≤ q.2) =
        ({q.1} : Finset ℂ).sigma (fun _ => Finset.Icc 1 q.2) := by
      ext p
      rcases p with ⟨v, k⟩
      constructor
      · intro hp
        rcases Finset.mem_filter.mp hp with ⟨hpD, hcond⟩
        rcases Finset.mem_sigma.mp hpD with ⟨hvD, hkD⟩
        rcases Finset.mem_Icc.mp hkD with ⟨hk₁, hkD'⟩
        rcases hcond with ⟨hvq, hkq⟩
        change v = q.1 at hvq
        change k ≤ q.2 at hkq
        subst v
        apply Finset.mem_sigma.mpr
        exact ⟨by simp, Finset.mem_Icc.mpr ⟨hk₁, hkq⟩⟩
      · intro hp
        rcases Finset.mem_sigma.mp hp with ⟨hv, hk⟩
        have hvq : v = q.1 := Finset.mem_singleton.mp hv
        subst v
        rcases Finset.mem_Icc.mp hk with ⟨hk₁, hkq⟩
        apply Finset.mem_filter.mpr
        constructor
        · apply Finset.mem_sigma.mpr
          constructor
          · exact Finset.mem_insert_of_mem hqv
          · apply Finset.mem_Icc.mpr
            refine ⟨hk₁, ?_⟩
            simpa [hqx] using hkq.trans hqhi
        · exact ⟨rfl, hkq⟩
    have htail :
        ∑ p ∈ D,
          (if p.1 = q.1 ∧ p.2 ≤ q.2 then
            -(c q.1 q.2 * (q.1 - x)⁻¹ ^ (q.2 - p.2 + 1)) else 0) *
              partialFractionKernel s p =
        ∑ k ∈ Finset.Icc 1 q.2,
          -(c q.1 q.2 * (q.1 - x)⁻¹ ^ (q.2 - k + 1)) *
            ((s + q.1) ^ k)⁻¹ := by
      simp only [ite_mul, zero_mul]
      rw [← Finset.sum_filter, hfilter, Finset.sum_sigma]
      simp [partialFractionKernel]
    have htailRange :
        ∑ k ∈ Finset.Icc 1 q.2,
          -(c q.1 q.2 * (q.1 - x)⁻¹ ^ (q.2 - k + 1)) *
            ((s + q.1) ^ k)⁻¹ =
        -c q.1 q.2 *
          ∑ i ∈ Finset.range q.2,
            (q.1 - x)⁻¹ ^ (q.2 - i) * ((s + q.1) ^ (i + 1))⁻¹ := by
      rw [← sum_range_succ_eq_Icc]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hii : i < q.2 := Finset.mem_range.mp hi
      have he : q.2 - (i + 1) + 1 = q.2 - i := by omega
      simp [he, mul_assoc, mul_left_comm, mul_comm]
    have htwo := inverse_two_linear_factors x q.1 s hxs hqne (Ne.symm hqx) q.2
    have hbase :
        ∑ p ∈ D, (if p = p₀ then c q.1 q.2 * (q.1 - x)⁻¹ ^ q.2 else 0) *
          partialFractionKernel s p =
          c q.1 q.2 * (q.1 - x)⁻¹ ^ q.2 * partialFractionKernel s p₀ := by
      simp [D, p₀, partialFractionDomain, hp₀]
    change (∑ p ∈ D, partialFractionContribution x c q p * partialFractionKernel s p) = _
    simp only [partialFractionContribution, if_neg hqx]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hbase, htail]
    rw [htailRange]
    simp only [partialFractionKernel, p₀, pow_one]
    calc
      c q.1 q.2 * (q.1 - x)⁻¹ ^ q.2 * (s + x)⁻¹ +
          -c q.1 q.2 *
            ∑ i ∈ Finset.range q.2,
              (q.1 - x)⁻¹ ^ (q.2 - i) * ((s + q.1) ^ (i + 1))⁻¹ =
          c q.1 q.2 * ((q.1 - x)⁻¹ ^ q.2 * (s + x)⁻¹ -
            ∑ i ∈ Finset.range q.2,
              (q.1 - x)⁻¹ ^ (q.2 - i) * ((s + q.1) ^ (i + 1))⁻¹) := by ring
      _ = c q.1 q.2 * ((s + x)⁻¹ * ((s + q.1) ^ q.2)⁻¹) := by rw [← htwo]
      _ = c q.1 q.2 * ((s + q.1) ^ q.2)⁻¹ * (s + x)⁻¹ := by ring

private theorem partialFraction_step (V : Finset ℂ) (m : ℂ → ℕ)
    (c : ℂ → ℕ → ℂ) (x : ℂ) (P : ℂ → ℂ)
    (hrep : ∀ s : ℂ, (∀ v ∈ V, s + v ≠ 0) →
      P s = ∑ v ∈ V, ∑ k ∈ Finset.Icc 1 (m v), c v k * ((s + v) ^ k)⁻¹) :
    ∃ c' : ℂ → ℕ → ℂ, ∀ s : ℂ, (∀ v ∈ V, s + v ≠ 0) → s + x ≠ 0 →
      P s * (s + x)⁻¹ =
        ∑ v ∈ insert x V,
          ∑ k ∈ Finset.Icc 1 (m v + if v = x then 1 else 0),
            c' v k * ((s + v) ^ k)⁻¹ := by
  classical
  refine ⟨fun v k => partialFractionStepCoeff V m x c ⟨v, k⟩, ?_⟩
  intro s hs hx
  let D := partialFractionDomain V m
  let D' := partialFractionDomain (insert x V) (fun v => m v + if v = x then 1 else 0)
  have hrep' : P s = ∑ q ∈ D, c q.1 q.2 * partialFractionKernel s q := by
    simpa only [D, partialFractionDomain, Finset.sum_sigma, partialFractionKernel] using hrep s hs
  have hsum :
      (∑ q ∈ D, c q.1 q.2 * partialFractionKernel s q) * (s + x)⁻¹ =
        ∑ p ∈ D', partialFractionStepCoeff V m x c p * partialFractionKernel s p := by
    calc
      (∑ q ∈ D, c q.1 q.2 * partialFractionKernel s q) * (s + x)⁻¹ =
          ∑ q ∈ D, c q.1 q.2 * partialFractionKernel s q * (s + x)⁻¹ := by
        rw [Finset.sum_mul]
      _ = ∑ q ∈ D, ∑ p ∈ D',
            partialFractionContribution x c q p * partialFractionKernel s p := by
        apply Finset.sum_congr rfl
        intro q hq
        exact (partialFraction_step_term V m c x s q hq hx
          (hs q.1 (Finset.mem_sigma.mp hq).1)).symm
      _ = ∑ p ∈ D', ∑ q ∈ D,
            partialFractionContribution x c q p * partialFractionKernel s p := by
        rw [Finset.sum_comm]
      _ = ∑ p ∈ D', partialFractionStepCoeff V m x c p * partialFractionKernel s p := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [partialFractionStepCoeff, ← Finset.sum_mul]
  calc
    P s * (s + x)⁻¹ =
        (∑ q ∈ D, c q.1 q.2 * partialFractionKernel s q) * (s + x)⁻¹ := by
      rw [hrep']
    _ = ∑ p ∈ D', partialFractionStepCoeff V m x c p * partialFractionKernel s p := hsum
    _ = ∑ v ∈ insert x V,
          ∑ k ∈ Finset.Icc 1 (m v + if v = x then 1 else 0),
            partialFractionStepCoeff V m x c ⟨v, k⟩ * ((s + v) ^ k)⁻¹ := by
      symm
      simpa only [partialFractionKernel, D', partialFractionDomain] using
        (Finset.sum_sigma (insert x V)
          (fun v => Finset.Icc 1 (m v + if v = x then 1 else 0))
          (fun p => partialFractionStepCoeff V m x c p * partialFractionKernel s p)).symm

private theorem finset_univ_succ (n : ℕ) :
    (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 ((Finset.univ : Finset (Fin n)).map (Fin.succEmb n)) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [Finset.mem_map]

private theorem convolutionCostValues_finCons (r : ℕ) (x : ℂ)
    (b : Fin (r + 1) → ℂ) :
    convolutionCostValues (Fin.cons x b) = insert x (convolutionCostValues b) := by
  classical
  unfold convolutionCostValues
  rw [finset_univ_succ (r + 1)]
  rw [Finset.image_insert, Fin.cons_zero, Finset.map_eq_image, Finset.image_image]
  simp [Fin.succEmb, Fin.cons_succ]

private theorem convolutionMultiplicity_eq_sum (r : ℕ) (a : Fin (r + 1) → ℂ)
    (v : ℂ) :
    convolutionMultiplicity a v = ∑ j : Fin (r + 1), if a j = v then 1 else 0 := by
  classical
  unfold convolutionMultiplicity
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem convolutionMultiplicity_finCons (r : ℕ) (x : ℂ)
    (b : Fin (r + 1) → ℂ) (v : ℂ) :
    convolutionMultiplicity (Fin.cons x b) v =
      convolutionMultiplicity b v + if v = x then 1 else 0 := by
  rw [convolutionMultiplicity_eq_sum (r + 1) (Fin.cons x b), Fin.sum_univ_succ,
    convolutionMultiplicity_eq_sum r b]
  simp [Fin.cons_zero, Fin.cons_succ, eq_comm, add_comm]

/- Proof sketch. Induction on `r` via `a = Fin.cons a₀ b` (`Fin.prod_univ_succ`). The
values of `Fin.cons a₀ b` are `insert a₀ (values b)`; the multiplicity of `a₀` increases
by one and the others are unchanged. Multiply the representation of `b` by
`(s + a₀)⁻¹`: a term at `v = a₀` raises its power by one; for `v ≠ a₀` use, by induction on
`k`, `(s + a₀)⁻¹ * ((s + v) ^ k)⁻¹ = (v - a₀)⁻¹ * ((s + a₀)⁻¹ * ((s + v) ^ (k-1))⁻¹ -
((s + v) ^ k)⁻¹)`, which only produces `(s + a₀)⁻¹` and powers `≤ k` of `(s + v)⁻¹`.
Collect coefficients with `Finset.sum` over values and `Icc 1 multiplicity` (extend
coefficient functions by `if`). -/
/-- The product of simple linear factors is a finite sum of powers of the
distinct factors, each power at most the multiplicity of its value. -/
theorem exists_partialFractions (r : ℕ) (a : Fin (r + 1) → ℂ) :
    ∃ c : ℂ → ℕ → ℂ, ∀ s : ℂ, (∀ j, s + a j ≠ 0) →
      ∏ j, (s + a j)⁻¹ = ∑ v ∈ convolutionCostValues a,
        ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v), c v k * ((s + v) ^ k)⁻¹ := by
  classical
  induction r with
  | zero =>
      let c : ℂ → ℕ → ℂ := fun v k => if v = a 0 ∧ k = 1 then 1 else 0
      refine ⟨c, ?_⟩
      intro s hs
      simp [c, convolutionCostValues, convolutionMultiplicity, Fin.prod_univ_succ, hs]
  | succ r ih =>
      let x : ℂ := a 0
      let b : Fin (r + 1) → ℂ := fun j => a j.succ
      have ha : a = Fin.cons x b := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp [x, b, Fin.cons_zero]
        · simp [x, b, Fin.cons_succ]
      obtain ⟨c, hc⟩ := ih b
      let V := convolutionCostValues b
      let m := convolutionMultiplicity b
      let P : ℂ → ℂ := fun s => ∏ j : Fin (r + 1), (s + b j)⁻¹
      have hrep : ∀ s : ℂ, (∀ v ∈ V, s + v ≠ 0) →
          P s = ∑ v ∈ V, ∑ k ∈ Finset.Icc 1 (m v), c v k * ((s + v) ^ k)⁻¹ := by
        intro s hs
        apply hc s
        intro j
        apply hs (b j)
        dsimp [V, convolutionCostValues]
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      obtain ⟨c', hc'⟩ := partialFraction_step V m c x P hrep
      refine ⟨c', ?_⟩
      intro s hs
      have hx : s + x ≠ 0 := by simpa [Fin.cons_zero] using hs 0
      have hV : ∀ v ∈ V, s + v ≠ 0 := by
        intro v hv
        have hv' : v ∈ Finset.univ.image b := by
          simpa [V, convolutionCostValues] using hv
        rcases Finset.mem_image.mp hv' with ⟨j, -, hjv⟩
        have hj : s + b j ≠ 0 := by
          simpa [b] using hs j.succ
        simpa [hjv] using hj
      have hstep := hc' s hV hx
      have hzero : a 0 = x := rfl
      have hsucc : ∀ j : Fin (r + 1), a j.succ = b j := by
        intro j
        rfl
      have hvalues : convolutionCostValues a = insert x V := by
        rw [ha, convolutionCostValues_finCons]
      have hcount : ∀ v, convolutionMultiplicity a v =
          m v + if v = x then 1 else 0 := by
        intro v
        rw [ha, convolutionMultiplicity_finCons]
      calc
        (∏ j : Fin (r + 2), (s + a j)⁻¹) = P s * (s + x)⁻¹ := by
          rw [Fin.prod_univ_succ]
          simp only [hzero]
          simp_rw [hsucc]
          dsimp [P]
          ring
        _ = ∑ v ∈ convolutionCostValues a,
              ∑ k ∈ Finset.Icc 1 (convolutionMultiplicity a v),
                c' v k * ((s + v) ^ k)⁻¹ := by
          rw [hvalues]
          simp_rw [hcount]
          simpa only [V, m] using hstep

end Hilbert16.MixedLayers

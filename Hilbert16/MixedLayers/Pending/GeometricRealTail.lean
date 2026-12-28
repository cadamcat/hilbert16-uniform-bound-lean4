import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.OneRateLayers.Pending.TripleRemainder
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

private theorem tsum_geometric_nat_tail {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑' n : ℕ, (if N ≤ n then q ^ n else 0) = q ^ N * (1 - q)⁻¹ := by
  have hgeom : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq0 hq1
  let S : Set ℕ := {n | n ∉ Finset.range N}
  let e := notMemRangeEquiv N
  have hsub : (∑' n : ℕ, (if N ≤ n then q ^ n else 0)) =
      ∑' n : S, q ^ (n : ℕ) := by
    rw [tsum_subtype]
    congr 1
    funext n
    simp [Set.indicator_apply, S, Finset.mem_range]
  have hreindex : (∑' n : S, q ^ (n : ℕ)) = ∑' m : ℕ, q ^ ((e.symm m : S) : ℕ) := by
    symm
    exact e.symm.tsum_eq (fun n : S => q ^ (n : ℕ))
  have hshift : (∑' m : ℕ, q ^ ((e.symm m : S) : ℕ)) = q ^ N * (1 - q)⁻¹ := by
    rw [show (fun m : ℕ => q ^ ((e.symm m : S) : ℕ)) =
        (fun m => q ^ (m + N)) by
          funext m
          simp [e, notMemRangeEquiv]]
    calc
      (∑' m : ℕ, q ^ (m + N)) = ∑' m : ℕ, q ^ N * q ^ m := by
        congr 1
        funext m
        rw [pow_add, mul_comm]
      _ = q ^ N * ∑' m : ℕ, q ^ m := tsum_mul_left
      _ = q ^ N * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
  rw [hsub, hreindex, hshift]

/-- Source: `08-mixed.tex:737–768`.

The strict real cutoff selects natural M>=floor(t)+1. Rewrite the filtered series as the geometric tail, sum it, and use eta^(floor(t)+1)<=exp(log(eta)*t) because log(eta)<0 and t<floor(t)+1.
Constants: exact factor1/(1-eta), real threshold t>=0. -/
theorem geometric_real_tail_bound (eta t : ℝ) (heta : 0 < eta) (heta1 : eta < 1) (ht : 0 ≤ t) :
    Summable (fun M : ℕ => if t < (M : ℝ) then eta ^ M else 0) ∧
    (∑' M : ℕ, if t < (M : ℝ) then eta ^ M else 0) ≤ Real.exp (Real.log eta * t) / (1 - eta) := by
  let N : ℕ := ⌊t⌋₊ + 1
  have htN : t < (N : ℝ) := by
    simpa [N] using Nat.lt_floor_add_one t
  have hfloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  have hcut (M : ℕ) (hM : t < (M : ℝ)) : N ≤ M := by
    by_contra hNM
    have hMN : M < N := Nat.lt_of_not_ge hNM
    have hMN' : (M : ℝ) ≤ (⌊t⌋₊ : ℝ) := by
      dsimp [N] at hMN
      exact_mod_cast (Nat.lt_succ_iff.mp hMN)
    linarith
  have hgeom : Summable (fun M : ℕ => eta ^ M) :=
    summable_geometric_of_lt_one heta.le heta1
  have htail : Summable (fun M : ℕ => if N ≤ M then eta ^ M else 0) := by
    apply Summable.of_nonneg_of_le (fun M => by split_ifs <;> positivity) (fun M => by
      split_ifs with h
      · exact le_rfl
      · exact pow_nonneg heta.le _) hgeom
  have hpoint (M : ℕ) :
      (if t < (M : ℝ) then eta ^ M else 0) ≤ if N ≤ M then eta ^ M else 0 := by
    by_cases hM : t < (M : ℝ)
    · have hNM := hcut M hM
      simp [hM, hNM]
    · simp only [hM, ↓reduceIte]
      split_ifs <;> positivity
  have hsum : Summable (fun M : ℕ => if t < (M : ℝ) then eta ^ M else 0) :=
    Summable.of_nonneg_of_le (fun M => by split_ifs <;> positivity) hpoint htail
  have htailval :
      (∑' M : ℕ, if N ≤ M then eta ^ M else 0) = eta ^ N * (1 - eta)⁻¹ :=
    tsum_geometric_nat_tail heta.le heta1 N
  have hlog : Real.log eta < 0 := Real.log_neg heta (by linarith)
  have hpowexp (n : ℕ) : eta ^ n = Real.exp (Real.log eta * (n : ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          eta ^ (n + 1) = eta ^ n * eta := pow_succ eta n
          _ = Real.exp (Real.log eta * (n : ℝ)) * Real.exp (Real.log eta) := by
            rw [ih, Real.exp_log heta]
          _ = Real.exp (Real.log eta * (n : ℝ) + Real.log eta) := by rw [Real.exp_add]
          _ = Real.exp (Real.log eta * ((n : ℝ) + 1)) := by rw [mul_add, mul_one]
          _ = Real.exp (Real.log eta * ((n + 1 : ℕ) : ℝ)) := by
            apply congrArg Real.exp
            rw [Nat.cast_succ]
  have hpow : eta ^ N ≤ Real.exp (Real.log eta * t) := by
    rw [hpowexp]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left htN.le hlog.le
  have hden : 0 < 1 - eta := by linarith
  refine ⟨hsum, ?_⟩
  calc
    (∑' M : ℕ, if t < (M : ℝ) then eta ^ M else 0) ≤
        ∑' M : ℕ, if N ≤ M then eta ^ M else 0 := hsum.tsum_le_tsum hpoint htail
    _ = eta ^ N * (1 - eta)⁻¹ := htailval
    _ ≤ Real.exp (Real.log eta * t) * (1 - eta)⁻¹ :=
      mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hden.le)
    _ = Real.exp (Real.log eta * t) / (1 - eta) := by rw [div_eq_mul_inv]

end Hilbert16.MixedLayers

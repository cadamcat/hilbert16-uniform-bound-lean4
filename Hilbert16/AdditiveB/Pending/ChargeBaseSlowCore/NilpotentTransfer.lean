import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.TransferDefs
/-! # Transfer of a weight-lowering linear system along a path -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Matrix

/-- Fundamental theorem on `[0, 1]` from a derivative taken within the interval. -/
private lemma nilpotentTransfer_ftc {f f' : ℝ → ℂ}
    (hf' : ContinuousOn f' (Icc (0 : ℝ) 1))
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) 1) s)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..τ, f' s = f τ - f 0 := by
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := fun s hs => (hf s hs).continuousWithinAt
  have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans hτ.2⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 (hf_cont.mono hsub)
    (fun s hs => ?_) ((hf'.mono hsub).intervalIntegrable_of_Icc hτ.1)
  have hs1 : s < 1 := lt_of_lt_of_le hs.2 hτ.2
  exact (hf s ⟨hs.1.le, hs1.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs1)

/-- `∑_j ((NY)_{ij} g) c_j = g (N (Y c))_i`. -/
private lemma nilpotentTransfer_entryDeriv {ι : Type*} [Fintype ι]
    (N Y : Matrix ι ι ℂ) (c : ι → ℂ) (g : ℂ) (i : ι) :
    (∑ j, ((N * Y) i j * g) * c j) = g * (N *ᵥ (Y *ᵥ c)) i := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A solution of a linear system along a path whose matrix strictly lowers a weight is transported by any fundamental matrix that is
holomorphic near the path: `M (1) = Y (γ 1) · Y (γ 0)⁻¹ · M (0)`.
Proof sketch. Put `c := (Y (γ 0))⁻¹ *ᵥ M 0` and `M̃ t := Y (γ t) *ᵥ c`; `M̃ 0 = M 0` (`hY0`, `Matrix.mul_nonsing_inv`). Chain rule
(`HasDerivAt.comp_hasDerivWithinAt` for each entry, `hY` at `γ t ∈ U`): `M̃' t = γ' t • (N (γ t) * Y (γ t)) *ᵥ c = γ' t • N (γ t) *ᵥ M̃ t`; the
derivative is continuous on `[0, 1]` (`hNc`, `hγ'c`, the entries of `Y` are continuous on `U` by `hY`), so `M̃` satisfies the integral
equation of `hM` (fundamental theorem of calculus). The difference `D := M - M̃` satisfies `D τ i = ∫_0^τ γ' t · ∑_j N (γ t) i j · D t j` and
`D 0 = 0`; by strong induction on `wt i` every `D · i` vanishes on `[0, 1]`, since `N (γ t) i j ≠ 0` only for `wt j < wt i` (`hN`). Evaluate
at `1`. -/
theorem nilpotentTransfer_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (wt : ι → ℕ)
    {N : ℂ → Matrix ι ι ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hN : ∀ p ∈ U, ∀ i j, N p i j ≠ 0 → wt j < wt i)
    (hNc : ∀ i j, ContinuousOn (fun p => N p i j) U)
    {γ γ' : ℝ → ℂ} (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U)
    (hγd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Icc 0 1) t)
    (hγ'c : ContinuousOn γ' (Icc 0 1))
    {M : ℝ → ι → ℂ} (hMc : ∀ i, ContinuousOn (fun t => M t i) (Icc 0 1))
    (hM : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i,
      M τ i = M 0 i + ∫ t in (0 : ℝ)..τ, γ' t * (N (γ t) *ᵥ M t) i)
    {Y : ℂ → Matrix ι ι ℂ} (hY : ∀ p ∈ U, ∀ i j, HasDerivAt (fun p => Y p i j) ((N p * Y p) i j) p)
    (hY0 : IsUnit (Y (γ 0)).det) :
    M 1 = Y (γ 1) *ᵥ ((Y (γ 0))⁻¹ *ᵥ M 0) := by
  -- `M̃ t = Y(γ t) c` solves the same integral equation, with `c = Y(γ 0)⁻¹ M 0`.
  let c : ι → ℂ := (Y (γ 0))⁻¹ *ᵥ M 0
  let Mt : ℝ → ι → ℂ := fun t => Y (γ t) *ᵥ c
  let D : ℝ → ι → ℂ := fun t => M t - Mt t
  have hγc : ContinuousOn γ (Icc (0 : ℝ) 1) := fun t ht => (hγd t ht).continuousWithinAt
  have hYc : ∀ i j, ContinuousOn (fun p => Y p i j) U :=
    fun i j p hp => (hY p hp i j).continuousAt.continuousWithinAt
  have hNγc : ∀ i j, ContinuousOn (fun t => N (γ t) i j) (Icc (0 : ℝ) 1) :=
    fun i j => (hNc i j).comp' hγc fun t ht => hγ t ht
  have hYγc : ∀ i j, ContinuousOn (fun t => Y (γ t) i j) (Icc (0 : ℝ) 1) :=
    fun i j => (hYc i j).comp' hγc fun t ht => hγ t ht
  have hMt0 : Mt 0 = M 0 := by
    dsimp only [Mt, c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (Y (γ 0)) hY0, Matrix.one_mulVec]
  have hMtc : ∀ i, ContinuousOn (fun t => Mt t i) (Icc (0 : ℝ) 1) := by
    intro i
    have hsum : ContinuousOn (fun t => ∑ j, Y (γ t) i j * c j) (Icc (0 : ℝ) 1) :=
      continuousOn_finsetSum Finset.univ fun j _ => (hYγc i j).mul_const (c j)
    simpa [Mt, Matrix.mulVec_apply_eq_sum] using hsum
  have hYderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun s => Y (γ s) i j)
        ((N (γ t) * Y (γ t)) i j * γ' t) (Icc (0 : ℝ) 1) t := by
    intro t ht i j
    exact (hY (γ t) (hγ t ht) i j).comp_hasDerivWithinAt t (hγd t ht)
  have hMtd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      HasDerivWithinAt (fun s => Mt s i) (γ' t * (N (γ t) *ᵥ Mt t) i) (Icc (0 : ℝ) 1) t := by
    intro t ht i
    have hsum : HasDerivWithinAt (fun s => ∑ j, Y (γ s) i j * c j)
        (∑ j, ((N (γ t) * Y (γ t)) i j * γ' t) * c j) (Icc (0 : ℝ) 1) t :=
      HasDerivWithinAt.fun_sum fun j _ => (hYderiv t ht i j).mul_const (c j)
    exact (hsum.congr_deriv
      (nilpotentTransfer_entryDeriv (N (γ t)) (Y (γ t)) c (γ' t) i)).congr
      (fun _ _ => rfl) rfl
  have hMt'c : ∀ i, ContinuousOn (fun t => γ' t * (N (γ t) *ᵥ Mt t) i) (Icc (0 : ℝ) 1) := by
    intro i
    refine hγ'c.mul ?_
    have hsum : ContinuousOn (fun t => ∑ j, N (γ t) i j * Mt t j) (Icc (0 : ℝ) 1) :=
      continuousOn_finsetSum Finset.univ fun j _ => (hNγc i j).mul (hMtc j)
    simpa [Matrix.mulVec_apply_eq_sum] using hsum
  have hM'c : ∀ i, ContinuousOn (fun t => γ' t * (N (γ t) *ᵥ M t) i) (Icc (0 : ℝ) 1) := by
    intro i
    refine hγ'c.mul ?_
    have hsum : ContinuousOn (fun t => ∑ j, N (γ t) i j * M t j) (Icc (0 : ℝ) 1) :=
      continuousOn_finsetSum Finset.univ fun j _ => (hNγc i j).mul (hMc j)
    simpa [Matrix.mulVec_apply_eq_sum] using hsum
  have hMt_int : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i,
      Mt τ i = Mt 0 i + ∫ t in (0 : ℝ)..τ, γ' t * (N (γ t) *ᵥ Mt t) i := by
    intro τ hτ i
    have hftc := nilpotentTransfer_ftc (hMt'c i) (fun t ht => hMtd t ht i) hτ
    rw [hftc]
    abel
  have hD_int : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i,
      D τ i = ∫ t in (0 : ℝ)..τ, γ' t * (N (γ t) *ᵥ D t) i := by
    intro τ hτ i
    have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans hτ.2⟩
    have hintM : IntervalIntegrable (fun t => γ' t * (N (γ t) *ᵥ M t) i)
        MeasureTheory.volume 0 τ :=
      ((hM'c i).mono hsub).intervalIntegrable_of_Icc hτ.1
    have hintMt : IntervalIntegrable (fun t => γ' t * (N (γ t) *ᵥ Mt t) i)
        MeasureTheory.volume 0 τ :=
      ((hMt'c i).mono hsub).intervalIntegrable_of_Icc hτ.1
    have hstep₁ : D τ i =
        (M 0 i + ∫ t in (0 : ℝ)..τ, γ' t * (N (γ t) *ᵥ M t) i) -
          (Mt 0 i + ∫ t in (0 : ℝ)..τ, γ' t * (N (γ t) *ᵥ Mt t) i) := by
      rw [show D τ i = M τ i - Mt τ i from rfl, hM τ hτ i, hMt_int τ hτ i]
    rw [congr_fun hMt0 i] at hstep₁
    have hstep₂ : D τ i =
        (∫ t in (0 : ℝ)..τ, γ' t * (N (γ t) *ᵥ M t) i) -
          ∫ t in (0 : ℝ)..τ, γ' t * (N (γ t) *ᵥ Mt t) i := by
      rw [hstep₁]
      abel
    rw [hstep₂, ← intervalIntegral.integral_sub hintM hintMt]
    refine intervalIntegral.integral_congr ?_
    intro s _
    dsimp only
    have hvec : (N (γ s) *ᵥ M s) i - (N (γ s) *ᵥ Mt s) i = (N (γ s) *ᵥ D s) i := by
      rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
    rw [← mul_sub, hvec]
  have hDzero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, D t i = 0 := by
    have hstrong : ∀ n, ∀ i, wt i = n → ∀ t ∈ Icc (0 : ℝ) 1, D t i = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi t ht
        rw [hD_int t ht i]
        refine Eq.trans (intervalIntegral.integral_congr ?_) intervalIntegral.integral_zero
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        -- `N` couples `i` only to strictly lighter indices, already zero.
        dsimp only
        rw [Matrix.mulVec_apply_eq_sum]
        have hsum : (∑ j, N (γ s) i j * D s j) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases h0 : N (γ s) i j = 0
          · rw [h0, zero_mul]
          · have hlt : wt j < wt i := hN (γ s) (hγ s hsI) i j h0
            rw [hi] at hlt
            rw [ih (wt j) hlt j rfl s hsI, mul_zero]
        rw [hsum, mul_zero]
    intro i
    exact hstrong (wt i) i rfl
  ext i
  have hDi : M 1 i - Mt 1 i = 0 := hDzero i 1 ⟨zero_le_one, le_rfl⟩
  rw [sub_eq_zero] at hDi
  simpa [Mt, c] using hDi

end Hilbert16.AdditiveB

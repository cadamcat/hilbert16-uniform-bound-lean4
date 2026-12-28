import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.EulerCauchy
import Hilbert16.AdditiveA.Pending.ForcingBound
import Hilbert16.AdditiveA.Pending.FormalGraphAnalytic
import Hilbert16.AdditiveA.Pending.MajorantSum
import Hilbert16.AdditiveA.Pending.PolyCoeffFacts
import Hilbert16.AdditiveA.Pending.PolyMajorant
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Gevrey bounds of the formal graph

For a fixed order `N` the coefficients `a_k`, `k ≤ N`, are estimated on
polydiscs of profile radius `ρ₀ (1 - k / (2 N))`: each step loses `ρ₀ / (2N)`
in the Cauchy estimate of the Euler operator, the factor `k` of the
recursion is at most `N`, and the forcing is majorized by the composition of
the Cauchy majorant of the field with the majorant of the truncation. After
scaling the `k`-th bound by `(C N) ^ k`, the bounds satisfy a non-singular
majorant inequality independent of `N`, so they are geometric; at `k = N`
this gives `C ^ (N+1) N!` on the half room.
Source: `06-additive.tex:475–560`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Polynomial
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination


theorem formalGraph_zero (S : AdditiveASpec) : formalGraph S 0 = fun _ => 0 := rfl

theorem formalGraphState_fst (S : AdditiveASpec) (k : ℕ) (Y : FormalPoint S) (h : ℂ) :
    (formalGraphState S k).1 Y h = ∑ i ∈ Finset.range (k + 1), formalGraph S i Y * h ^ i := by
  induction k with
  | zero => simp [formalGraphState, formalGraph]
  | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl

theorem formalGraph_succ (S : AdditiveASpec) (k : ℕ) (Y : FormalPoint S) :
    formalGraph S (k + 1) Y = (formalDiagonal S Y)⁻¹ *
      (formalEuler S (formalGraph S k) Y - (k : ℂ) * formalGraph S k Y -
        formalForcing S (formalGraphState S k).1 k Y) := rfl

theorem formalRoom_mono (S : AdditiveASpec) {ρ ρ' η : ℝ} (h : ρ ≤ ρ') :
    formalRoom S ρ η ⊆ formalRoom S ρ' η := fun _ hY => ⟨lt_of_lt_of_le hY.1 h, hY.2⟩

theorem norm_formalDiagonal_inv_le (S : AdditiveASpec) {ρ η : ℝ} (hρ : ρ ≤ 1 / 2)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ η) : ‖(formalDiagonal S Y)⁻¹‖ ≤ 2 := by
  have hZ : ‖Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ < 1 / 2 := by
    have := norm_le_pi_norm (fun i : Fin (S.slow.count + 1) => Y (Fin.castAdd S.ordinaryDimension i))
      (Fin.last S.slow.count)
    linarith [hY.1]
  have h1 : 1 / 2 ≤ ‖1 + Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))))
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have hσ : ‖(S.sign : ℂ)‖ = 1 := by
    rcases S.sign_choice with h | h <;> simp [h]
  rw [formalDiagonal, norm_inv, norm_mul, hσ, one_mul]
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- Scaling the variable of a majorant polynomial scales its coefficients. -/
theorem coeff_pow_scaled_sum (m : ℕ → ℝ) (lam : ℝ) (k j : ℕ) :
    ((∑ i ∈ Finset.range (k + 1), C (lam ^ i * m i) * X ^ i) ^ j).coeff k =
      lam ^ k * ((∑ i ∈ Finset.range (k + 1), C (m i) * X ^ i) ^ j).coeff k := by
  have e : (∑ i ∈ Finset.range (k + 1), C (m i) * X ^ i).comp (C lam * X) =
      ∑ i ∈ Finset.range (k + 1), C (lam ^ i * m i) * X ^ i := by
    rw [← Polynomial.coe_compRingHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coe_compRingHom_apply, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, mul_comm (m i)]
  rw [← e]
  exact poly_coeff_facts.2 _ lam j k

set_option maxHeartbeats 4000000 in
/-- For a fixed order `N`, the formal graph coefficients of order `k ≤ N` are
bounded on the room of profile radius `ρ₀ - k ρ₀ / (2 (N + 1))` by
`(C (N + 1)) ^ k m_k`, with the majorant sequence `m` of the field.
Source: `06-additive.tex:475–560`. -/
theorem formal_graph_scaled (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) :
    ∀ N : ℕ, ∀ k ≤ N,
      ∀ Y ∈ formalRoom S (ρ₀ - k * (ρ₀ / (2 * ((N : ℝ) + 1)))) η₀,
      ‖formalGraph S k Y‖ ≤
        ((4 * profileWeightSum S.slow + 4) / ((S.stateRadius / 2 / 2) /
            (S.stateRadius / 2 / 2 + 2 * S.field.bound)) * ((N : ℝ) + 1)) ^ k *
          gevreyMajorant ((S.stateRadius / 2 / 2) / (S.stateRadius / 2 / 2 + 2 * S.field.bound))
            S.field.bound (S.stateRadius / 2) k := by
  obtain ⟨-, han⟩ := formal_graph_analytic S hρ₀ hρS hρ1 hη₀ hηS
  set B := S.field.bound with hBdef
  set s := S.stateRadius / 2 with hsdef
  set W := profileWeightSum S.slow with hWdef
  have hB : 0 < B := S.field.bound_positive
  have hs : 0 < s := by have := S.stateRadius_positive; positivity
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set ε := (s / 2) / (s / 2 + 2 * B) with hεdef
  have hε0 : 0 < ε := by positivity
  have hεs : ε * (s / 2 + 2 * B) ≤ s / 2 :=
    le_of_eq (div_mul_cancel₀ _ (ne_of_gt (by positivity)))
  set Cg := (4 * W + 4) / ε with hCdef
  have hCε : Cg * ε = 4 * W + 4 := by rw [hCdef]; field_simp
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]; linarith
  have hC1 : 1 ≤ Cg := by
    rw [hCdef, le_div_iff₀ hε0]; nlinarith
  obtain ⟨hmnn, hmsum⟩ := majorant_sum_bound hs hB.le hε0.le hεs
  set mj := gevreyMajorant ε B s with hmjdef
  have hms : ∀ k, mj k ≤ s / 2 := fun k =>
    (Finset.single_le_sum (fun i _ => hmnn i) (Finset.self_mem_range_succ k)).trans (hmsum k)
  have hT0 : ∀ k, 0 ≤ ∑ j ∈ Finset.range (k + 1), B / s ^ j *
      ((∑ i ∈ Finset.range (k + 1), C (mj i) * X ^ i) ^ j).coeff k := by
    intro k
    refine Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) ?_
    refine poly_majorant_facts.2.1 _ (fun n => ?_) j k
    rw [Polynomial.finset_sum_coeff]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · exact hmnn i
    · exact le_rfl
  -- the estimate for a fixed order `N` on shrinking rooms
  have main : ∀ N : ℕ, ∀ k ≤ N,
      ∀ Y ∈ formalRoom S (ρ₀ - k * (ρ₀ / (2 * ((N : ℝ) + 1)))) η₀,
      ‖formalGraph S k Y‖ ≤ (Cg * ((N : ℝ) + 1)) ^ k * mj k := by
    intro N
    set δ := ρ₀ / (2 * ((N : ℝ) + 1)) with hδdef
    have hδ : 0 < δ := by positivity
    have hNδ : ((N : ℝ) + 1) * δ = ρ₀ / 2 := by rw [hδdef]; field_simp
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk Y hY
      cases k with
      | zero => simp [formalGraph_zero, hmjdef, gevreyMajorant]
      | succ k =>
        have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
        have hroom : ∀ i ≤ k + 1, formalRoom S (ρ₀ - ((k + 1 : ℕ) : ℝ) * δ) η₀ ⊆
            formalRoom S (ρ₀ - i * δ) η₀ := fun i hi => formalRoom_mono S (by
              have : (i : ℝ) ≤ k + 1 := by exact_mod_cast hi
              push_cast; nlinarith)
        set Λ := (Cg * ((N : ℝ) + 1)) ^ k with hΛ
        have hΛ0 : 0 ≤ Λ := by positivity
        have hak : ∀ Y' ∈ formalRoom S (ρ₀ - k * δ) η₀, ‖formalGraph S k Y'‖ ≤ Λ * mj k :=
          ih k (by omega) (by omega)
        have hmk := hmnn k
        have hD : ‖formalEuler S (formalGraph S k) Y‖ ≤ 2 * W * ((N : ℝ) + 1) * (Λ * mj k) := by
          have hρk : δ ≤ ρ₀ - k * δ := by nlinarith
          have hY' : Y ∈ formalRoom S (ρ₀ - k * δ - δ) η₀ := by
            have e : ρ₀ - ((k + 1 : ℕ) : ℝ) * δ = ρ₀ - k * δ - δ := by push_cast; ring
            rw [← e]; exact hY
          have h := formal_euler_cauchy S hδ hρk
            ((han k).mono (formalRoom_mono S (by nlinarith))) hak Y hY'
          have h2 : W * (ρ₀ - k * δ) * (Λ * mj k) ≤ W * ρ₀ * (Λ * mj k) := by
            have : 0 ≤ W * (Λ * mj k) := by positivity
            nlinarith [mul_nonneg this (mul_nonneg (Nat.cast_nonneg k) hδ.le)]
          calc _ ≤ W * (ρ₀ - k * δ) * (Λ * mj k) / δ := h
            _ ≤ W * ρ₀ * (Λ * mj k) / δ := div_le_div_of_nonneg_right h2 hδ.le
            _ = 2 * W * ((N : ℝ) + 1) * (Λ * mj k) := by rw [hδdef]; field_simp
        have hG := formal_forcing_bound S (ρ := ρ₀) (η := η₀) hρS hηS k
          (a := fun i => formalGraph S i Y) (M := fun i => (Cg * ((N : ℝ) + 1)) ^ i * mj i) rfl
          (fun i hi => ih i (by omega) (by omega) Y (hroom i (by omega) hY))
          (formalRoom_mono S (by nlinarith) hY)
        have hforce : formalForcing S (formalGraphState S k).1 k Y =
            iteratedDeriv k (fun h => formalField S Y
              (∑ i ∈ Finset.range (k + 1), formalGraph S i Y * h ^ i)) 0 / (k.factorial : ℂ) := by
          unfold formalForcing
          congr 2
          funext h
          rw [formalGraphState_fst]
        set T := ∑ j ∈ Finset.range (k + 1), B / s ^ j *
          ((∑ i ∈ Finset.range (k + 1), C (mj i) * X ^ i) ^ j).coeff k with hTdef
        have hGT : ‖formalForcing S (formalGraphState S k).1 k Y‖ ≤ Λ * T := by
          rw [hforce]
          refine hG.trans (le_of_eq ?_)
          rw [hTdef, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [coeff_pow_scaled_sum mj (Cg * ((N : ℝ) + 1)) k j]
          ring
        have hT := hT0 k
        have hkak : ‖(k : ℂ) * formalGraph S k Y‖ ≤ ((N : ℝ) + 1) * (Λ * mj k) := by
          rw [norm_mul, Complex.norm_natCast]
          have := hak Y (hroom k (by omega) hY)
          have hk' : (k : ℝ) ≤ (N : ℝ) + 1 := by linarith
          exact mul_le_mul hk' this (norm_nonneg _) (by linarith)
        have hdiag := norm_formalDiagonal_inv_le S hρ1 (formalRoom_mono S (by nlinarith) hY)
        have hrec : mj (k + 1) = ε * (mj k + T) := by
          rw [hmjdef, gevreyMajorant, Fin.sum_univ_eq_sum_range
            (fun i => C (gevreyMajorant ε B s i) * X ^ i)]
        rw [formalGraph_succ, norm_mul, hrec]
        have hsum : ‖formalEuler S (formalGraph S k) Y - (k : ℂ) * formalGraph S k Y -
            formalForcing S (formalGraphState S k).1 k Y‖ ≤
            2 * W * ((N : ℝ) + 1) * (Λ * mj k) + ((N : ℝ) + 1) * (Λ * mj k) + Λ * T := by
          calc _ ≤ ‖formalEuler S (formalGraph S k) Y - (k : ℂ) * formalGraph S k Y‖ +
                ‖formalForcing S (formalGraphState S k).1 k Y‖ := norm_sub_le _ _
            _ ≤ ‖formalEuler S (formalGraph S k) Y‖ + ‖(k : ℂ) * formalGraph S k Y‖ +
                ‖formalForcing S (formalGraphState S k).1 k Y‖ := by
                linarith [norm_sub_le (formalEuler S (formalGraph S k) Y)
                  ((k : ℂ) * formalGraph S k Y)]
            _ ≤ _ := by linarith
        have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
        calc _ ≤ 2 * (2 * W * ((N : ℝ) + 1) * (Λ * mj k) + ((N : ℝ) + 1) * (Λ * mj k) + Λ * T) :=
              mul_le_mul hdiag hsum (norm_nonneg _) (by norm_num)
          _ ≤ (Cg * ε) * ((N : ℝ) + 1) * Λ * (mj k + T) := by
              rw [hCε]
              have h1 : 0 ≤ Λ * mj k := by positivity
              have h2 : 0 ≤ Λ * T := by positivity
              have hN0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by linarith
              nlinarith [mul_nonneg hN0 h1, mul_nonneg (mul_nonneg hW hN0) h2,
                mul_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ)) h2, mul_nonneg hN0 h2]
          _ = (Cg * ((N : ℝ) + 1)) ^ (k + 1) * (ε * (mj k + T)) := by rw [hΛ]; ring
  exact main

set_option maxHeartbeats 4000000 in
/-- The formal graph coefficients and their Euler derivatives have Gevrey-1
bounds on the half formal room. Source: `06-additive.tex:475–560`. -/
theorem formal_graph_gevrey (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ∀ Y ∈ formalRoom S (ρ₀ / 2) η₀,
      ‖formalGraph S j Y‖ ≤ K ^ (j + 1) * (j.factorial : ℝ) ∧
      ‖formalEuler S (formalGraph S j) Y‖ ≤ K ^ (j + 2) * ((j + 1).factorial : ℝ) := by
  obtain ⟨-, han⟩ := formal_graph_analytic S hρ₀ hρS hρ1 hη₀ hηS
  set B := S.field.bound with hBdef
  set s := S.stateRadius / 2 with hsdef
  set W := profileWeightSum S.slow with hWdef
  have hB : 0 < B := S.field.bound_positive
  have hs : 0 < s := by have := S.stateRadius_positive; positivity
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set ε := (s / 2) / (s / 2 + 2 * B) with hεdef
  have hε0 : 0 < ε := by positivity
  have hεs : ε * (s / 2 + 2 * B) ≤ s / 2 :=
    le_of_eq (div_mul_cancel₀ _ (ne_of_gt (by positivity)))
  set Cg := (4 * W + 4) / ε with hCdef
  have hCε : Cg * ε = 4 * W + 4 := by rw [hCdef]; field_simp
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]; linarith
  have hC1 : 1 ≤ Cg := by
    rw [hCdef, le_div_iff₀ hε0]; nlinarith
  obtain ⟨hmnn, hmsum⟩ := majorant_sum_bound hs hB.le hε0.le hεs
  set mj := gevreyMajorant ε B s with hmjdef
  have hms : ∀ k, mj k ≤ s / 2 := fun k =>
    (Finset.single_le_sum (fun i _ => hmnn i) (Finset.self_mem_range_succ k)).trans (hmsum k)
  have hT0 : ∀ k, 0 ≤ ∑ j ∈ Finset.range (k + 1), B / s ^ j *
      ((∑ i ∈ Finset.range (k + 1), C (mj i) * X ^ i) ^ j).coeff k := by
    intro k
    refine Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) ?_
    refine poly_majorant_facts.2.1 _ (fun n => ?_) j k
    rw [Polynomial.finset_sum_coeff]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · exact hmnn i
    · exact le_rfl
  have main := formal_graph_scaled S hρ₀ hρS hρ1 hη₀ hηS
  set K := Real.exp 1 * Cg * (1 + s) * (1 + W) with hKdef
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  refine ⟨K, by positivity, fun j Y hY => ?_⟩
  set δ := ρ₀ / (2 * ((j : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hjδ : ((j : ℝ) + 1) * δ = ρ₀ / 2 := by rw [hδdef]; field_simp
  have hYj : Y ∈ formalRoom S (ρ₀ - j * δ) η₀ := formalRoom_mono S (by nlinarith) hY
  have ha := main j j le_rfl Y hYj
  have hmj := hms j
  have hmj0 := hmnn j
  have hj1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have hexp : ∀ n : ℕ, Real.exp (n : ℝ) = Real.exp 1 ^ n := fun n => by
    rw [← Real.exp_nat_mul]; ring_nf
  have hfac : ((j : ℝ) + 1) ^ j ≤ Real.exp 1 ^ (j + 1) * (j.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := (j : ℝ) + 1) hj1 j
    rw [div_le_iff₀ (by positivity)] at h
    rw [← hexp]; push_cast; exact h
  have hfac' : ((j : ℝ) + 1) ^ (j + 1) ≤ Real.exp 1 ^ (j + 1) * ((j + 1).factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := (j : ℝ) + 1) hj1 (j + 1)
    rw [div_le_iff₀ (by positivity)] at h
    rw [← hexp]; push_cast; exact h
  have hs1 : ∀ n : ℕ, 1 ≤ n → 1 + s ≤ (1 + s) ^ n := fun n hn => by
    calc 1 + s = (1 + s) ^ 1 := (pow_one _).symm
      _ ≤ (1 + s) ^ n := pow_le_pow_right₀ (by linarith) hn
  have hW1 : ∀ n : ℕ, 1 ≤ n → 1 + W ≤ (1 + W) ^ n := fun n hn => by
    calc 1 + W = (1 + W) ^ 1 := (pow_one _).symm
      _ ≤ (1 + W) ^ n := pow_le_pow_right₀ (by linarith) hn
  have hCgj : 0 ≤ Cg ^ j := by positivity
  have hej : 0 ≤ Real.exp 1 ^ (j + 1) := by positivity
  constructor
  · have hs2 : s / 2 ≤ Cg * (1 + s) ^ (j + 1) * (1 + W) ^ (j + 1) := by
      have h1 := hs1 (j + 1) (by omega)
      have h2 := hW1 (j + 1) (by omega)
      have h3 : 0 ≤ (1 + s) ^ (j + 1) := by positivity
      nlinarith [mul_le_mul hC1 h2 (by linarith) (by linarith)]
    calc ‖formalGraph S j Y‖ ≤ (Cg * ((j : ℝ) + 1)) ^ j * mj j := ha
      _ ≤ Cg ^ j * ((j : ℝ) + 1) ^ j * (s / 2) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hmj (by positivity)
      _ ≤ Cg ^ j * (Real.exp 1 ^ (j + 1) * (j.factorial : ℝ)) * (s / 2) := by
          gcongr
      _ ≤ Cg ^ j * (Real.exp 1 ^ (j + 1) * (j.factorial : ℝ)) *
            (Cg * (1 + s) ^ (j + 1) * (1 + W) ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = K ^ (j + 1) * (j.factorial : ℝ) := by rw [hKdef, mul_pow, mul_pow, mul_pow]; ring
  · have hρj : δ ≤ ρ₀ - j * δ := by nlinarith
    have hY' : Y ∈ formalRoom S (ρ₀ - j * δ - δ) η₀ := by
      rw [show ρ₀ - j * δ - δ = ρ₀ / 2 by nlinarith]; exact hY
    have hD := formal_euler_cauchy S hδ hρj
      ((han j).mono (formalRoom_mono S (by nlinarith))) (fun Y' hY'' => main j j le_rfl Y' hY'')
      Y hY'
    have hWs : W * s ≤ Real.exp 1 * Cg ^ 2 * (1 + s) ^ (j + 2) * (1 + W) ^ (j + 2) := by
      have h1 := hs1 (j + 2) (by omega)
      have h2 := hW1 (j + 2) (by omega)
      have hC2 : 1 ≤ Cg ^ 2 := one_le_pow₀ hC1
      have h3 : W * s ≤ (1 + W) ^ (j + 2) * (1 + s) ^ (j + 2) :=
        mul_le_mul (by linarith) (by linarith) hs.le (by positivity)
      have h4 : 1 ≤ Real.exp 1 * Cg ^ 2 := by nlinarith
      have h5 : 0 ≤ (1 + s) ^ (j + 2) * (1 + W) ^ (j + 2) := by positivity
      nlinarith
    have hstep : W * (ρ₀ - j * δ) * ((Cg * ((j : ℝ) + 1)) ^ j * mj j) / δ ≤
        W * s * (Cg ^ j * ((j : ℝ) + 1) ^ (j + 1)) := by
      rw [div_le_iff₀ hδ]
      have hρ' : ρ₀ = 2 * ((j : ℝ) + 1) * δ := by rw [hδdef]; field_simp
      have hA : 0 ≤ W * (Cg * ((j : ℝ) + 1)) ^ j := by positivity
      have hB' : W * (ρ₀ - j * δ) * ((Cg * ((j : ℝ) + 1)) ^ j * mj j) ≤
          W * ρ₀ * ((Cg * ((j : ℝ) + 1)) ^ j * (s / 2)) := by
        have e1 : W * (ρ₀ - j * δ) * ((Cg * ((j : ℝ) + 1)) ^ j * mj j) =
            (W * (Cg * ((j : ℝ) + 1)) ^ j) * ((ρ₀ - j * δ) * mj j) := by ring
        have e2 : W * ρ₀ * ((Cg * ((j : ℝ) + 1)) ^ j * (s / 2)) =
            (W * (Cg * ((j : ℝ) + 1)) ^ j) * (ρ₀ * (s / 2)) := by ring
        rw [e1, e2]
        refine mul_le_mul_of_nonneg_left ?_ hA
        have : (ρ₀ - j * δ) * mj j ≤ ρ₀ * mj j := by nlinarith [mul_nonneg (Nat.cast_nonneg j) hδ.le]
        nlinarith
      calc _ ≤ W * ρ₀ * ((Cg * ((j : ℝ) + 1)) ^ j * (s / 2)) := hB'
        _ = W * s * (Cg ^ j * ((j : ℝ) + 1) ^ (j + 1)) * δ := by
            rw [hρ', mul_pow, pow_succ]; ring
    calc ‖formalEuler S (formalGraph S j) Y‖
        ≤ W * (ρ₀ - j * δ) * ((Cg * ((j : ℝ) + 1)) ^ j * mj j) / δ := hD
      _ ≤ W * s * (Cg ^ j * ((j : ℝ) + 1) ^ (j + 1)) := hstep
      _ ≤ W * s * (Cg ^ j * (Real.exp 1 ^ (j + 1) * ((j + 1).factorial : ℝ))) := by
          gcongr
      _ = (W * s) * (Cg ^ j * Real.exp 1 ^ (j + 1) * ((j + 1).factorial : ℝ)) := by ring
      _ ≤ (Real.exp 1 * Cg ^ 2 * (1 + s) ^ (j + 2) * (1 + W) ^ (j + 2)) *
            (Cg ^ j * Real.exp 1 ^ (j + 1) * ((j + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hWs (by positivity)
      _ = K ^ (j + 2) * ((j + 1).factorial : ℝ) := by rw [hKdef, mul_pow, mul_pow, mul_pow]; ring

end Hilbert16.AdditiveA

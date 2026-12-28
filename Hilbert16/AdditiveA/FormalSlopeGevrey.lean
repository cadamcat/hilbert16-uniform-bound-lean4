import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalGraphGevrey
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.FormalSlopeAnalytic
import Hilbert16.AdditiveA.Pending.MajorantSum
import Hilbert16.AdditiveA.Pending.PolyMajorant
import Hilbert16.AdditiveA.Pending.SlopeForcingBound
import Hilbert16.AdditiveA.Pending.SumGeomDeriv
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Gevrey bounds of the formal state slope

The slope coefficients are the Taylor coefficients of the state derivative of
the field along the formal graph. With the scaled bounds of the graph
coefficients at the fixed order `N = j`, the derivative majorant of the field
sums to at most `4 B / s`, which gives the Gevrey bound.
Source: `06-additive.tex:475–560`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Polynomial
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

set_option maxHeartbeats 4000000 in
/-- The formal slope coefficients have Gevrey-1 bounds on the half formal room.
Source: `06-additive.tex:475–560`. -/
theorem formal_slope_gevrey (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) :
    ∃ K : ℝ, 0 < K ∧ ∀ j : ℕ, ∀ Y ∈ formalRoom S (ρ₀ / 2) η₀,
      ‖formalSlope S j Y‖ ≤ K ^ (j + 1) * (j.factorial : ℝ) := by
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
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]; linarith
  have hC1 : 1 ≤ Cg := by
    rw [hCdef, le_div_iff₀ hε0]; nlinarith
  obtain ⟨hmnn, hmsum⟩ := majorant_sum_bound hs hB.le hε0.le hεs
  set mj := gevreyMajorant ε B s with hmjdef
  have main := formal_graph_scaled S hρ₀ hρS hρ1 hη₀ hηS
  set K := Real.exp 1 * Cg * (1 + 4 * B / s) with hKdef
  refine ⟨K, by positivity, fun j Y hY => ?_⟩
  set δ := ρ₀ / (2 * ((j : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hjδ : ((j : ℝ) + 1) * δ = ρ₀ / 2 := by rw [hδdef]; field_simp
  set Λ := Cg * ((j : ℝ) + 1) with hΛdef
  have hΛ0 : 0 ≤ Λ := by positivity
  have hai : ∀ i ≤ j, ‖formalGraph S i Y‖ ≤ Λ ^ i * mj i := by
    intro i hi
    have hi' : (i : ℝ) ≤ j := by exact_mod_cast hi
    exact main j i hi Y (formalRoom_mono S (by nlinarith) hY)
  have hYρ : Y ∈ formalRoom S ρ₀ η₀ := formalRoom_mono S (by linarith) hY
  have hb := formal_slope_forcing_bound S (ρ := ρ₀) (η := η₀) hρS hηS j
    (a := fun i => formalGraph S i Y) (M := fun i => Λ ^ i * mj i) rfl hai hYρ
  have hslope : formalSlope S j Y = iteratedDeriv j (fun h => formalStateSlope S Y
      (∑ i ∈ Finset.range (j + 1), formalGraph S i Y * h ^ i)) 0 / (j.factorial : ℂ) := by
    unfold formalSlope
    congr 2
    funext h
    rw [formalGraphState_fst]
  set q := ∑ i ∈ Finset.range (j + 1), C (mj i) * X ^ i with hqdef
  have hqc : ∀ n, 0 ≤ q.coeff n := by
    intro n
    rw [hqdef, Polynomial.finset_sum_coeff]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · exact hmnn i
    · exact le_rfl
  have hq1 : q.eval 1 ≤ s / 2 := by
    rw [hqdef, Polynomial.eval_finset_sum]
    simpa using hmsum j
  have hcoeff : ∀ m, (q ^ m).coeff j ≤ (s / 2) ^ m := by
    intro m
    have hnn : ∀ n, 0 ≤ (q ^ m).coeff n := poly_majorant_facts.2.1 q hqc m
    have h3 := poly_majorant_facts.2.2 (q ^ m) hnn 1 zero_le_one (j + 1)
    have h4 : (q ^ m).coeff j ≤ ∑ n ∈ Finset.range (j + 1), (q ^ m).coeff n * 1 ^ n := by
      have := Finset.single_le_sum (f := fun n => (q ^ m).coeff n * 1 ^ n)
        (fun n _ => by simpa using hnn n) (Finset.self_mem_range_succ j)
      simpa using this
    have h5 : (q ^ m).eval 1 = (q.eval 1) ^ m := Polynomial.eval_pow m
    have h6 : 0 ≤ q.eval 1 := by
      rw [hqdef, Polynomial.eval_finset_sum]
      exact Finset.sum_nonneg fun i _ => by simpa using hmnn i
    calc (q ^ m).coeff j ≤ _ := h4
      _ ≤ (q ^ m).eval 1 := h3
      _ = (q.eval 1) ^ m := h5
      _ ≤ (s / 2) ^ m := pow_le_pow_left₀ h6 hq1 m
  have hsum : ∑ m ∈ Finset.range (j + 1), ((m : ℝ) + 1) * B / s ^ (m + 1) *
      ((∑ i ∈ Finset.range (j + 1), C (Λ ^ i * mj i) * X ^ i) ^ m).coeff j ≤
      Λ ^ j * (4 * B / s) := by
    have e : ∀ m, ((∑ i ∈ Finset.range (j + 1), C (Λ ^ i * mj i) * X ^ i) ^ m).coeff j =
        Λ ^ j * (q ^ m).coeff j := fun m => coeff_pow_scaled_sum mj Λ j m
    have hterm : ∀ m ∈ Finset.range (j + 1), ((m : ℝ) + 1) * B / s ^ (m + 1) *
        ((∑ i ∈ Finset.range (j + 1), C (Λ ^ i * mj i) * X ^ i) ^ m).coeff j ≤
        Λ ^ j * (B / s * (((m : ℝ) + 1) * (1 / 2) ^ m)) := by
      intro m _
      rw [e m]
      have hc := hcoeff m
      have hpos : 0 ≤ ((m : ℝ) + 1) * B / s ^ (m + 1) := by positivity
      calc ((m : ℝ) + 1) * B / s ^ (m + 1) * (Λ ^ j * (q ^ m).coeff j)
          ≤ ((m : ℝ) + 1) * B / s ^ (m + 1) * (Λ ^ j * (s / 2) ^ m) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) hpos
        _ = Λ ^ j * (B / s * (((m : ℝ) + 1) * (1 / 2) ^ m)) := by
            field_simp
            ring
    calc _ ≤ ∑ m ∈ Finset.range (j + 1), Λ ^ j * (B / s * (((m : ℝ) + 1) * (1 / 2) ^ m)) :=
          Finset.sum_le_sum hterm
      _ = Λ ^ j * (B / s * ∑ m ∈ Finset.range (j + 1), ((m : ℝ) + 1) * (1 / 2) ^ m) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ Λ ^ j * (B / s * 4) := by
          gcongr
          exact sum_succ_mul_half_pow_le (j + 1)
      _ = Λ ^ j * (4 * B / s) := by ring
  have hj1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
  have hfac : ((j : ℝ) + 1) ^ j ≤ Real.exp 1 ^ (j + 1) * (j.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := (j : ℝ) + 1) hj1 j
    rw [div_le_iff₀ (by positivity)] at h
    have hexp : Real.exp ((j : ℝ) + 1) = Real.exp 1 ^ (j + 1) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [← hexp]; exact h
  have h4B : 4 * B / s ≤ Cg * (1 + 4 * B / s) ^ (j + 1) := by
    have h1 : 1 + 4 * B / s ≤ (1 + 4 * B / s) ^ (j + 1) := by
      calc 1 + 4 * B / s = (1 + 4 * B / s) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by have h0 : 0 ≤ 4 * B / s := (by positivity); linarith)
          (by omega)
    have h2 : 0 ≤ 4 * B / s := by positivity
    nlinarith
  rw [hslope]
  calc _ ≤ _ := hb
    _ ≤ Λ ^ j * (4 * B / s) := hsum
    _ = Cg ^ j * ((j : ℝ) + 1) ^ j * (4 * B / s) := by rw [hΛdef, mul_pow]
    _ ≤ Cg ^ j * (Real.exp 1 ^ (j + 1) * (j.factorial : ℝ)) * (4 * B / s) := by gcongr
    _ ≤ Cg ^ j * (Real.exp 1 ^ (j + 1) * (j.factorial : ℝ)) * (Cg * (1 + 4 * B / s) ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left h4B (by positivity)
    _ = K ^ (j + 1) * (j.factorial : ℝ) := by rw [hKdef, mul_pow, mul_pow]; ring

end Hilbert16.AdditiveA

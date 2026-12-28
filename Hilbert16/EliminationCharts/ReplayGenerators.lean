import Hilbert16.Blueprint.Elimination.FiniteFormulas.ReplayBasis
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.ReplayAtoms
import Hilbert16.EliminationCharts.ReplayInverses
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.EliminationNumerics.Basic
import Hilbert16.EliminationNumerics.MonomialTools
/-!
# Moderate generators in finite replay

Logarithmic jet bounds give one power loss for every finite derivative
order. The loss is chosen before the Taylor depth, so increasing that
depth gives arbitrary value accuracy for generators and their inverses.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {D : ℕ} {r : NumericalWidth}

/-- Pointwise differentiation of the actual identity `d = exp (log d)`
uses only a neighborhood where the same generator is positive.
Source: `05-elimination.tex:284–305`. -/
theorem norm_iteratedFDeriv_of_log {f : Space D → ℝ} {x : Space D}
    (hf : AnalyticAt ℝ f x) (hpos : 0 < f x) (j : ℕ) (A : ℝ)
    (hlog : ∀ l, 1 ≤ l → l ≤ j →
      ‖iteratedFDeriv ℝ l (fun y => Real.log (f y)) x‖ ≤ A ^ l) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ (j.factorial : ℝ) * f x * A ^ j := by
  let U : Set (Space D) := {y | AnalyticAt ℝ f y ∧ 0 < f y}
  have hopen : IsOpen U := by
    apply isOpen_iff_mem_nhds.2
    intro y hy
    exact hy.1.eventually_analyticAt.and
      (hy.1.continuousAt.eventually (lt_mem_nhds hy.2))
  have hx : x ∈ U := ⟨hf, hpos⟩
  let L : Space D → ℝ := fun y => Real.log (f y)
  have hsmooth : ContDiffOn ℝ ⊤ L U := by
    intro y hy
    exact (hy.1.contDiffAt.log (ne_of_gt hy.2)).contDiffWithinAt
  have heq : f =ᶠ[𝓝 x] (Real.exp ∘ L) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact (Real.exp_log hy.2).symm
  have h := norm_iteratedFDerivWithin_comp_le (g := Real.exp) (f := L) (n := j)
    (N := ⊤) Real.contDiff_exp.contDiffOn hsmooth (by simp) uniqueDiffOn_univ
    hopen.uniqueDiffOn (mapsTo_univ _ _) hx (C := f x) (D := A)
    (fun l _ => by
      rw [iteratedFDerivWithin_univ, EliminationNumerics.norm_iteratedFDeriv_exp]
      exact le_of_eq (Real.exp_log hpos))
    (fun l hl hj => by
      rw [iteratedFDerivWithin_of_isOpen l hopen hx]
      exact hlog l hl hj)
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds,
    ← iteratedFDerivWithin_of_isOpen j hopen hx]
  exact h

/-- A finite logarithmic jet request has one common logarithmic power and
constant on the actual comparison region. -/
theorem generator_log_jets_uniform (B : ReplayBasis D r) (i : Fin B.generatorCount)
    (order : ℕ) :
    ∃ (K : ℝ) (P : ℕ), 1 ≤ K ∧ ∀ᶠ q in atTop, ∀ x ∈ B.region q,
      ∀ l, l ≤ order →
        ‖iteratedFDeriv ℝ l (fun y => Real.log (B.generator i q y)) x‖ ≤
          K * (1 + |Real.log (r.value q)|) ^ P := by
  obtain ⟨K, hK, P, hjet⟩ := EliminationNumerics.uniformize_bounds
    (ι := Fin (order + 1)) (fun _ => True)
    (fun l K P q => ∀ x ∈ B.region q,
      ‖iteratedFDeriv ℝ l.val (fun y => Real.log (B.generator i q y)) x‖ ≤
        K * (1 + |Real.log (r.value q)|) ^ P)
    (by
      intro l K K' P P' q hK hKK hPP h x hx
      refine (h x hx).trans ?_
      apply mul_le_mul hKK (pow_le_pow_right₀ (by linarith [abs_nonneg (Real.log (r.value q))]) hPP)
        (by positivity) (hK.trans hKK))
    (by
      intro l _
      obtain ⟨K, P, hK, hjet⟩ := B.generator_log_jets i l.val
      exact ⟨K, hK.le, P, hjet⟩)
  refine ⟨K + 1, P, by linarith, ?_⟩
  filter_upwards [hjet] with q hq x hx l hl
  exact (hq ⟨l, by omega⟩ trivial x hx).trans (by gcongr; linarith)

/-- One inverse power controls every finite generator jet. Its exponent is
chosen before the derivative order; only constants and starts depend on it.
Source: `05-elimination.tex:284–312`. -/
theorem generator_power_jets (B : ReplayBasis D r) (i : Fin B.generatorCount) :
    ∃ N : ℕ, ∀ j : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in atTop, ∀ x ∈ B.region q,
      ‖iteratedFDeriv ℝ j (B.generator i q) x‖ ≤ K / r.value q ^ N := by
  obtain ⟨C, N, hC, hmoderate⟩ := B.generator_moderate i
  refine ⟨N + 1, fun j => ?_⟩
  obtain ⟨G, P, hG, hlog⟩ := generator_log_jets_uniform B i j
  let K : ℝ := (j.factorial : ℝ) * C * G ^ j
  have hGpos : 0 < G := lt_of_lt_of_le zero_lt_one hG
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  have habsorb : ∀ᶠ q in atTop,
      (1 + |Real.log (r.value q)|) ^ (P * j) * r.value q ≤ 1 := by
    simpa only [one_mul, pow_one] using
      EliminationNumerics.eventually_logLoss_mul_pow_le r.tends_zero r.positive
        (P * j) 1 le_rfl 1 1 zero_lt_one
  filter_upwards [hlog, hmoderate, B.generator_room i, habsorb]
    with q hq hm hroom hs x hx
  have hr : 0 < r.value q := r.positive q
  let M : ℝ := 1 + |Real.log (r.value q)|
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg (Real.log (r.value q))]
  let A : ℝ := G * M ^ P
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hG (one_le_pow₀ hM)
  have h := norm_iteratedFDeriv_of_log (B.generator_analytic i q x (hroom hx))
    (B.generator_positive i q x hx) j A (fun l hl hj =>
      (hq x hx l hj).trans ((show G * (1 + |Real.log (r.value q)|) ^ P = A from rfl).le.trans
        (le_self_pow₀ hA (by omega))))
  have hMp : M ^ (P * j) ≤ 1 / r.value q := (le_div_iff₀ hr).2 hs
  calc
    _ ≤ (j.factorial : ℝ) * B.generator i q x * A ^ j := h
    _ ≤ (j.factorial : ℝ) * (C * (r.value q ^ N)⁻¹) * A ^ j := by
      gcongr
      exact (hm x hx).2
    _ = K * M ^ (P * j) / r.value q ^ N := by
      dsimp [A, K]
      rw [mul_pow, ← pow_mul]
      ring
    _ ≤ K * (1 / r.value q) / r.value q ^ N := by gcongr
    _ = K / r.value q ^ (N + 1) := by
      rw [pow_succ]
      field_simp

/-- Fixed Taylor depth pays the previously chosen generator power loss.
All estimates concern the same actual generator on its retained segment.
Source: `05-elimination.tex:284–312,454–470`. -/
theorem generator_replay_value_accuracy (B : ReplayBasis D r) (i : Fin B.generatorCount) :
    ∃ N : ℕ, ∀ T J : ℕ, 0 < J → T + N ≤ J →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in atTop, ∀ x ∈ B.region q,
        |reverseTaylor B.slot J (B.generator i q) x -
          B.generator i q (transverseCenter B.slot x)| ≤ K * r.value q ^ T := by
  obtain ⟨N, hjet⟩ := generator_power_jets B i
  refine ⟨N, fun T J hJ hTJ => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hjet J
  let K : ℝ := C * B.transverseConstant ^ J / (Nat.factorial (J - 1) : ℝ)
  have hK : 0 < K := div_pos (mul_pos hC (pow_pos B.transverseConstant_positive J)) (by positivity)
  refine ⟨K, hK, ?_⟩
  have hleone : ∀ᶠ q in atTop, r.value q ≤ 1 :=
    (r.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun q hq => hq.le
  filter_upwards [hbound, B.generator_room i, hleone] with q hq hroom h1 x hx
  have hr : 0 < r.value q := r.positive q
  have hsegment := replay_segment_mem B q x hx
  have h := reverseTaylor_error_on_segment B.slot J hJ (C / r.value q ^ N)
    (fun t ht => B.generator_analytic i q _ (hroom (hsegment t ht)))
    (fun t ht => hq _ (hsegment t ht))
  calc
    _ ≤ (C / r.value q ^ N) * |x B.slot| ^ J / (Nat.factorial (J - 1) : ℝ) := h
    _ ≤ (C / r.value q ^ N) * (B.transverseConstant * r.value q) ^ J /
        (Nat.factorial (J - 1) : ℝ) := by gcongr; exact B.thickness q x hx
    _ = K * r.value q ^ J / r.value q ^ N := by dsimp [K]; rw [mul_pow]; ring
    _ ≤ K * r.value q ^ (T + N) / r.value q ^ N := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le h1 hTJ) hK.le)
        (pow_nonneg hr.le N)
    _ = K * r.value q ^ T := by rw [pow_add]; field_simp

/-- The actual inverse replay has arbitrary value accuracy with a fixed
finite depth loss. No Taylor-error premise remains in this conclusion.
Source: `05-elimination.tex:295–312`. -/
theorem generator_inverse_value_accuracy (B : ReplayBasis D r) (i : Fin B.generatorCount) :
    ∃ (C : ℝ) (N loss : ℕ), 0 < C ∧ ∀ T J : ℕ, 0 < J → T + loss ≤ J →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ q in atTop, ∀ x ∈ B.region q,
        0 < reverseTaylor B.slot J (B.generator i q) x ∧
        (reverseTaylor B.slot J (B.generator i q) x)⁻¹ ≤ 2 * C / r.value q ^ N ∧
        |(reverseTaylor B.slot J (B.generator i q) x)⁻¹ -
          (B.generator i q (transverseCenter B.slot x))⁻¹| ≤ K * r.value q ^ T := by
  obtain ⟨L, hvalue⟩ := generator_replay_value_accuracy B i
  obtain ⟨C, N, hC, hinv⟩ := generator_reverseTaylor_inverse B i
  refine ⟨C, N, L + 2 * N + 1, hC, fun T J hJ hTJ => ?_⟩
  obtain ⟨E, hE, herr⟩ := hvalue (T + 2 * N + 1) J hJ (by omega)
  refine ⟨2 * C ^ 2 * E, by positivity, ?_⟩
  filter_upwards [hinv T J E hE.le herr] with q hq x hx
  exact ⟨(hq x hx).2.2.1, (hq x hx).2.2.2.1, (hq x hx).2.2.2.2⟩

#print axioms norm_iteratedFDeriv_of_log
#print axioms generator_log_jets_uniform
#print axioms generator_power_jets
#print axioms generator_replay_value_accuracy
#print axioms generator_inverse_value_accuracy

end Hilbert16.EliminationCharts

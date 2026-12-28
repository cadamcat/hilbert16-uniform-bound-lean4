import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.PowerAnnuli.Short.StepChain
import Hilbert16.PowerAnnuli.Short.StepFlow
/-!
# Actual normalized passages are chains of steps

If a function `y` of the logarithmic clock offset `s` solves the normalized
power-passage equation `y_s = b e^{s + e y} F(O, c ⊙ e^{a s + β y})` with
`y(0) = 0` on the interval between `0` and `ℓ`, and the actual step parameters
at the `n` step starts are admitted, then the chain of steps reproduces the
actual step parameters and the actual displacement, `y(ℓ) = total`.
Source: 10-terminal.tex:76-95.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {r k : ℕ}

namespace StepData

variable (S : StepData r k)

/-- The real normalized passage field at clock offset `s` and state `y`. -/
def passField (b : ℝ) (c : Space r) (O : Space k) (s y : ℝ) : ℝ :=
  b * Real.exp (s + S.e * y) * S.field.realValue
    (Fin.append (Fin.append O (fun j => c j * Real.exp (S.a j * s + S.β j * y)))
      (fun _ : Fin 1 => (0 : ℝ)))

/-- The actual step parameters at the start of step `i`. -/
def actualStep (n : ℕ) (b ℓ : ℝ) (c : Space r) (O : Space k) (y : ℝ → ℝ) (i : ℕ) :
    ClockPar r k :=
  clockPar (b * Real.exp (i * ℓ / n + S.e * y (i * ℓ / n))) (ℓ / n)
    (fun j => c j * Real.exp (S.a j * (i * ℓ / n) + S.β j * y (i * ℓ / n))) O

theorem actualStep_zero (n : ℕ) (b ℓ : ℝ) (c : Space r) (O : Space k) (y : ℝ → ℝ)
    (hy0 : y 0 = 0) : S.actualStep n b ℓ c O y 0 = clockPar b (ℓ / n) c O := by
  simp [actualStep, hy0]

@[simp] theorem cpInc_actualStep (n : ℕ) (b ℓ : ℝ) (c : Space r) (O : Space k) (y : ℝ → ℝ)
    (i : ℕ) : cpInc (S.actualStep n b ℓ c O y i) = b * Real.exp (i * ℓ / n + S.e * y (i * ℓ / n)) :=
  cpInc_clockPar _ _ _ _
@[simp] theorem cpRatio_actualStep (n : ℕ) (b ℓ : ℝ) (c : Space r) (O : Space k) (y : ℝ → ℝ)
    (i : ℕ) : cpRatio (S.actualStep n b ℓ c O y i) = ℓ / n := cpRatio_clockPar _ _ _ _
@[simp] theorem cpStart_actualStep (n : ℕ) (b ℓ : ℝ) (c : Space r) (O : Space k) (y : ℝ → ℝ)
    (i : ℕ) : cpStart (S.actualStep n b ℓ c O y i) =
      fun j => c j * Real.exp (S.a j * (i * ℓ / n) + S.β j * y (i * ℓ / n)) :=
  cpStart_clockPar _ _ _ _
@[simp] theorem cpOrd_actualStep (n : ℕ) (b ℓ : ℝ) (c : Space r) (O : Space k) (y : ℝ → ℝ)
    (i : ℕ) : cpOrd (S.actualStep n b ℓ c O y i) = O := cpOrd_clockPar _ _ _ _

theorem fieldFn_actualStep (n : ℕ) (b ℓ : ℝ) (c : Space r) (O : Space k) (y : ℝ → ℝ) (i : ℕ)
    (τ z : ℝ) :
    S.fieldFn (S.actualStep n b ℓ c O y i, τ, z) =
      ℓ / n * S.passField b c O ((i + τ) * ℓ / n) (y (i * ℓ / n) + z) := by
  unfold fieldFn passField args prof
  simp only [cpInc_actualStep, cpRatio_actualStep, cpStart_actualStep, cpOrd_actualStep]
  have h1 : (fun j => c j * Real.exp (S.a j * (i * ℓ / n) + S.β j * y (i * ℓ / n)) *
      Real.exp (S.a j * (ℓ / n) * τ + S.β j * z)) =
      fun j => c j * Real.exp (S.a j * ((i + τ) * ℓ / n) + S.β j * (y (i * ℓ / n) + z)) := by
    funext j
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [h1]
  have h2 : Real.exp (i * ℓ / n + S.e * y (i * ℓ / n)) * Real.exp (ℓ / n * τ + S.e * z) =
      Real.exp ((i + τ) * ℓ / n + S.e * (y (i * ℓ / n) + z)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [show ℓ / n * (b * Real.exp (i * ℓ / n + S.e * y (i * ℓ / n))) *
      Real.exp (ℓ / n * τ + S.e * z) = ℓ / n * b * (Real.exp (i * ℓ / n + S.e * y (i * ℓ / n)) *
      Real.exp (ℓ / n * τ + S.e * z)) by ring, h2]
  ring

theorem next_actualStep (n : ℕ) (b ℓ : ℝ) (c : Space r) (O : Space k) (y : ℝ → ℝ) (i : ℕ)
    (hstep : y ((i + 1 : ℕ) * ℓ / n) = y (i * ℓ / n) + S.step (S.actualStep n b ℓ c O y i)) :
    S.next (S.actualStep n b ℓ c O y i) = S.actualStep n b ℓ c O y (i + 1) := by
  set q := S.actualStep n b ℓ c O y i with hq
  have e1 : cpInc q = b * Real.exp (i * ℓ / n + S.e * y (i * ℓ / n)) := by rw [hq]; simp
  have e2 : cpRatio q = ℓ / n := by rw [hq]; simp
  have e3 : cpStart q = fun j => c j * Real.exp (S.a j * (i * ℓ / n) + S.β j * y (i * ℓ / n)) := by
    rw [hq]; simp
  have e4 : cpOrd q = O := by rw [hq]; simp
  unfold next
  rw [e1, e2, e3, e4]
  unfold actualStep
  rw [hstep]
  congr 1
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · funext j
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- The chain of steps reproduces an actual normalized passage. -/
theorem chain_actual (n : ℕ) (hn : 0 < n) (b ℓ : ℝ) (c : Space r) (O : Space k)
    (y : ℝ → ℝ) (hy0 : y 0 = 0)
    (hy : ∀ s ∈ uIcc 0 ℓ, HasDerivAt y (S.passField b c O s (y s)) s)
    (hpar : ∀ i < n, S.seq (clockPar b (ℓ / n) c O) i = S.actualStep n b ℓ c O y i →
      S.actualStep n b ℓ c O y i ∈ S.params) :
    ∀ i ≤ n, S.seq (clockPar b (ℓ / n) c O) i = S.actualStep n b ℓ c O y i ∧
      S.total i (clockPar b (ℓ / n) c O) = y (i * ℓ / n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨(S.actualStep_zero n b ℓ c O y hy0).symm, ?_⟩
    simp [total, hy0]
  | succ i ih =>
    intro hi
    obtain ⟨hseq, htot⟩ := ih (by omega)
    have hpi := hpar i (by omega) hseq
    set q := S.actualStep n b ℓ c O y i with hq
    set z : ℝ → ℝ := fun τ => y ((i + τ) * ℓ / n) - y (i * ℓ / n) with hz
    have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, (i + τ) * ℓ / n ∈ uIcc 0 ℓ := by
      intro τ hτ
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h0 : 0 ≤ (i + τ) / n := div_nonneg (by linarith [hτ.1]) hnR.le
      have h1 : (i + τ) / n ≤ 1 := by
        rw [div_le_one hnR]
        have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
        linarith [hτ.2]
      have he : (i + τ) * ℓ / n = (i + τ) / n * ℓ := by ring
      rw [he]
      rcases le_total 0 ℓ with hl | hl
      · rw [uIcc_of_le hl]
        exact ⟨mul_nonneg h0 hl, by nlinarith⟩
      · rw [uIcc_of_ge hl]
        exact ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos h0 hl⟩
    have hzd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt z (S.fieldFn (q, τ, z τ)) τ := by
      intro τ hτ
      have hd := hy _ (hmem τ hτ)
      have hlin : HasDerivAt (fun τ : ℝ => (i + τ) * ℓ / n) (ℓ / n) τ := by
        have h := (((hasDerivAt_id' τ).const_add (i : ℝ)).mul_const ℓ).div_const (n : ℝ)
        simpa using h
      have hc := (hd.comp τ hlin).sub_const (y (i * ℓ / n))
      have hzτ : y (i * ℓ / n) + z τ = y ((i + τ) * ℓ / n) := by simp [hz]
      have hval : S.fieldFn (q, τ, z τ) =
          S.passField b c O ((i + τ) * ℓ / n) (y ((i + τ) * ℓ / n)) * (ℓ / n) := by
        rw [hq, S.fieldFn_actualStep, hzτ]; ring
      rw [hval]
      exact hc
    have hzc : ContinuousOn z (Icc 0 1) := fun τ hτ =>
      (hzd τ hτ).continuousAt.continuousWithinAt
    have hz0 : z 0 = 0 := by simp [hz]
    have hu := S.flow.actual_unique (S.mem_inputs hpi) z hz0 (fun τ hτ _ => hzd τ hτ) hzc
    have h1 := hu (right_mem_Icc.mpr zero_le_one)
    have hstep : y ((i + 1 : ℕ) * ℓ / n) = y (i * ℓ / n) + S.step q := by
      have : z 1 = S.step q := h1
      simp only [hz] at this
      push_cast
      linarith
    refine ⟨?_, ?_⟩
    · rw [S.seq_succ, hseq]
      exact S.next_actualStep n b ℓ c O y i hstep
    · rw [S.total_succ, htot, hseq, hstep]

end StepData

end Hilbert16.PowerAnnuli

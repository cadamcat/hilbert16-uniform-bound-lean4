import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.PowerAnnuli.Short.ShortCompact
import Hilbert16.PowerAnnuli.Short.StepChain
import Hilbert16.PowerAnnuli.Short.StepFlow
/-!
# Reversed chains of a normalized power passage

Negating the step length of the parameters at the end of a step gives the
parameters of the reversed step, whose displacement is the negative of the
original one. Iterating, the chain started from the parameters after `n`
steps with negated step length retraces the original chain and its total
displacement is the negative of the original total. This is the forward
check of a backward trim.
Source: 10-terminal.tex:76-95, 764-844.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {r k : ℕ}

/-- The same step parameters with negated step length. -/
def flipPar (q : ClockPar r k) : ClockPar r k :=
  clockPar (cpInc q) (-cpRatio q) (cpStart q) (cpOrd q)

@[simp] theorem cpInc_flipPar (q : ClockPar r k) : cpInc (flipPar q) = cpInc q := by
  simp [flipPar]
@[simp] theorem cpRatio_flipPar (q : ClockPar r k) : cpRatio (flipPar q) = -cpRatio q := by
  simp [flipPar]
@[simp] theorem cpStart_flipPar (q : ClockPar r k) : cpStart (flipPar q) = cpStart q := by
  simp [flipPar]
@[simp] theorem cpOrd_flipPar (q : ClockPar r k) : cpOrd (flipPar q) = cpOrd q := by
  simp [flipPar]

theorem clockPar_ext {p q : ClockPar r k} (h1 : cpInc p = cpInc q) (h2 : cpRatio p = cpRatio q)
    (h3 : cpStart p = cpStart q) (h4 : cpOrd p = cpOrd q) : p = q := by
  funext idx
  refine Fin.addCases (fun m => ?_) (fun l => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun j => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · have hm : m = 0 := Subsingleton.elim _ _
        subst hm; exact h1
      · have hm : m = 0 := Subsingleton.elim _ _
        subst hm; exact h2
    · exact congrFun h3 j
  · exact congrFun h4 l

namespace StepData

variable (S : StepData r k)

theorem flipPar_mem_params {q : ClockPar r k} (hq : q ∈ S.params) : flipPar q ∈ S.params := by
  obtain ⟨h1, h2, h3⟩ := hq
  refine ⟨?_, ?_, fun j => ?_⟩
  · simpa using h1
  · simpa [abs_neg] using h2
  · simpa [abs_neg] using h3 j

theorem cpInc_next (q : ClockPar r k) :
    cpInc (S.next q) = cpInc q * Real.exp (cpRatio q + S.e * S.step q) := by
  simp only [next, cpInc_clockPar]
theorem cpRatio_next (q : ClockPar r k) : cpRatio (S.next q) = cpRatio q := by
  simp only [next, cpRatio_clockPar]
theorem cpStart_next (q : ClockPar r k) :
    cpStart (S.next q) = fun j => cpStart q j * Real.exp (S.a j * cpRatio q + S.β j * S.step q) := by
  simp only [next, cpStart_clockPar]
theorem cpOrd_next (q : ClockPar r k) : cpOrd (S.next q) = cpOrd q := by
  simp only [next, cpOrd_clockPar]

theorem fieldFn_flip_next (q : ClockPar r k) (τ y : ℝ) :
    S.fieldFn (flipPar (S.next q), τ, y) = -S.fieldFn (q, 1 - τ, S.step q + y) := by
  have hprof : S.prof (flipPar (S.next q)) τ y = S.prof q (1 - τ) (S.step q + y) := by
    funext j
    simp only [prof, cpStart_flipPar, cpRatio_flipPar, S.cpStart_next, S.cpRatio_next]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hargs : S.args (flipPar (S.next q)) τ y = S.args q (1 - τ) (S.step q + y) := by
    simp only [args, hprof, cpOrd_flipPar, S.cpOrd_next]
  simp only [fieldFn]
  rw [hargs, cpRatio_flipPar, cpInc_flipPar, S.cpRatio_next, S.cpInc_next]
  have h2 : Real.exp (cpRatio q + S.e * S.step q) * Real.exp (-cpRatio q * τ + S.e * y) =
      Real.exp (cpRatio q * (1 - τ) + S.e * (S.step q + y)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc -cpRatio q * (cpInc q * Real.exp (cpRatio q + S.e * S.step q)) *
        Real.exp (-cpRatio q * τ + S.e * y) * S.field.realValue (S.args q (1 - τ) (S.step q + y))
      = -(cpRatio q * cpInc q * (Real.exp (cpRatio q + S.e * S.step q) *
          Real.exp (-cpRatio q * τ + S.e * y))) *
          S.field.realValue (S.args q (1 - τ) (S.step q + y)) := by ring
    _ = _ := by rw [h2]; ring

/-- The reversed step retraces the step. -/
theorem step_flip_next {q : ClockPar r k} (hq : q ∈ S.params)
    (hq' : flipPar (S.next q) ∈ S.params) : S.step (flipPar (S.next q)) = -S.step q := by
  obtain ⟨hs0, hs⟩ := S.flow.passage_spec (S.mem_inputs hq)
  set y : ℝ → ℝ := S.flow.passage q 0 with hy
  have hδ : y 1 = S.step q := rfl
  set z : ℝ → ℝ := fun τ => y (1 - τ) - S.step q with hz
  have hz0 : z 0 = 0 := by simp [hz, hδ]
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, 1 - τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hzd : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt z (S.fieldFn (flipPar (S.next q), τ, z τ)) τ := by
    intro τ hτ
    have hd := (hs (1 - τ) (hmem τ hτ)).1
    have hc : HasDerivAt (fun s : ℝ => 1 - s) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub 1
    have hcomp := (hd.comp τ hc).sub_const (S.step q)
    rw [S.fieldFn_flip_next]
    have hzτ : S.step q + z τ = y (1 - τ) := by simp [hz]
    rw [hzτ]
    have heq : z = fun x => (y ∘ HSub.hSub 1) x - S.step q := by
      funext x; simp [hz]
    rw [heq]
    convert hcomp using 1
    show -S.fieldFn _ = S.fieldFn _ * -1
    ring
  have hzc : ContinuousOn z (Icc 0 1) := fun τ hτ => (hzd τ hτ).continuousAt.continuousWithinAt
  have hu := S.flow.actual_unique (S.mem_inputs hq') z hz0 (fun τ hτ _ => hzd τ hτ) hzc
  have h1 := hu (right_mem_Icc.mpr zero_le_one)
  have : S.step (flipPar (S.next q)) = z 1 := h1.symm
  rw [this]
  simp only [hz, sub_self]
  rw [hs0]
  ring

theorem next_flip_next {q : ClockPar r k} (hq : q ∈ S.params)
    (hq' : flipPar (S.next q) ∈ S.params) : S.next (flipPar (S.next q)) = flipPar q := by
  have hst := S.step_flip_next hq hq'
  apply clockPar_ext
  · rw [S.cpInc_next, hst, cpInc_flipPar, cpRatio_flipPar, S.cpInc_next, S.cpRatio_next,
      cpInc_flipPar, mul_assoc, ← Real.exp_add]
    have : cpRatio q + S.e * S.step q + (-cpRatio q + S.e * -S.step q) = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  · rw [S.cpRatio_next, cpRatio_flipPar, S.cpRatio_next, cpRatio_flipPar]
  · funext j
    rw [S.cpStart_next, hst, cpStart_flipPar, cpRatio_flipPar, S.cpStart_next, S.cpRatio_next,
      cpStart_flipPar]
    simp only
    rw [mul_assoc, ← Real.exp_add]
    have : S.a j * cpRatio q + S.β j * S.step q + (S.a j * -cpRatio q + S.β j * -S.step q) = 0 := by
      ring
    rw [this, Real.exp_zero, mul_one]
  · rw [S.cpOrd_next, cpOrd_flipPar, S.cpOrd_next, cpOrd_flipPar]

/-- The coefficient and profiles after `i` steps. -/
theorem seq_formula (q : ClockPar r k) : ∀ i : ℕ,
    cpInc (S.seq q i) = cpInc q * Real.exp (i * cpRatio q + S.e * S.total i q) ∧
    cpRatio (S.seq q i) = cpRatio q ∧
    cpStart (S.seq q i) = (fun j => cpStart q j *
      Real.exp (S.a j * (i * cpRatio q) + S.β j * S.total i q)) ∧
    cpOrd (S.seq q i) = cpOrd q
  | 0 => by
    refine ⟨by simp [seq, total], rfl, ?_, rfl⟩
    funext j; simp [seq, total]
  | i + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := seq_formula q i
    rw [S.seq_succ, S.total_succ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [next, cpInc_clockPar, h1, h2]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      push_cast; ring
    · simp [next, h2]
    · funext j
      simp only [next, cpStart_clockPar, h2, h3]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      push_cast; ring
    · simp [next, h4]

/-- The reversed chain from the parameters after `n` steps retraces the
chain backwards and undoes its total displacement. -/
theorem chain_flip (n : ℕ) (q : ClockPar r k) (hq : ∀ i ≤ n, S.seq q i ∈ S.params) :
    ∀ i ≤ n, S.seq (flipPar (S.seq q n)) i = flipPar (S.seq q (n - i)) ∧
      S.total i (flipPar (S.seq q n)) = -(S.total n q - S.total (n - i) q)
  | 0, _ => by simp [seq, total]
  | i + 1, hi => by
    obtain ⟨h1, h2⟩ := chain_flip n q hq i (by omega)
    have hni : n - i = (n - (i + 1)) + 1 := by omega
    have hp := hq (n - (i + 1)) (by omega)
    have hp' : flipPar (S.next (S.seq q (n - (i + 1)))) ∈ S.params := by
      rw [← S.seq_succ, ← hni]
      exact S.flipPar_mem_params (hq (n - i) (by omega))
    have hseq : S.seq (flipPar (S.seq q n)) i = flipPar (S.next (S.seq q (n - (i + 1)))) := by
      rw [h1, hni, S.seq_succ]
    refine ⟨?_, ?_⟩
    · rw [S.seq_succ, hseq, S.next_flip_next hp hp']
    · rw [S.total_succ, h2, hseq, S.step_flip_next hp hp']
      have : S.total (n - i) q = S.total (n - (i + 1)) q + S.step (S.seq q (n - (i + 1))) := by
        rw [hni, S.total_succ]
      rw [this]
      ring

theorem total_flip (n : ℕ) (q : ClockPar r k) (hq : ∀ i ≤ n, S.seq q i ∈ S.params) :
    flipPar (S.seq q n) ∈ S.chainDom n ∧ S.total n (flipPar (S.seq q n)) = -S.total n q := by
  have hc := S.chain_flip n q hq
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [(hc i hi.le).1]
    exact S.flipPar_mem_params (hq (n - i) (by omega))
  · rw [(hc n le_rfl).2, Nat.sub_self]
    simp [total]

end StepData

end Hilbert16.PowerAnnuli

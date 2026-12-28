import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.PowerAnnuli.Short.StepFlow
/-!
# Chains of steps of a normalized power passage

A passage of logarithmic clock length `ℓ` is cut into `n` steps of length
`ℓ / n`. After each step the coefficient and the profiles are renormalized at
the new start: `b ↦ b e^{ℓ/n + e δ}`, `X_j ↦ X_j e^{a_j ℓ/n + β_j δ}`, where
`δ` is the displacement of the logarithmic state in that step. The total
displacement is the sum of the step displacements; it is real analytic on
the open set of chains all of whose steps are admitted.
Source: 10-terminal.tex:76-95, 236-245.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {r k : ℕ}

namespace StepData

variable (S : StepData r k)

/-- The step parameters at the start of the next step. -/
def next (q : ClockPar r k) : ClockPar r k :=
  clockPar (cpInc q * Real.exp (cpRatio q + S.e * S.step q)) (cpRatio q)
    (fun j => cpStart q j * Real.exp (S.a j * cpRatio q + S.β j * S.step q)) (cpOrd q)

/-- The step parameters of the successive steps. -/
def seq (q : ClockPar r k) : ℕ → ClockPar r k
  | 0 => q
  | i + 1 => S.next (seq q i)

/-- The total displacement of the first `n` steps. -/
def total (n : ℕ) (q : ClockPar r k) : ℝ := ∑ i ∈ Finset.range n, S.step (S.seq q i)

/-- Chains whose first `n` steps are admitted. -/
def chainDom (n : ℕ) : Set (ClockPar r k) := {q | ∀ i < n, S.seq q i ∈ S.params}

theorem next_analytic {q : ClockPar r k} (hq : q ∈ S.params) :
    AnalyticAt ℝ S.next q := by
  have hs := S.step_analytic q hq
  have hR := cpRatio_analytic (r := r) (k := k) q
  have hI := cpInc_analytic (r := r) (k := k) q
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m => ?_) (fun l => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun j => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · have hm : m = 0 := Subsingleton.elim _ _
        subst hm
        simp only [next, clockPar, Fin.append_left]
        exact hI.mul (analyticAt_rexp.comp (hR.add (analyticAt_const.mul hs)))
      · have hm : m = 0 := Subsingleton.elim _ _
        subst hm
        simp only [next, clockPar, Fin.append_left, Fin.append_right]
        exact hR
    · simp only [next, clockPar, Fin.append_left, Fin.append_right]
      exact (cpStart_coord_analytic j q).mul (analyticAt_rexp.comp
        ((analyticAt_const.mul hR).add (analyticAt_const.mul hs)))
  · simp only [next, clockPar, Fin.append_right]
    exact cpOrd_coord_analytic l q

theorem seq_succ (q : ClockPar r k) (i : ℕ) : S.seq q (i + 1) = S.next (S.seq q i) := rfl

theorem seq_analytic : ∀ (i : ℕ) (q : ClockPar r k), (∀ j < i, S.seq q j ∈ S.params) →
    AnalyticAt ℝ (fun q => S.seq q i) q
  | 0, q, _ => analyticAt_id
  | i + 1, q, h => by
    have ih := seq_analytic i q fun j hj => h j (by omega)
    have hn := S.next_analytic (h i (by omega))
    exact AnalyticAt.comp (g := S.next) hn ih

theorem chainDom_open : ∀ n, IsOpen (S.chainDom n)
  | 0 => by
    have : S.chainDom 0 = univ := by ext q; simp [chainDom]
    rw [this]; exact isOpen_univ
  | n + 1 => by
    have ih := chainDom_open n
    have hc : ContinuousOn (fun q => S.seq q n) (S.chainDom n) := fun q hq =>
      (S.seq_analytic n q hq).continuousAt.continuousWithinAt
    have h := hc.isOpen_inter_preimage ih S.params_open
    convert h using 1
    ext q
    simp only [chainDom, mem_setOf_eq, mem_inter_iff, mem_preimage]
    constructor
    · intro hq; exact ⟨fun i hi => hq i (by omega), hq n (by omega)⟩
    · intro hq i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
      · exact hq.1 i h'
      · rw [h']; exact hq.2

theorem total_analytic (n : ℕ) : AnalyticOnNhd ℝ (S.total n) (S.chainDom n) := by
  intro q hq
  unfold total
  have : ∀ i ∈ Finset.range n, AnalyticAt ℝ (fun q => S.step (S.seq q i)) q := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact AnalyticAt.comp (g := S.step) (S.step_analytic _ (hq i hi'))
      (S.seq_analytic i q fun j hj => hq j (by omega))
  exact Finset.analyticAt_fun_sum _ this

theorem total_succ (n : ℕ) (q : ClockPar r k) :
    S.total (n + 1) q = S.total n q + S.step (S.seq q n) := by
  simp [total, Finset.sum_range_succ]

end StepData

end Hilbert16.PowerAnnuli

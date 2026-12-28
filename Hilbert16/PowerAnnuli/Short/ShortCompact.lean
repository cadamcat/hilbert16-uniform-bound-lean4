import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.PowerAnnuli.Short.StepChain
import Hilbert16.PowerAnnuli.Short.StepFlow
/-!
# The compact set of short-passage arguments

The arguments of a short passage are the left coefficient `b`, the clock
ratio `ρ = T_R / T_L`, the left profiles and the ordinary block; the chain of
`n` steps of length `log ρ / n` gives the transfer
`Φ(b, ρ, c, O) = exp(total)`, real analytic on the open set of positive ratios
whose chains are admitted. Closed bounds on the arguments and on the
coefficients and profiles at all step starts cut out a compact set inside
that open set.
Source: 10-terminal.tex:76-95, 160-194.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {r k : ℕ}

namespace StepData

variable (S : StepData r k)

theorem seq_ratio_ord (q : ClockPar r k) : ∀ i, cpRatio (S.seq q i) = cpRatio q ∧
    cpOrd (S.seq q i) = cpOrd q
  | 0 => ⟨rfl, rfl⟩
  | i + 1 => by
    obtain ⟨h1, h2⟩ := seq_ratio_ord q i
    rw [S.seq_succ]
    simp only [next, cpRatio_clockPar, cpOrd_clockPar]
    exact ⟨h1, h2⟩

/-- The first step of the chain of a short-passage argument. -/
def startStep (n : ℕ) (w : ClockPar r k) : ClockPar r k :=
  clockPar (cpInc w) (Real.log (cpRatio w) / n) (cpStart w) (cpOrd w)

/-- Short-passage arguments with positive ratio and admitted chain. -/
def opDom (n : ℕ) : Set (ClockPar r k) :=
  {w | 0 < cpRatio w ∧ startStep n w ∈ S.chainDom n}

/-- The short-passage transfer: the state ratio `u_R / u_L`. -/
def opValue (n : ℕ) (w : ClockPar r k) : ℝ := Real.exp (S.total n (startStep n w))

theorem startStep_analytic (n : ℕ) {w : ClockPar r k} (hw : 0 < cpRatio w) :
    AnalyticAt ℝ (startStep n) w := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m => ?_) (fun l => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun j => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · have hm : m = 0 := Subsingleton.elim _ _
        subst hm
        simp only [startStep, clockPar, Fin.append_left]
        exact cpInc_analytic w
      · have hm : m = 0 := Subsingleton.elim _ _
        subst hm
        simp only [startStep, clockPar, Fin.append_left, Fin.append_right]
        exact ((analyticAt_log hw).comp (cpRatio_analytic w)).div_const
    · simp only [startStep, clockPar, Fin.append_left, Fin.append_right]
      exact cpStart_coord_analytic j w
  · simp only [startStep, clockPar, Fin.append_right]
    exact cpOrd_coord_analytic l w

theorem opDom_open (n : ℕ) : IsOpen (S.opDom n) := by
  have hpos : IsOpen {w : ClockPar r k | 0 < cpRatio w} :=
    isOpen_lt continuous_const (continuous_apply _)
  have hc : ContinuousOn (startStep n) {w : ClockPar r k | 0 < cpRatio w} := fun w hw =>
    (startStep_analytic n hw).continuousAt.continuousWithinAt
  have h := hc.isOpen_inter_preimage hpos (S.chainDom_open n)
  convert h using 1
  ext w
  simp [opDom]

theorem opValue_analytic (n : ℕ) : AnalyticOnNhd ℝ (S.opValue n) (S.opDom n) := by
  intro w hw
  exact analyticAt_rexp.comp (AnalyticAt.comp (g := S.total n) (S.total_analytic n _ hw.2)
    (startStep_analytic n hw.1))

/-- Closed bounds on the coefficient and the profiles of a step. -/
def StepBounds (B₁ εc : ℝ) (q : ClockPar r k) : Prop :=
  |cpInc q| ≤ B₁ ∧ ∀ j, |cpStart q j| ≤ εc

theorem isClosed_stepBounds (B₁ εc : ℝ) : IsClosed {q : ClockPar r k | StepBounds B₁ εc q} := by
  have h1 : IsClosed {q : ClockPar r k | |cpInc q| ≤ B₁} :=
    isClosed_le ((continuous_apply _).abs) continuous_const
  have h2 : IsClosed {q : ClockPar r k | ∀ j, |cpStart q j| ≤ εc} := by
    have : {q : ClockPar r k | ∀ j, |cpStart q j| ≤ εc} =
        ⋂ j, {q | |cpStart q j| ≤ εc} := by ext q; simp
    rw [this]
    exact isClosed_iInter fun j => isClosed_le ((continuous_apply _).abs) continuous_const
  exact h1.inter h2

/-- Bounded steps with a short length and an ordinary block near the centers
are admitted. -/
theorem params_of_bounds {B₁ εc : ℝ} {q : ClockPar r k} (hb : StepBounds B₁ εc q)
    (hl : |cpRatio q| ≤ 1)
    (hB : |cpRatio q| * B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound < 1 / 2)
    (hε : ∀ j, εc * Real.exp (2 * |S.a j| + 2 * |S.β j|) < S.radius / 2)
    (hO : cpOrd q ∈ closure S.ordSet) : q ∈ S.params := by
  refine ⟨?_, ?_, fun j => ?_⟩
  · obtain ⟨O, hO', hd⟩ := Metric.mem_closure_iff.mp hO (S.radius / 2) (by linarith [S.radius_pos])
    exact ⟨O, hO', by rw [← dist_eq_norm]; exact hd⟩
  · have hB0 := S.field.bound_positive
    have hB₁ : 0 ≤ B₁ := le_trans (abs_nonneg _) hb.1
    have hE : Real.exp (2 * |cpRatio q| + 2 * |S.e|) ≤ Real.exp (2 + 2 * |S.e|) :=
      Real.exp_le_exp.mpr (by linarith)
    calc |cpRatio q| * |cpInc q| * Real.exp (2 * |cpRatio q| + 2 * |S.e|) * S.field.bound
        ≤ |cpRatio q| * B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound := by
          have h1 : |cpRatio q| * |cpInc q| ≤ |cpRatio q| * B₁ :=
            mul_le_mul_of_nonneg_left hb.1 (abs_nonneg _)
          have h2 := mul_le_mul h1 hE (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_right h2 hB0.le
      _ < 1 / 2 := hB
  · have hexp : Real.exp (2 * |S.a j| * |cpRatio q| + 2 * |S.β j|) ≤
        Real.exp (2 * |S.a j| + 2 * |S.β j|) := by
      apply Real.exp_le_exp.mpr
      have : |S.a j| * |cpRatio q| ≤ |S.a j| := by
        calc |S.a j| * |cpRatio q| ≤ |S.a j| * 1 := by gcongr
          _ = |S.a j| := mul_one _
      linarith
    calc |cpStart q j| * Real.exp (2 * |S.a j| * |cpRatio q| + 2 * |S.β j|)
        ≤ εc * Real.exp (2 * |S.a j| + 2 * |S.β j|) :=
          mul_le_mul (hb.2 j) hexp (Real.exp_pos _).le (le_trans (abs_nonneg _) (hb.2 j))
      _ < S.radius / 2 := hε j

/-- The base box of short-passage arguments. -/
def baseBox (Λ B εc M : ℝ) : Set (ClockPar r k) :=
  {w | |cpInc w| ≤ B ∧ Real.exp (-Λ) ≤ cpRatio w ∧ cpRatio w ≤ Real.exp Λ ∧
    (∀ j, |cpStart w j| ≤ εc) ∧ cpOrd w ∈ closure S.ordSet ∧ ‖cpOrd w‖ ≤ M}

/-- Arguments whose first `i` steps satisfy the closed bounds. -/
def boundSet (n : ℕ) (Λ B B₁ εc M : ℝ) : ℕ → Set (ClockPar r k)
  | 0 => S.baseBox Λ B εc M
  | i + 1 => boundSet n Λ B B₁ εc M i ∩ {w | StepBounds B₁ εc (S.seq (startStep n w) i)}

variable {n : ℕ} {Λ B B₁ εc M : ℝ}

theorem boundSet_sub_base : ∀ i, S.boundSet n Λ B B₁ εc M i ⊆ S.baseBox Λ B εc M
  | 0 => le_rfl
  | i + 1 => fun _ hw => boundSet_sub_base i hw.1

theorem boundSet_bounds : ∀ i, ∀ w ∈ S.boundSet n Λ B B₁ εc M i, ∀ j < i,
    StepBounds B₁ εc (S.seq (startStep n w) j)
  | 0 => fun _ _ j hj => absurd hj (Nat.not_lt_zero j)
  | i + 1 => fun w hw j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact boundSet_bounds i w hw.1 j h
    · rw [h]; exact hw.2

/-- Under the step conditions, bounded arguments have admitted steps. -/
theorem boundSet_params (hn : 0 < n) (hΛn : Λ ≤ n)
    (hB : Λ / n * B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound < 1 / 2)
    (hε : ∀ j, εc * Real.exp (2 * |S.a j| + 2 * |S.β j|) < S.radius / 2)
    (i : ℕ) (w : ClockPar r k) (hw : w ∈ S.boundSet n Λ B B₁ εc M i) :
    ∀ j < i, S.seq (startStep n w) j ∈ S.params := by
  intro j hj
  have hbase := S.boundSet_sub_base i hw
  obtain ⟨hr, hο⟩ := S.seq_ratio_ord (startStep n w) j
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hρ : 0 < cpRatio w := lt_of_lt_of_le (Real.exp_pos _) hbase.2.1
  have hlog : |Real.log (cpRatio w)| ≤ Λ := by
    rw [abs_le]
    constructor
    · have := Real.log_le_log (Real.exp_pos _) hbase.2.1
      rwa [Real.log_exp] at this
    · have := Real.log_le_log hρ hbase.2.2.1
      rwa [Real.log_exp] at this
  have hrat : |cpRatio (S.seq (startStep n w) j)| ≤ Λ / n := by
    rw [hr]
    simp only [startStep, cpRatio_clockPar, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right hlog hnR.le
  have hΛ0 : 0 ≤ Λ := le_trans (abs_nonneg _) hlog
  apply S.params_of_bounds (S.boundSet_bounds i w hw j hj)
  · exact le_trans hrat (by rw [div_le_one hnR]; exact hΛn)
  · have hB0 := S.field.bound_positive
    have hB₁ : 0 ≤ B₁ := le_trans (abs_nonneg _) (S.boundSet_bounds i w hw j hj).1
    calc |cpRatio (S.seq (startStep n w) j)| * B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound
        ≤ Λ / n * B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound := by gcongr
      _ < 1 / 2 := hB
  · exact hε
  · rw [hο]; simp only [startStep, cpOrd_clockPar]; exact hbase.2.2.2.2.1

theorem isClosed_baseBox : IsClosed (S.baseBox Λ B εc M) := by
  have hc4 : Continuous (fun q : ClockPar r k => cpOrd q) :=
    continuous_pi fun l => continuous_apply _
  have h1 : IsClosed {w : ClockPar r k | |cpInc w| ≤ B} :=
    isClosed_le ((continuous_apply _).abs) continuous_const
  have h2 : IsClosed {w : ClockPar r k | Real.exp (-Λ) ≤ cpRatio w} :=
    isClosed_le continuous_const (continuous_apply _)
  have h3 : IsClosed {w : ClockPar r k | cpRatio w ≤ Real.exp Λ} :=
    isClosed_le (continuous_apply _) continuous_const
  have h4 : IsClosed {w : ClockPar r k | ∀ j, |cpStart w j| ≤ εc} := by
    have : {w : ClockPar r k | ∀ j, |cpStart w j| ≤ εc} = ⋂ j, {w | |cpStart w j| ≤ εc} := by
      ext w; simp
    rw [this]
    exact isClosed_iInter fun j => isClosed_le ((continuous_apply _).abs) continuous_const
  have h5 : IsClosed {w : ClockPar r k | cpOrd w ∈ closure S.ordSet} :=
    isClosed_closure.preimage hc4
  have h6 : IsClosed {w : ClockPar r k | ‖cpOrd w‖ ≤ M} :=
    isClosed_le hc4.norm continuous_const
  have : S.baseBox Λ B εc M = {w : ClockPar r k | |cpInc w| ≤ B} ∩
      ({w | Real.exp (-Λ) ≤ cpRatio w} ∩ ({w | cpRatio w ≤ Real.exp Λ} ∩
        ({w | ∀ j, |cpStart w j| ≤ εc} ∩ ({w | cpOrd w ∈ closure S.ordSet} ∩
          {w | ‖cpOrd w‖ ≤ M})))) := by
    ext w; simp [baseBox]
  rw [this]
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

theorem isClosed_boundSet (hn : 0 < n) (hΛn : Λ ≤ n)
    (hB : Λ / n * B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound < 1 / 2)
    (hε : ∀ j, εc * Real.exp (2 * |S.a j| + 2 * |S.β j|) < S.radius / 2) :
    ∀ i, IsClosed (S.boundSet n Λ B B₁ εc M i)
  | 0 => S.isClosed_baseBox
  | i + 1 => by
    have ih := isClosed_boundSet hn hΛn hB hε i
    have hc : ContinuousOn (fun w => S.seq (startStep n w) i) (S.boundSet n Λ B B₁ εc M i) := by
      intro w hw
      have hρ : 0 < cpRatio w :=
        lt_of_lt_of_le (Real.exp_pos _) (S.boundSet_sub_base i hw).2.1
      have hpar := S.boundSet_params hn hΛn hB hε i w hw
      have hs : ∀ j < i, S.seq (startStep n w) j ∈ S.params := hpar
      exact (AnalyticAt.comp (g := fun q => S.seq q i) (S.seq_analytic i _ hs)
        (startStep_analytic n hρ)).continuousAt.continuousWithinAt
    exact hc.preimage_isClosed_of_isClosed ih (isClosed_stepBounds B₁ εc)

theorem isCompact_boundSet (hn : 0 < n) (hΛn : Λ ≤ n)
    (hB : Λ / n * B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound < 1 / 2)
    (hε : ∀ j, εc * Real.exp (2 * |S.a j| + 2 * |S.β j|) < S.radius / 2) (i : ℕ) :
    IsCompact (S.boundSet n Λ B B₁ εc M i) := by
  apply Metric.isCompact_of_isClosed_isBounded (S.isClosed_boundSet hn hΛn hB hε i)
  apply (Metric.isBounded_closedBall (x := (0 : ClockPar r k))
    (r := max B (max (Real.exp Λ) (max |εc| M)))).subset
  intro w hw
  obtain ⟨h1, -, h3, h4, -, h6⟩ := S.boundSet_sub_base i hw
  have hρ : 0 < cpRatio w := lt_of_lt_of_le (Real.exp_pos _) (S.boundSet_sub_base i hw).2.1
  rw [mem_closedBall, dist_zero_right]
  have hM : 0 ≤ max B (max (Real.exp Λ) (max |εc| M)) :=
    le_trans (abs_nonneg _) (le_trans h1 (le_max_left _ _))
  refine (pi_norm_le_iff_of_nonneg hM).mpr fun idx => ?_
  rw [Real.norm_eq_abs]
  refine Fin.addCases (fun m => ?_) (fun l => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun j => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · have hm : m = 0 := Subsingleton.elim _ _
        subst hm
        exact le_trans h1 (le_max_left _ _)
      · have hm : m = 0 := Subsingleton.elim _ _
        subst hm
        have : |w (Fin.castAdd k (Fin.castAdd r (Fin.natAdd 1 (0 : Fin 1))))| ≤ Real.exp Λ := by
          have h' : w (Fin.castAdd k (Fin.castAdd r (Fin.natAdd 1 (0 : Fin 1)))) = cpRatio w := rfl
          rw [h', abs_of_pos hρ]; exact h3
        exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
    · have : |w (Fin.castAdd k (Fin.natAdd (1 + 1) j))| ≤ |εc| :=
        le_trans (h4 j) (le_abs_self _)
      exact le_trans this (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
  · have : |w (Fin.natAdd (1 + 1 + r) l)| ≤ M := by
      have h' := norm_le_pi_norm (cpOrd w) l
      rw [Real.norm_eq_abs] at h'
      exact le_trans h' h6
    exact le_trans this (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _)))

theorem boundSet_sub_opDom (hn : 0 < n) (hΛn : Λ ≤ n)
    (hB : Λ / n * B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound < 1 / 2)
    (hε : ∀ j, εc * Real.exp (2 * |S.a j| + 2 * |S.β j|) < S.radius / 2) :
    S.boundSet n Λ B B₁ εc M n ⊆ S.opDom n := fun w hw =>
  ⟨lt_of_lt_of_le (Real.exp_pos _) (S.boundSet_sub_base n hw).2.1,
    S.boundSet_params hn hΛn hB hε n w hw⟩

end StepData

end Hilbert16.PowerAnnuli

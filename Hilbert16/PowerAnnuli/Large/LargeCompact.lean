import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.PowerAnnuli.Large.ProdStep
import Hilbert16.PowerAnnuli.Short.ShortCompact
import Hilbert16.PowerAnnuli.Short.StepFlow
/-!
# The compact set of large-weight arguments

The arguments of a large-weight passage are the signed weight increment
`p = A (T_R - T_L)`, the clock ratio `ρ = T_R / T_L`, the left profiles and
the ordinary block. The left coefficient times the logarithmic length is
`p · log ρ / (ρ - 1)`, real analytic in `(p, ρ)` for `ρ > 0`; the chain of `n`
product steps of length `log ρ / n` gives the transfer
`Φ(p, ρ, X, O) = exp(total)`, real analytic on the open set of positive ratios
whose chains are admitted. Closed bounds on the arguments and on the products
and profiles at all step starts cut out a compact set inside that open set.
Source: 10-terminal.tex:76-95, 519-530.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

/-- The slope `log ρ / (ρ - 1)` of the logarithm at one, extended by `1` at
`ρ = 1`. -/
def logSlope (ρ : ℝ) : ℝ := dslope Real.log 1 ρ

theorem sub_one_mul_logSlope (ρ : ℝ) : (ρ - 1) * logSlope ρ = Real.log ρ := by
  have h := sub_smul_dslope Real.log 1 ρ
  rw [Real.log_one, sub_zero, smul_eq_mul] at h
  exact h

theorem analyticAt_logSlope {ρ : ℝ} (hρ : 0 < ρ) : AnalyticAt ℝ logSlope ρ := by
  by_cases h1 : ρ = 1
  · subst h1
    obtain ⟨p, hp⟩ := analyticAt_log (x := (1 : ℝ)) one_pos
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have hne : ∀ᶠ x in 𝓝 ρ, x ≠ 1 := isOpen_ne.mem_nhds h1
    have heq : (fun x : ℝ => (x - 1)⁻¹ * (Real.log x - Real.log 1)) =ᶠ[𝓝 ρ] logSlope := by
      filter_upwards [hne] with x hx
      simp only [logSlope, dslope_of_ne _ hx, slope, vsub_eq_sub, smul_eq_mul]
    refine AnalyticAt.congr ?_ heq
    exact ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr h1)).mul
      ((analyticAt_log hρ).sub analyticAt_const)

variable {r k : ℕ}

namespace StepData

variable (S : StepData r k)

/-- The first product step of the chain of a large-weight argument
`(p, ρ, X, O)`: product `p · log ρ / ((ρ - 1) n)`, length `log ρ / n`. -/
def pstartStep (n : ℕ) (w : ClockPar r k) : ClockPar r k :=
  clockPar (cpInc w * logSlope (cpRatio w) / n) (Real.log (cpRatio w) / n) (cpStart w) (cpOrd w)

/-- Large-weight arguments with positive ratio and admitted chain. -/
def popDom (n : ℕ) : Set (ClockPar r k) :=
  {w | 0 < cpRatio w ∧ pstartStep n w ∈ S.pchainDom n}

/-- The large-weight transfer: the state ratio `u_R / u_L`. -/
def popValue (n : ℕ) (w : ClockPar r k) : ℝ := Real.exp (S.ptotal n (pstartStep n w))

theorem pstartStep_analytic (n : ℕ) {w : ClockPar r k} (hw : 0 < cpRatio w) :
    AnalyticAt ℝ (pstartStep n) w := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m => ?_) (fun l => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun j => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · have hm : m = 0 := Subsingleton.elim _ _
        subst hm
        simp only [pstartStep, clockPar, Fin.append_left]
        exact ((cpInc_analytic w).mul
          (AnalyticAt.comp (g := logSlope) (analyticAt_logSlope hw) (cpRatio_analytic w))).div_const
      · have hm : m = 0 := Subsingleton.elim _ _
        subst hm
        simp only [pstartStep, clockPar, Fin.append_left, Fin.append_right]
        exact ((analyticAt_log hw).comp (cpRatio_analytic w)).div_const
    · simp only [pstartStep, clockPar, Fin.append_left, Fin.append_right]
      exact cpStart_coord_analytic j w
  · simp only [pstartStep, clockPar, Fin.append_right]
    exact cpOrd_coord_analytic l w

theorem popDom_open (n : ℕ) : IsOpen (S.popDom n) := by
  have hpos : IsOpen {w : ClockPar r k | 0 < cpRatio w} :=
    isOpen_lt continuous_const (continuous_apply _)
  have hc : ContinuousOn (pstartStep n) {w : ClockPar r k | 0 < cpRatio w} := fun w hw =>
    (pstartStep_analytic n hw).continuousAt.continuousWithinAt
  have h := hc.isOpen_inter_preimage hpos (S.pchainDom_open n)
  convert h using 1
  ext w
  simp [popDom]

theorem popValue_analytic (n : ℕ) : AnalyticOnNhd ℝ (S.popValue n) (S.popDom n) := by
  intro w hw
  exact analyticAt_rexp.comp (AnalyticAt.comp (g := S.ptotal n) (S.ptotal_analytic n _ hw.2)
    (pstartStep_analytic n hw.1))

/-- Bounded steps with a short length and an ordinary block near the centers
are admitted. -/
theorem pparams_of_bounds {B₁ εc : ℝ} {q : ClockPar r k} (hb : StepBounds B₁ εc q)
    (hl : |cpRatio q| ≤ 1)
    (hB : B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound < 1 / 2)
    (hε : ∀ j, εc * Real.exp (2 * |S.a j| + 2 * |S.β j|) < S.radius / 2)
    (hO : cpOrd q ∈ closure S.ordSet) : q ∈ S.pparams := by
  refine ⟨?_, ?_, fun j => ?_⟩
  · obtain ⟨O, hO', hd⟩ := Metric.mem_closure_iff.mp hO (S.radius / 2) (by linarith [S.radius_pos])
    exact ⟨O, hO', by rw [← dist_eq_norm]; exact hd⟩
  · have hB0 := S.field.bound_positive
    have hE : Real.exp (2 * |cpRatio q| + 2 * |S.e|) ≤ Real.exp (2 + 2 * |S.e|) :=
      Real.exp_le_exp.mpr (by linarith)
    calc |cpInc q| * Real.exp (2 * |cpRatio q| + 2 * |S.e|) * S.field.bound
        ≤ B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound := by
          have h2 := mul_le_mul hb.1 hE (Real.exp_pos _).le (le_trans (abs_nonneg _) hb.1)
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

/-- Arguments whose first `i` steps satisfy the closed bounds. -/
def pboundSet (n : ℕ) (Λ B B₁ εc M : ℝ) : ℕ → Set (ClockPar r k)
  | 0 => S.baseBox Λ B εc M
  | i + 1 => pboundSet n Λ B B₁ εc M i ∩ {w | StepBounds B₁ εc (S.pseq (pstartStep n w) i)}

variable {n : ℕ} {Λ B B₁ εc M : ℝ}

theorem pboundSet_sub_base : ∀ i, S.pboundSet n Λ B B₁ εc M i ⊆ S.baseBox Λ B εc M
  | 0 => le_rfl
  | i + 1 => fun _ hw => pboundSet_sub_base i hw.1

theorem pboundSet_bounds : ∀ i, ∀ w ∈ S.pboundSet n Λ B B₁ εc M i, ∀ j < i,
    StepBounds B₁ εc (S.pseq (pstartStep n w) j)
  | 0 => fun _ _ j hj => absurd hj (Nat.not_lt_zero j)
  | i + 1 => fun w hw j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact pboundSet_bounds i w hw.1 j h
    · rw [h]; exact hw.2

/-- Under the step conditions, bounded arguments have admitted steps. -/
theorem pboundSet_params (hn : 0 < n) (hΛn : Λ ≤ n)
    (hB : B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound < 1 / 2)
    (hε : ∀ j, εc * Real.exp (2 * |S.a j| + 2 * |S.β j|) < S.radius / 2)
    (i : ℕ) (w : ClockPar r k) (hw : w ∈ S.pboundSet n Λ B B₁ εc M i) :
    ∀ j < i, S.pseq (pstartStep n w) j ∈ S.pparams := by
  intro j hj
  have hbase := S.pboundSet_sub_base i hw
  obtain ⟨hr, hο⟩ := S.pseq_ratio_ord (pstartStep n w) j
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hρ : 0 < cpRatio w := lt_of_lt_of_le (Real.exp_pos _) hbase.2.1
  have hlog : |Real.log (cpRatio w)| ≤ Λ := by
    rw [abs_le]
    constructor
    · have := Real.log_le_log (Real.exp_pos _) hbase.2.1
      rwa [Real.log_exp] at this
    · have := Real.log_le_log hρ hbase.2.2.1
      rwa [Real.log_exp] at this
  have hrat : |cpRatio (S.pseq (pstartStep n w) j)| ≤ Λ / n := by
    rw [hr]
    simp only [pstartStep, cpRatio_clockPar, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right hlog hnR.le
  have hΛ0 : 0 ≤ Λ := le_trans (abs_nonneg _) hlog
  apply S.pparams_of_bounds (S.pboundSet_bounds i w hw j hj)
  · exact le_trans hrat (by rw [div_le_one hnR]; exact hΛn)
  · exact hB
  · exact hε
  · rw [hο]; simp only [pstartStep, cpOrd_clockPar]; exact hbase.2.2.2.2.1

theorem isClosed_pboundSet (hn : 0 < n) (hΛn : Λ ≤ n)
    (hB : B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound < 1 / 2)
    (hε : ∀ j, εc * Real.exp (2 * |S.a j| + 2 * |S.β j|) < S.radius / 2) :
    ∀ i, IsClosed (S.pboundSet n Λ B B₁ εc M i)
  | 0 => S.isClosed_baseBox
  | i + 1 => by
    have ih := isClosed_pboundSet hn hΛn hB hε i
    have hc : ContinuousOn (fun w => S.pseq (pstartStep n w) i) (S.pboundSet n Λ B B₁ εc M i) := by
      intro w hw
      have hρ : 0 < cpRatio w :=
        lt_of_lt_of_le (Real.exp_pos _) (S.pboundSet_sub_base i hw).2.1
      have hpar := S.pboundSet_params hn hΛn hB hε i w hw
      have hs : ∀ j < i, S.pseq (pstartStep n w) j ∈ S.pparams := hpar
      exact (AnalyticAt.comp (g := fun q => S.pseq q i) (S.pseq_analytic i _ hs)
        (pstartStep_analytic n hρ)).continuousAt.continuousWithinAt
    exact hc.preimage_isClosed_of_isClosed ih (isClosed_stepBounds B₁ εc)

theorem isCompact_pboundSet (hn : 0 < n) (hΛn : Λ ≤ n)
    (hB : B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound < 1 / 2)
    (hε : ∀ j, εc * Real.exp (2 * |S.a j| + 2 * |S.β j|) < S.radius / 2) (i : ℕ) :
    IsCompact (S.pboundSet n Λ B B₁ εc M i) := by
  apply Metric.isCompact_of_isClosed_isBounded (S.isClosed_pboundSet hn hΛn hB hε i)
  apply (Metric.isBounded_closedBall (x := (0 : ClockPar r k))
    (r := max B (max (Real.exp Λ) (max |εc| M)))).subset
  intro w hw
  obtain ⟨h1, -, h3, h4, -, h6⟩ := S.pboundSet_sub_base i hw
  have hρ : 0 < cpRatio w := lt_of_lt_of_le (Real.exp_pos _) (S.pboundSet_sub_base i hw).2.1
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

theorem pboundSet_sub_popDom (hn : 0 < n) (hΛn : Λ ≤ n)
    (hB : B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound < 1 / 2)
    (hε : ∀ j, εc * Real.exp (2 * |S.a j| + 2 * |S.β j|) < S.radius / 2) :
    S.pboundSet n Λ B B₁ εc M n ⊆ S.popDom n := fun w hw =>
  ⟨lt_of_lt_of_le (Real.exp_pos _) (S.pboundSet_sub_base n hw).2.1,
    S.pboundSet_params hn hΛn hB hε n w hw⟩

end StepData

end Hilbert16.PowerAnnuli

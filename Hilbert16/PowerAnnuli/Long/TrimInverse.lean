import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.PowerAnnuli.Long.StepRev
import Hilbert16.PowerAnnuli.Short.ShortCompact
import Hilbert16.PowerAnnuli.Short.StepChain
import Hilbert16.PowerAnnuli.Short.StepFlow
/-!
# The backward trim is a local diffeomorphism of the logarithmic state

For a fixed logarithmic clock `l`, field block and clock ratio `c`, the trim
from the logarithmic state `v` is `Φ(v) = v + total(chain(v))`, the chain
normalized at `v`. The reversed chain from the parameters after `n` steps is
the trim from `Φ(v)` with the inverse ratio, so the trim with ratio `c⁻¹` from
the shifted clock `l + log c` inverts `Φ` near every point where both chains
are admitted. Hence `Φ` has nonzero derivative there.
Source: 10-terminal.tex:764-844.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {r k : ℕ}

namespace StepData

variable (S : StepData r k)

/-- Packed trim parameters at logarithmic clock `l` and state `v`. -/
def trimPar (B : ℝ) (χ : Space r) (O : Space k) (l v c : ℝ) : ClockPar r k :=
  clockPar (B * Real.exp (l + S.e * v)) c (fun j => χ j * Real.exp (S.a j * l + S.β j * v)) O

/-- The trim from the logarithmic state `v`. -/
def trimMap (n : ℕ) (B : ℝ) (χ : Space r) (O : Space k) (l c v : ℝ) : ℝ :=
  v + S.total n (startStep n (S.trimPar B χ O l v c))

theorem trimPar_analytic (B : ℝ) (χ : Space r) (O : Space k) (l c v : ℝ) :
    AnalyticAt ℝ (fun v => S.trimPar B χ O l v c) v := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m => ?_) (fun l' => ?_) idx
  · refine Fin.addCases (fun m => ?_) (fun j => ?_) m
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · simp only [trimPar, clockPar, Fin.append_left]
        exact analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_const.add
          (analyticAt_const.mul analyticAt_id)))
      · simp only [trimPar, clockPar, Fin.append_left, Fin.append_right]
        exact analyticAt_const
    · simp only [trimPar, clockPar, Fin.append_left, Fin.append_right]
      exact analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_const.add
        (analyticAt_const.mul analyticAt_id)))
  · simp only [trimPar, clockPar, Fin.append_right]
    exact analyticAt_const

theorem startStep_trimPar_analytic (n : ℕ) (B : ℝ) (χ : Space r) (O : Space k) (l : ℝ) {c : ℝ}
    (hc : 0 < c) (v : ℝ) :
    AnalyticAt ℝ (fun v => startStep n (S.trimPar B χ O l v c)) v :=
  AnalyticAt.comp (g := startStep n) (startStep_analytic n (by simp [trimPar, hc]))
    (S.trimPar_analytic B χ O l c v)

/-- The parameters after `n` steps of a trim chain, with negated step length,
are the trim parameters at the end with the inverse ratio. -/
theorem flip_seq_trimPar {n : ℕ} (hn : 0 < n) (B : ℝ) (χ : Space r) (O : Space k)
    (l v : ℝ) {c : ℝ} (hc : 0 < c) :
    flipPar (S.seq (startStep n (S.trimPar B χ O l v c)) n) =
      startStep n (S.trimPar B χ O (l + Real.log c) (S.trimMap n B χ O l c v) c⁻¹) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.seq_formula (startStep n (S.trimPar B χ O l v c)) n
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr : cpRatio (startStep n (S.trimPar B χ O l v c)) = Real.log c / n := by
    simp [startStep, trimPar]
  have hnr : (n : ℝ) * (Real.log c / n) = Real.log c := by field_simp
  apply clockPar_ext
  · rw [cpInc_flipPar, h1, hr, hnr]
    simp only [startStep, trimPar, cpInc_clockPar, trimMap]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [cpRatio_flipPar, h2, hr]
    simp only [startStep, trimPar, cpRatio_clockPar, Real.log_inv]
    ring
  · rw [cpStart_flipPar, h3, hr, hnr]
    funext j
    simp only [startStep, trimPar, cpStart_clockPar, trimMap]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · rw [cpOrd_flipPar, h4]
    simp [startStep, trimPar]

/-- The trim inverts on the admitted neighborhood. -/
theorem trimMap_inverse {n : ℕ} (hn : 0 < n) (B : ℝ) (χ : Space r) (O : Space k)
    (l v : ℝ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ i ≤ n, S.seq (startStep n (S.trimPar B χ O l v c)) i ∈ S.params) :
    startStep n (S.trimPar B χ O (l + Real.log c) (S.trimMap n B χ O l c v) c⁻¹) ∈ S.chainDom n ∧
      S.trimMap n B χ O (l + Real.log c) c⁻¹ (S.trimMap n B χ O l c v) = v := by
  obtain ⟨hdom, htot⟩ := S.total_flip n _ hq
  rw [S.flip_seq_trimPar hn B χ O l v hc] at hdom htot
  refine ⟨hdom, ?_⟩
  show S.trimMap n B χ O l c v + S.total n _ = v
  rw [htot]
  simp only [trimMap]
  ring

/-- The trim has nonzero derivative where its chain and the parameters after
`n` steps are admitted. -/
theorem trimMap_hasDerivAt_ne {n : ℕ} (hn : 0 < n) (B : ℝ) (χ : Space r) (O : Space k)
    (l v₀ : ℝ) {c : ℝ} (hc : 0 < c)
    (hq : ∀ i ≤ n, S.seq (startStep n (S.trimPar B χ O l v₀ c)) i ∈ S.params) :
    ∃ d : ℝ, HasDerivAt (S.trimMap n B χ O l c) d v₀ ∧ d ≠ 0 := by
  set q : ℝ → ClockPar r k := fun v => startStep n (S.trimPar B χ O l v c) with hqdef
  have hqan : ∀ v, AnalyticAt ℝ q v := fun v => S.startStep_trimPar_analytic n B χ O l hc v
  have hdom0 : q v₀ ∈ S.chainDom n := fun i hi => hq i hi.le
  have hΦan : ∀ v, q v ∈ S.chainDom n → AnalyticAt ℝ (S.trimMap n B χ O l c) v := fun v hv =>
    analyticAt_id.add (AnalyticAt.comp (g := S.total n) (S.total_analytic n _ hv) (hqan v))
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  set w₀ := S.trimMap n B χ O l c v₀ with hw₀
  obtain ⟨hdom', -⟩ := S.trimMap_inverse hn B χ O l v₀ hc hq
  have hΨan : AnalyticAt ℝ (S.trimMap n B χ O (l + Real.log c) c⁻¹) w₀ :=
    analyticAt_id.add (AnalyticAt.comp (g := S.total n) (S.total_analytic n _ hdom')
      (S.startStep_trimPar_analytic n B χ O _ hcinv w₀))
  have h1 := hΦan v₀ hdom0
  -- the admitted neighborhood
  have hU : ∀ᶠ v in 𝓝 v₀, ∀ i ≤ n, S.seq (q v) i ∈ S.params := by
    have hA : ∀ᶠ v in 𝓝 v₀, q v ∈ S.chainDom n :=
      (hqan v₀).continuousAt.preimage_mem_nhds ((S.chainDom_open n).mem_nhds hdom0)
    have hsc : ContinuousAt (fun v => S.seq (q v) n) v₀ :=
      (AnalyticAt.comp (g := fun q => S.seq q n) (S.seq_analytic n _ hdom0) (hqan v₀)).continuousAt
    have hB : ∀ᶠ v in 𝓝 v₀, S.seq (q v) n ∈ S.params :=
      hsc.preimage_mem_nhds (S.params_open.mem_nhds (hq n le_rfl))
    filter_upwards [hA, hB] with v hv hv'
    intro i hi
    rcases Nat.lt_or_ge i n with h | h
    · exact hv i h
    · rw [le_antisymm hi h]; exact hv'
  have hev : ∀ᶠ v in 𝓝 v₀, S.trimMap n B χ O (l + Real.log c) c⁻¹ (S.trimMap n B χ O l c v) = v := by
    filter_upwards [hU] with v hv
    exact (S.trimMap_inverse hn B χ O l v hc hv).2
  refine ⟨deriv (S.trimMap n B χ O l c) v₀, h1.differentiableAt.hasDerivAt, ?_⟩
  intro h0
  have hcomp : HasDerivAt (fun v => S.trimMap n B χ O (l + Real.log c) c⁻¹ (S.trimMap n B χ O l c v))
      (deriv (S.trimMap n B χ O (l + Real.log c) c⁻¹) w₀ * deriv (S.trimMap n B χ O l c) v₀) v₀ :=
    (show HasDerivAt (S.trimMap n B χ O (l + Real.log c) c⁻¹)
      (deriv (S.trimMap n B χ O (l + Real.log c) c⁻¹) w₀) (S.trimMap n B χ O l c v₀) from
        hΨan.differentiableAt.hasDerivAt).comp v₀ h1.differentiableAt.hasDerivAt
  have hid : HasDerivAt (fun v => S.trimMap n B χ O (l + Real.log c) c⁻¹ (S.trimMap n B χ O l c v))
      1 v₀ := (hasDerivAt_id v₀).congr_of_eventuallyEq hev
  have := hcomp.unique hid
  rw [h0, mul_zero] at this
  exact zero_ne_one this

end StepData

#print axioms StepData.trimMap_hasDerivAt_ne

end Hilbert16.PowerAnnuli

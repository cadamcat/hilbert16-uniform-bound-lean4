import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Pending.SubarcLogBetween
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortCompact
import Hilbert16.PowerAnnuli.Short.StepChain
import Hilbert16.PowerAnnuli.Short.StepFlow
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.L3Cell
/-!
# Realized arguments of short passages

For a subarc of bounded logarithmic length, bounded left coefficient and
bounded state ratio, the coefficient stays below `B e^{Λ + |m-1| log R}` and
the profiles below the tolerance at every point. Hence its argument (left
coefficient, clock ratio, left profiles, ordinary block) lies in the compact
bound set of `n` steps, and the short-passage transfer of that argument is the
actual state ratio.
Source: 10-terminal.tex:76-95, 160-194.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- The short-passage argument of a subarc. -/
def shortArg (N : AnnulusData P ε) (V : PolynomialVectorField) (zL zR : Plane) :
    ClockPar N.profiles.count N.factor.ordinaryCount :=
  clockPar (coefAt N V zL) (clockAt P V zR / clockAt P V zL) (profAt N V zL)
    (N.factor.ordinary (A.parameter V))

@[simp] theorem cpInc_pointStep (N : AnnulusData P ε) (V : PolynomialVectorField) (ℓ : ℝ)
    (z : Plane) : cpInc (pointStep N V ℓ z) = coefAt N V z := cpInc_clockPar _ _ _ _
@[simp] theorem cpRatio_pointStep (N : AnnulusData P ε) (V : PolynomialVectorField) (ℓ : ℝ)
    (z : Plane) : cpRatio (pointStep N V ℓ z) = ℓ := cpRatio_clockPar _ _ _ _
@[simp] theorem cpStart_pointStep (N : AnnulusData P ε) (V : PolynomialVectorField) (ℓ : ℝ)
    (z : Plane) : cpStart (pointStep N V ℓ z) = profAt N V z := cpStart_clockPar _ _ _ _
@[simp] theorem cpOrd_pointStep (N : AnnulusData P ε) (V : PolynomialVectorField) (ℓ : ℝ)
    (z : Plane) : cpOrd (pointStep N V ℓ z) = N.factor.ordinary (A.parameter V) :=
  cpOrd_clockPar _ _ _ _

theorem mem_boundSet_of {r k : ℕ} (S : StepData r k) {n : ℕ} {Λ B B₁ εc M : ℝ}
    {w : ClockPar r k} (hw : w ∈ S.baseBox Λ B εc M)
    (hs : ∀ i < n, StepData.StepBounds B₁ εc (S.seq (StepData.startStep n w) i)) :
    ∀ i ≤ n, w ∈ S.boundSet n Λ B B₁ εc M i
  | 0, _ => hw
  | i + 1, hi => ⟨mem_boundSet_of S hw hs i (by omega), hs i (by omega)⟩

theorem profAt_abs_lt (N : AnnulusData P ε) (V : PolynomialVectorField) (z : Plane)
    (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region) (j : Fin N.profiles.count) :
    |profAt N V z j| < ε := by
  have h := (N.bounds _ hz).1 j
  rw [append_castAdd_param] at h
  exact h

/-- Realized arguments of short subarcs: compact bound set and transfer. -/
theorem short_realized (N : AnnulusData P ε) (hc : N.clockPower = 1) (hε1 : ε ≤ 1)
    {Λ B R M : ℝ} (hR : 1 ≤ R)
    (hM : ∀ x ∈ P.region, ‖N.factor.ordinary (fun j => x (Fin.castAdd 2 j))‖ ≤ M)
    {n : ℕ} (hn : 0 < n) (hΛn : Λ ≤ n)
    (hB : Λ / n * (B * Real.exp (Λ + |(stepDataOf N).e| * Real.log R)) *
      Real.exp (2 + 2 * |(stepDataOf N).e|) * (stepDataOf N).field.bound < 1 / 2)
    (hεr : ∀ j, ε * Real.exp (2 * |(stepDataOf N).a j| + 2 * |(stepDataOf N).β j|) <
      (stepDataOf N).radius / 2)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) (hcl : ShortClass N Λ B R V curve start finish) :
    shortArg N V (curve start) (curve finish) ∈ (stepDataOf N).boundSet n Λ B
        (B * Real.exp (Λ + |(stepDataOf N).e| * Real.log R)) ε M n ∧
      (stepDataOf N).opValue n (shortArg N V (curve start) (curve finish)) =
        stateAt P V (curve finish) / stateAt P V (curve start) := by
  obtain ⟨hlen, hbs, -, hr1, hr2⟩ := hcl
  have hreg := h.admissible
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  set S := stepDataOf N with hS
  set B₁ := B * Real.exp (Λ + |S.e| * Real.log R) with hB₁
  set ℓ := Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start)) with hℓ
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hTs : 0 < clockAt P V (curve start) := P.positive_clock _ (hreg start hst)
  have hTf : 0 < clockAt P V (curve finish) := P.positive_clock _ (hreg finish hfi)
  have hUs : 0 < stateAt P V (curve start) := N.positive_state _ (hreg start hst)
  have hUf : 0 < stateAt P V (curve finish) := N.positive_state _ (hreg finish hfi)
  have hq : 0 < stateAt P V (curve finish) / stateAt P V (curve start) := div_pos hUf hUs
  have hlogR : |Real.log (stateAt P V (curve finish)) - Real.log (stateAt P V (curve start))| ≤
      Real.log R := by
    rw [← Real.log_div hUf.ne' hUs.ne', abs_le]
    constructor
    · have := Real.log_le_log (inv_pos.mpr (lt_of_lt_of_le one_pos hR)) hr1
      rw [Real.log_inv] at this; linarith
    · exact Real.log_le_log hq hr2
  have hΛ : |ℓ| ≤ Λ := hlen
  have hΛ0 : 0 ≤ Λ := le_trans (abs_nonneg _) hΛ
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hbs
  have hbounds : ∀ t ∈ Icc start finish, StepData.StepBounds B₁ ε (pointStep N V (ℓ / n) (curve t)) := by
    intro t ht
    obtain ⟨hθ, hv⟩ := subarc_log_between hε1 N hc V curve start finish h t ht
    refine ⟨?_, fun j => ?_⟩
    · rw [cpInc_pointStep, ← coef_shift_at N V (curve start) (curve t) (hreg start hst) (hreg t ht), abs_mul,
        abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul hbs _ (Real.exp_pos _).le hB0
      apply Real.exp_le_exp.mpr
      have h1 := le_abs_self (Real.log (clockAt P V (curve t)) - Real.log (clockAt P V (curve start)))
      have h2 : S.e * (Real.log (stateAt P V (curve t)) - Real.log (stateAt P V (curve start))) ≤
          |S.e| * Real.log R := by
        calc _ ≤ |S.e * (Real.log (stateAt P V (curve t)) - Real.log (stateAt P V (curve start)))| :=
              le_abs_self _
          _ = |S.e| * |Real.log (stateAt P V (curve t)) - Real.log (stateAt P V (curve start))| :=
              abs_mul _ _
          _ ≤ |S.e| * Real.log R := mul_le_mul_of_nonneg_left (hv.trans hlogR) (abs_nonneg _)
      linarith
    · rw [cpStart_pointStep]
      exact (profAt_abs_lt N V _ (hreg t ht) j).le
  have hpar : ∀ t ∈ Icc start finish, pointStep N V (ℓ / n) (curve t) ∈ S.params := by
    intro t ht
    apply S.params_of_bounds (hbounds t ht)
    · rw [cpRatio_pointStep, abs_div, Nat.abs_cast, div_le_one hnR]; linarith
    · rw [cpRatio_pointStep]
      have hfb := S.field.bound_positive
      have hB₁0 : 0 ≤ B₁ := by positivity
      calc |ℓ / n| * B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound
          ≤ Λ / n * B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound := by
            rw [abs_div, Nat.abs_cast]
            gcongr
        _ < 1 / 2 := hB
    · exact hεr
    · rw [cpOrd_pointStep]
      exact subset_closure ⟨_, hreg t ht, by rw [append_castAdd_param]⟩
  obtain ⟨hseq, hval⟩ := actual_total N hc V curve start finish h n hn hpar
  have hstart : StepData.startStep n (shortArg N V (curve start) (curve finish)) =
      pointStep N V (ℓ / n) (curve start) := by
    simp only [StepData.startStep, shortArg, pointStep, cpInc_clockPar, cpRatio_clockPar,
      cpStart_clockPar, cpOrd_clockPar]
    rw [Real.log_div hTf.ne' hTs.ne']
  refine ⟨mem_boundSet_of S ?_ (fun i hi => ?_) n le_rfl, ?_⟩
  · refine ⟨?_, ?_, ?_, fun j => ?_, ?_, ?_⟩
    · simpa [shortArg] using hbs
    · simp only [shortArg, cpRatio_clockPar]
      have := (abs_le.mp hΛ).1
      rw [← Real.exp_log (div_pos hTf hTs), Real.log_div hTf.ne' hTs.ne']
      exact Real.exp_le_exp.mpr this
    · simp only [shortArg, cpRatio_clockPar]
      have := (abs_le.mp hΛ).2
      rw [← Real.exp_log (div_pos hTf hTs), Real.log_div hTf.ne' hTs.ne']
      exact Real.exp_le_exp.mpr this
    · simp only [shortArg, cpStart_clockPar]
      exact (profAt_abs_lt N V _ (hreg start hst) j).le
    · simp only [shortArg, cpOrd_clockPar]
      exact subset_closure ⟨_, hreg start hst, by rw [append_castAdd_param]⟩
    · simp only [shortArg, cpOrd_clockPar]
      have := hM _ (hreg start hst)
      rwa [append_castAdd_param] at this
  · rw [hstart]
    obtain ⟨t, ht, heq⟩ := hseq i hi.le
    rw [heq]
    exact hbounds t ht
  · unfold StepData.opValue
    rw [hstart]
    exact hval

end Hilbert16.PowerAnnuli

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Inverse
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
import Hilbert16.TerminalAnnuli.LayerArgsFrom
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.MixedField
/-!
# One-rate letter branches of a straightening cell

Over a generalized atlas, with straightening data `T`, layer data `L` whose
slow count is the slow set's cardinal, and clock powers `aq`, the branch at
proposed endpoints computes the straightened slow amplitudes at the left end,
un-straightens them by the cell inverse, evaluates the orbit average there,
and forms the slope `p̂ = A / b̂`. The kernel arguments reuse
`layerArgsFrom` at `(ord, p̂, χ, θ_L, v_L, θ_R)`; the output is the normalized
displacement. Everything is analytic on the chart set where the inverse and
average points stay in their balls and the average does not vanish.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric
open scoped Topology Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {nL nR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)

/-- Straightened slow amplitudes at the left end. -/
def gYsL (y : Space (genParamCount G (k := k) (r := r) + 4)) : Space S0.card :=
  fun s => gchi y (L.I.τ (.inr (.inr s))) *
    Real.exp ((aq (L.I.τ (.inr (.inr s))) : ℝ) * gΘL i y +
      ((L.I.β (L.I.τ (.inr (.inr s)))) : ℝ) * gΥL i y)

/-- Un-straightened slow amplitudes at the left end. -/
def gXsL (y : Space (genParamCount G (k := k) (r := r) + 4)) : ComplexSpace S0.card :=
  T.Ψ (complexifyLinear k (gord y),
    complexifyLinear S0.card (gYsL G i L aq y))

/-- The orbit average at the proposed left end. -/
def gBhat (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  (straightAvg (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹)
    (Fin.append (complexifyLinear k (gord y))
      (gXsL G i T L aq y))).re

/-- The proposed slope. -/
def gPhat (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  gA y / gBhat G i T L aq y

/-- The one-rate kernel arguments of the branch. -/
def gBranch (y : Space (genParamCount G (k := k) (r := r) + 4)) : LayerPoint L.spec :=
  layerArgsFrom L aq (gord y) (gPhat G i T L aq y) (gchi y)
    (gΘL i y) (gΥL i y) (gΘR j y)

/-- The normalized output displacement of the branch. -/
def gOutput (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  gΥR j y - gΥL i y - gPhat G i T L aq y * gLen i j y

theorem cAppend_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {f : E → ComplexSpace m} {g : E → ComplexSpace n} {y : E}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) :
    AnalyticAt ℝ (fun y => Fin.append (f y) (g y)) y := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) idx
  · simp only [Fin.append_left]
    exact analyticAt_pi_iff.mp hf l
  · simp only [Fin.append_right]
    exact analyticAt_pi_iff.mp hg l

theorem gYsL_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ genChartSet i j) :
    AnalyticAt ℝ (gYsL G i L aq) y := by
  have hchi : ∀ l, AnalyticAt ℝ (fun y => gchi (G := G) (k := k) (r := r) y l) y :=
    fun l => analyticAt_pi_iff.mp (gchi_analytic y) l
  refine AnalyticAt.pi fun s => ?_
  exact (hchi _).mul (((analyticAt_const.mul (gΘL_analytic i j hy)).add
    (analyticAt_const.mul (gΥL_analytic i j hy))).rexp)

theorem gXsL_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ genChartSet i j)
    (hΨ : (complexifyLinear k (gord y),
      complexifyLinear S0.card (gYsL G i L aq y)) ∈
      ball T.o0 (straightRadius T.F T.ρ / 2) ×ˢ
      ball (0 : ComplexSpace S0.card)
        (diagExpRadius (straightRadius T.F T.ρ) (2 * π * T.D)
          (4 * (2 * π * T.D) / straightRadius T.F T.ρ) T.βmax)) :
    AnalyticAt ℝ (gXsL G i T L aq) y := by
  have hΨan : AnalyticAt ℂ T.Ψ (complexifyLinear k (gord y),
      complexifyLinear S0.card (gYsL G i L aq y)) :=
    T.Ψ_analytic _ hΨ
  have hΨR : AnalyticAt ℝ T.Ψ (complexifyLinear k (gord y),
      complexifyLinear S0.card (gYsL G i L aq y)) :=
    hΨan.restrictScalars (𝕜 := ℝ)
  have hinner : AnalyticAt ℝ (fun y : Space (genParamCount G (k := k) (r := r) + 4) =>
      (complexifyLinear k (gord y),
        complexifyLinear S0.card (gYsL G i L aq y))) y :=
    ((complexifyLinear k).analyticAt _ |>.comp (gord_analytic y)).prod
      ((complexifyLinear S0.card).analyticAt _ |>.comp
        (gYsL_analytic G i j L aq hy))
  exact AnalyticAt.comp (g := T.Ψ)
    (f := fun y : Space (genParamCount G (k := k) (r := r) + 4) =>
      (complexifyLinear k (gord y),
        complexifyLinear S0.card (gYsL G i L aq y)))
    hΨR hinner

theorem gBhat_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ genChartSet i j)
    (hΨ : (complexifyLinear k (gord y),
      complexifyLinear S0.card (gYsL G i L aq y)) ∈
      ball T.o0 (straightRadius T.F T.ρ / 2) ×ˢ
      ball (0 : ComplexSpace S0.card)
        (diagExpRadius (straightRadius T.F T.ρ) (2 * π * T.D)
          (4 * (2 * π * T.D) / straightRadius T.F T.ρ) T.βmax))
    (hU : Fin.append (complexifyLinear k (gord y))
      (gXsL G i T L aq y) ∈ T.bhatU) :
    AnalyticAt ℝ (gBhat G i T L aq) y := by
  have hAn : AnalyticAt ℂ (straightAvg (slowWeights T.Ws)
      (fun w => (slowFactor T.F S0 w)⁻¹))
      (Fin.append (complexifyLinear k (gord y))
        (gXsL G i T L aq y)) :=
    T.bhatU_facts.1 _ hU
  have hAnR : AnalyticAt ℝ (straightAvg (slowWeights T.Ws)
      (fun w => (slowFactor T.F S0 w)⁻¹))
      (Fin.append (complexifyLinear k (gord y))
        (gXsL G i T L aq y)) :=
    hAn.restrictScalars (𝕜 := ℝ)
  have hinner : AnalyticAt ℝ (fun y : Space (genParamCount G (k := k) (r := r) + 4) =>
      Fin.append (complexifyLinear k (gord y))
        (gXsL G i T L aq y)) y :=
    cAppend_analytic
      ((complexifyLinear k).analyticAt _ |>.comp (gord_analytic y))
      (gXsL_analytic G i j T L aq hy hΨ)
  have hcomp : AnalyticAt ℝ (fun y : Space (genParamCount G (k := k) (r := r) + 4) =>
      straightAvg (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹)
        (Fin.append (complexifyLinear k (gord y))
          (gXsL G i T L aq y))) y :=
    AnalyticAt.comp
      (g := straightAvg (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹))
      (f := fun y : Space (genParamCount G (k := k) (r := r) + 4) =>
        Fin.append (complexifyLinear k (gord y))
          (gXsL G i T L aq y))
      hAnR hinner
  have hre : AnalyticAt ℝ (fun y : Space (genParamCount G (k := k) (r := r) + 4) =>
      Complex.reCLM (straightAvg (slowWeights T.Ws)
        (fun w => (slowFactor T.F S0 w)⁻¹)
        (Fin.append (complexifyLinear k (gord y))
          (gXsL G i T L aq y)))) y :=
    (Complex.reCLM.analyticAt _).comp hcomp
  exact hre

theorem gBhat_ne_zero {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hU : Fin.append (complexifyLinear k (gord y))
      (gXsL G i T L aq y) ∈ T.bhatU) :
    gBhat G i T L aq y ≠ 0 := by
  have h := T.bhatU_facts.2 _ hU
  have hre : |gBhat G i T L aq y - 1| ≤ 1 / 3 := by
    have e : ((straightAvg (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹)
        (Fin.append (complexifyLinear k (gord y))
          (gXsL G i T L aq y)) - 1).re) =
        gBhat G i T L aq y - 1 := by
      simp [gBhat, Complex.sub_re]
    rw [← e]
    exact (Complex.abs_re_le_norm _).trans h
  have h2 : (2 / 3 : ℝ) ≤ gBhat G i T L aq y := by
    have := (abs_le.mp hre).1
    linarith
  intro h0
  rw [h0] at h2
  norm_num at h2

theorem gPhat_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ genChartSet i j)
    (hΨ : (complexifyLinear k (gord y),
      complexifyLinear S0.card (gYsL G i L aq y)) ∈
      ball T.o0 (straightRadius T.F T.ρ / 2) ×ˢ
      ball (0 : ComplexSpace S0.card)
        (diagExpRadius (straightRadius T.F T.ρ) (2 * π * T.D)
          (4 * (2 * π * T.D) / straightRadius T.F T.ρ) T.βmax))
    (hU : Fin.append (complexifyLinear k (gord y))
      (gXsL G i T L aq y) ∈ T.bhatU) :
    AnalyticAt ℝ (gPhat G i T L aq) y :=
  (gA_analytic y).div (gBhat_analytic G i j T L aq hy hΨ hU)
    (gBhat_ne_zero G i T L aq hU)

theorem gBranch_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ genChartSet i j)
    (hΨ : (complexifyLinear k (gord y),
      complexifyLinear S0.card (gYsL G i L aq y)) ∈
      ball T.o0 (straightRadius T.F T.ρ / 2) ×ˢ
      ball (0 : ComplexSpace S0.card)
        (diagExpRadius (straightRadius T.F T.ρ) (2 * π * T.D)
          (4 * (2 * π * T.D) / straightRadius T.F T.ρ) T.βmax))
    (hU : Fin.append (complexifyLinear k (gord y))
      (gXsL G i T L aq y) ∈ T.bhatU) :
    AnalyticAt ℝ (gBranch G i j T L aq) y := by
  unfold gBranch
  exact layerArgsFrom_analytic L aq (gord_analytic y)
    (gPhat_analytic G i j T L aq hy hΨ hU)
    (gchi_analytic y) (gΘL_analytic i j hy) (gΥL_analytic i j hy)
    (gΘR_analytic i j hy)

theorem gOutput_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ genChartSet i j)
    (hΨ : (complexifyLinear k (gord y),
      complexifyLinear S0.card (gYsL G i L aq y)) ∈
      ball T.o0 (straightRadius T.F T.ρ / 2) ×ˢ
      ball (0 : ComplexSpace S0.card)
        (diagExpRadius (straightRadius T.F T.ρ) (2 * π * T.D)
          (4 * (2 * π * T.D) / straightRadius T.F T.ρ) T.βmax))
    (hU : Fin.append (complexifyLinear k (gord y))
      (gXsL G i T L aq y) ∈ T.bhatU) :
    AnalyticAt ℝ (gOutput G i j T L aq) y :=
  ((gΥR_analytic i j hy).sub (gΥL_analytic i j hy)).sub
    ((gPhat_analytic G i j T L aq hy hΨ hU).mul
      (gLen_analytic i j hy))

end Hilbert16.TerminalAnnuli

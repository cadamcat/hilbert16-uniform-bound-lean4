import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Large.LargeActual
import Hilbert16.PowerAnnuli.Large.LargeCompact
import Hilbert16.PowerAnnuli.Large.ProdStep
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Forward trims along actual paths: `path_trim_forward`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/- Proof sketch. `pstartStep_largeArg` (clocks positive by `P.positive_clock`) turns the chain
start into `pointPStep N V ((log T(t) - log T(α)) / n) (γ α)`, which is in `pchainDom n` by
`hdom.2`; `path_ptotal` on `[α, t]` gives `exp (ptotal …) = u(t) / u(α)`; take `Real.log`
(`Real.log_exp`, `Real.log_div` with `N.positive_state`). -/
/-- The product-step chain of the forward large-weight argument of an actual
path is its logarithmic state displacement. -/
theorem path_trim_forward (N : AnnulusData P ε) (hc : N.clockPower = 1) (hm : N.statePower = 1)
    {V : PolynomialVectorField} (hV : V.DegreeLE d) {γ : ℝ → Plane} {α t : ℝ} (hαt : α < t)
    (hsol : ∀ s ∈ Icc α t, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α t, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    {n : ℕ} (hn : 0 < n) (hdom : largeArg N V (γ α) (γ t) ∈ (stepDataOf N).popDom n) :
    (stepDataOf N).ptotal n (StepData.pstartStep n (largeArg N V (γ α) (γ t))) =
      Real.log (stateAt P V (γ t)) - Real.log (stateAt P V (γ α)) := by
  have hα : α ∈ Icc α t := left_mem_Icc.mpr hαt.le
  have ht : t ∈ Icc α t := right_mem_Icc.mpr hαt.le
  have hTα : 0 < clockAt P V (γ α) := P.positive_clock _ (hreg α hα)
  have hTt : 0 < clockAt P V (γ t) := P.positive_clock _ (hreg t ht)
  have hUα : 0 < stateAt P V (γ α) := N.positive_state _ (hreg α hα)
  have hUt : 0 < stateAt P V (γ t) := N.positive_state _ (hreg t ht)
  have hstart := pstartStep_largeArg N hm V (γ α) (γ t) hTα hTt n
  have hchain : pointPStep N V
      ((Real.log (clockAt P V (γ t)) - Real.log (clockAt P V (γ α))) / n) (γ α) ∈
      (stepDataOf N).pchainDom n := by
    rw [← hstart]
    exact hdom.2
  have htot := path_ptotal N hc V hV γ α t hαt hsol hreg n hn hchain
  rw [hstart]
  have hlog := congrArg Real.log htot
  rw [Real.log_exp, Real.log_div hUt.ne' hUα.ne'] at hlog
  exact hlog

end Hilbert16.PowerAnnuli

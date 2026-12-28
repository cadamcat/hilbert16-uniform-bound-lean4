import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.FlagLogUnique
import Hilbert16.TerminalAtlas.OrdinaryBackgroundScale
noncomputable section

namespace Hilbert16.TerminalAtlas

open Hilbert16.Blueprint Hilbert16.OneRateLayers

/- The complexifications of log(scale i) solve the existing triangular
logarithm equations. Convert the real dependent equation with ofReal_sum,
ofReal_mul and Complex.exp_ofReal, using exp_log of every positive scale.
Apply flagLogVector_unique, then take real parts. -/
/-- A prescribed positive solution is recovered by the triangular formula.
Source: 02-flags.tex:25–49. -/
theorem realFlagLogVector_recovery {m k : ℕ} (F : FlagSignature m k)
    (background scale : Space m) (hpositive : ∀ i, 0 < scale i)
    (hdependent : ∀ i, i ∉ Set.range F.freeNode → Real.log (scale i) =
      ∑ j, F.coefficient i j * scale j + background i) :
    realFlagLogVector F background (fun l => Real.log (scale (F.freeNode l))) =
      fun i => Real.log (scale i) := by
  let L : Fin m → ℂ := fun i => (Real.log (scale i) : ℂ)
  let B : ComplexSpace m := fun j => (background j : ℂ)
  let lam : ComplexSpace k := fun l => (Real.log (scale (F.freeNode l)) : ℂ)
  have hfree : ∀ l, L (F.freeNode l) = lam l := by
    intro l
    rfl
  have hdep : ∀ i, i ∉ Set.range F.freeNode →
      L i = ∑ j, (F.coefficient i j : ℂ) * Complex.exp (L j) + B i := by
    intro i hi
    dsimp [L, B]
    have hdep_real := hdependent i hi
    have hcast : (Real.log (scale i) : ℂ) =
        (∑ j, F.coefficient i j * scale j + background i : ℝ) := by
      rw [hdep_real]
    rw [hcast]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have hpos : 0 < scale j := hpositive j
    have hexp : (scale j : ℂ) = Complex.exp (Real.log (scale j) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hpos]
    exact hexp
  have huniq := flagLogVector_unique F B lam L hfree hdep
  funext i
  dsimp [realFlagLogVector]
  have hi : flagLogVector F B lam i = L i := by rw [← huniq]
  rw [hi]
  rfl

end Hilbert16.TerminalAtlas

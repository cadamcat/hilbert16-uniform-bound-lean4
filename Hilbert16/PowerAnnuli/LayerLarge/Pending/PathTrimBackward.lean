import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Large.LargeActual
import Hilbert16.PowerAnnuli.Large.LargeCompact
import Hilbert16.PowerAnnuli.Large.ProdStep
import Hilbert16.PowerAnnuli.Long.LongActual
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.StepActual
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Backward trims along actual paths: `path_trim_backward`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/- Proof sketch. Mirror `path_ptotal` (Large/LargeActual.lean) read from the right end:
`path_passage_end` (Long/LongActual.lean) on `[t, β]` gives `W` with `W 0 = 0` solving
`passField (coefAt (γ β)) (profAt (γ β)) O` on `uIcc 0 ℓ`, `ℓ = log T(t) - log T(β)`, and
`W ℓ = log u(t) - log u(β)`. `pstartStep_largeArg` gives the chain start
`pointPStep N V (ℓ / n) (γ β) = clockPar (ℓ / n · coefAt (γ β)) (ℓ / n) (profAt (γ β)) O`,
in `pchainDom n` by `hdom.2`; `(stepDataOf N).pchain_actual n hn _ _ _ _ W` (Large/ProdStep.lean,
admission from `pchainDom` as in `path_ptotal`) gives `ptotal n … = W (n · ℓ / n) = W ℓ`. -/
/-- The product-step chain of the backward large-weight argument of an actual
path (read from its right end) is the logarithmic state displacement from the
right end. -/
theorem path_trim_backward (N : AnnulusData P ε) (hc : N.clockPower = 1) (hm : N.statePower = 1)
    {V : PolynomialVectorField} (hV : V.DegreeLE d) {γ : ℝ → Plane} {t β : ℝ} (htβ : t < β)
    (hsol : ∀ s ∈ Icc t β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc t β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    {n : ℕ} (hn : 0 < n) (hdom : largeArg N V (γ β) (γ t) ∈ (stepDataOf N).popDom n) :
    (stepDataOf N).ptotal n (StepData.pstartStep n (largeArg N V (γ β) (γ t))) =
      Real.log (stateAt P V (γ t)) - Real.log (stateAt P V (γ β)) := by
  have htI : t ∈ Icc t β := left_mem_Icc.mpr htβ.le
  have hβI : β ∈ Icc t β := right_mem_Icc.mpr htβ.le
  have hTt : 0 < clockAt P V (γ t) := P.positive_clock _ (hreg t htI)
  have hTβ : 0 < clockAt P V (γ β) := P.positive_clock _ (hreg β hβI)
  set ℓ := Real.log (clockAt P V (γ t)) - Real.log (clockAt P V (γ β)) with hℓ
  obtain ⟨W, hy0, hy, hWℓ, -⟩ := path_passage_end N hc V hV γ t β htβ hsol hreg n hn
  have hstart := pstartStep_largeArg N hm V (γ β) (γ t) hTβ hTt n
  rw [← hℓ] at hstart hWℓ
  have h0 : pointPStep N V (ℓ / n) (γ β) =
      clockPar (ℓ / n * coefAt N V (γ β)) (ℓ / n)
        (profAt N V (γ β)) (N.factor.ordinary (A.parameter V)) := by
    simp [pointPStep, StepData.scaleInc, pointStep]
  have hcd : clockPar (ℓ / n * coefAt N V (γ β)) (ℓ / n)
      (profAt N V (γ β)) (N.factor.ordinary (A.parameter V)) ∈ (stepDataOf N).pchainDom n := by
    rw [← h0, ← hstart]
    exact hdom.2
  have hchain := (stepDataOf N).pchain_actual n hn (coefAt N V (γ β)) ℓ
    (profAt N V (γ β)) (N.factor.ordinary (A.parameter V)) W hy0 hy fun i hi hseq => by
      rw [← hseq]
      exact hcd i hi
  have h2 := (hchain n le_rfl).2
  have hmul : (n : ℝ) * ℓ / n = ℓ := mul_div_cancel_left₀ ℓ (Nat.cast_ne_zero.mpr hn.ne')
  rw [hmul, hWℓ] at h2
  rw [hstart, h0]
  exact h2

end Hilbert16.PowerAnnuli

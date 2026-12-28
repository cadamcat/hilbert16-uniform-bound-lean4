import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.PowerAnnuli.NearRootBase
import Hilbert16.PowerAnnuli.UnitDefinable
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# The state scale of the near-root band is definable

Source: 10-terminal.tex:404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/- Proof sketch. `(hA.mul (clock_definable P) P.region_definable)` gives
definability of `fun x => N.amplitude p * (P.coordinate x).1` on `P.region`
(UnitCuts.lean, as in `weight_definable` without the absolute value); restrict
to the subset with `Hilbert16.ScalarSubdivision.globallySubanalyticOn_mono`
(used in ScalarSubdivision/StateScaling.lean) and the definability of the
subset (`nearRoot_definable` is not imported; take the subset definability
`hS` as the hypothesis given). Unfold `nearRootScale`. -/
theorem nearRootScale_definable {N : AnnulusData P ε} (hA : AmplitudeDefinable N) (ρ₀ : ℝ)
    (hS : Preparation.GloballySubanalytic (P.region ∩ nearRootSet N ρ₀)) :
    Preparation.GloballySubanalyticOn (P.region ∩ nearRootSet N ρ₀)
      (fun x => nearRootScale N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1) := by
  apply globallySubanalyticOn_mono
    ((hA.mul (clock_definable P)) P.region_definable) hS
  intro x hx
  exact hx.1

end Hilbert16.PowerAnnuli

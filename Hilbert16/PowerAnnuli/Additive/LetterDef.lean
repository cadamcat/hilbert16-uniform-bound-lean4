import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.Family
import Hilbert16.PowerAnnuli.Additive.LetterPres
import Hilbert16.PowerAnnuli.Additive.Pending.LetterSystem
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Residual additive letters

A residual additive letter carries the residual additive kernel of a family
member and sign, its certificate, library and state room, and a finite
expression system. Its parameter is the literal chart parameter followed by
the amplitude, the profile coefficients and the ordinary block.
Source: 10-terminal.tex:486-517; 11-counting.tex:315-434.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

namespace ResidualFamily

variable {ρ₁ ρ₃ M C : ℝ} {hρ₁ : 0 < ρ₁} {hρ₃ : 0 < ρ₃} {D : ℕ} {amp inRad pSlack : ℝ}
variable (Fa : ResidualFamily N ρ₁ ρ₃ M C hρ₁ hρ₃ D amp inRad pSlack) (q : Fin Fa.count)
  (σ : Bool) (hD : 0 < D) (rev : Bool) (Cw : ℝ) (hamp : 0 < amp) (hin : 0 < inRad)
  (hpS : 0 < pSlack)

/-- The residual additive letter of a family member, sign, orientation and weight cut. -/
def addLetter : TerminalLetter where
  parameterCount := lpDim L0 N.profiles.count N.factor.ordinaryCount
  argumentCount := bDim (residualSpec (Fa.Rd q) hρ₁ hρ₃ N.profiles.nonconstant (sgnB σ) D)
  parameter := annLetterParam L0 N
  presentation := (Fa.Rd q).addPresentation L0 i j hρ₁ hρ₃ (sgnB σ) hD rev Cw (Fa.K q σ)
  certificate := .primitive (.additiveB _ (Fa.cert q σ)) (Fa.lib q σ) (Fa.room q σ)
  expressionSystem := Classical.choice ((Fa.Rd q).exists_addSystem L0 i j hρ₁ hρ₃ (sgnB σ) hD rev
    Cw (Fa.K q σ) (Fa.cert q σ) (Fa.lib q σ) (Fa.room q σ) (Fa.working q σ) hamp hin hpS (Fa.dom q σ))

end ResidualFamily

end Hilbert16.PowerAnnuli

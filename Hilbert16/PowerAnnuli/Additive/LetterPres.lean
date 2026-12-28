import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.LetterRaw
import Hilbert16.PowerAnnuli.Additive.Pending.LetterAnalytic
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.LogLetter
/-!
# Residual additive letters: presentations

A residual additive letter of residual data, a sign `κ`, a charge unit `D`,
an orientation and a weight cut `Cw` reads the logarithms of the four chart
slots and the field block. Its admitted base is cut out by positive chart
slots, both reading points in the operation balls, `κ B > 0`, the weight cut
at both ends, the inner action below the outer one, the outer ratio near `1`
and admitted kernel arguments; the kernel row calls the residual additive
kernel once.
Source: 10-terminal.tex:486-517; 11-counting.tex:315-434.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

namespace AnnularResidual

variable (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (hρ₁ : 0 < ρ₁) (hρ₃ : 0 < ρ₃) (κ : ℝ) {D : ℕ}
  (hD : 0 < D) (rev : Bool) (Cw : ℝ)

include hD in
theorem addBase_open (Kd : Set (BPt N)) (hKd : IsOpen Kd) :
    IsOpen (Rd.addBase L0 i j κ D rev Cw Kd) := by
  obtain ⟨-, hpre, hk, -⟩ := Rd.addLetter_analytic L0 i j κ hD rev Cw
  have hc : ContinuousOn (Rd.addKargs L0 i j κ D rev) (Rd.addPre L0 i j κ D rev Cw) :=
    fun x hx => (hk x hx).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage hpre hKd

/-- The kernel of a residual additive letter. -/
abbrev AddK := ScalarKernel (bDim (residualSpec Rd hρ₁ hρ₃ N.profiles.nonconstant κ D))

include hD in
theorem addOutput_analytic_base (Kd : Set (BPt N)) {x}
    (hx : x ∈ Rd.addBase L0 i j κ D rev Cw Kd) :
    AnalyticAt ℝ (Rd.addOutput L0 i j κ D rev) x :=
  (Rd.addLetter_analytic L0 i j κ hD rev Cw).2.2.2 x hx.1.1

include hD in
theorem addKargs_analytic_base (Kd : Set (BPt N)) {x}
    (hx : x ∈ Rd.addBase L0 i j κ D rev Cw Kd) :
    AnalyticAt ℝ (Rd.addKargs L0 i j κ D rev) x :=
  (Rd.addLetter_analytic L0 i j κ hD rev Cw).2.2.1 x hx.1

/-- The mismatch of a residual additive letter. -/
def addMismatch (K : Rd.AddK hρ₁ hρ₃ κ (D := D)) (x : Space (lpDim L0 N.profiles.count
    N.factor.ordinaryCount + 4)) : ℝ :=
  Rd.addOutput L0 i j κ D rev x - K.transfer (Rd.addKargs L0 i j κ D rev x)

/-- The presentation of a residual additive letter. -/
def addPresentation (K : Rd.AddK hρ₁ hρ₃ κ (D := D)) :
    TerminalPresentation (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)
      (bDim (residualSpec Rd hρ₁ hρ₃ N.profiles.nonconstant κ D)) where
  kernel := K
  arguments := explicitGraph (Rd.addBase L0 i j κ D rev Cw K.domain)
    (Rd.addBase_open L0 i j κ hD rev Cw K.domain K.domain_open) (Rd.addKargs L0 i j κ D rev)
    (fun _ hx => Rd.addKargs_analytic_base L0 i j κ hD rev Cw K.domain hx)
  argument_admissible := fun _ hx => hx.2
  outputCoordinate := Rd.addOutput L0 i j κ D rev
  output_analytic := fun _ hx => Rd.addOutput_analytic_base L0 i j κ hD rev Cw K.domain hx
  physicalMismatch := Rd.addMismatch L0 i j hρ₁ hρ₃ κ rev K
  mismatch_analytic := fun x hx =>
    (Rd.addOutput_analytic_base L0 i j κ hD rev Cw K.domain hx).sub
      ((K.transfer_analytic _ hx.2).comp (Rd.addKargs_analytic_base L0 i j κ hD rev Cw K.domain hx))
  tied_identity := fun _ _ => rfl

end AnnularResidual

end Hilbert16.PowerAnnuli

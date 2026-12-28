import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.CompIn1
import Hilbert16.TerminalAnnuli.GenMixedLetter
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MG1
import Hilbert16.TerminalAnnuli.MG3
import Hilbert16.TerminalAnnuli.MixedAdmitted
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Trimmed mixed letters: tie expressions

The system of a trimmed mixed letter has the three operation ties, three
further auxiliary ties (the clocks after the left trim and before the right
trim, whose clock length is the clock-ratio length divided by the signed
straightened slope, and the slope drift of the trimmed interval), the mixed
library-kernel arguments and the output as explicit ties, and calls the
library kernel once. Both trims are stepped passages of the large rooms
whose clock lengths are tie differences.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A}
  (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {ε : ℝ} (N : AnnulusData P' ε) (Z : L3CellData (shortAtlas L0 hu) N)
variable {mL mR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
variable (M : MixedRoom D.spec) (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
variable (ΔW κr : ℝ)

/-- The system dimension. -/
abbrev mmDim : ℕ := mgDim L0 hu i j N Z 3 (cNa mL mR N.factor.ordinaryCount)

/-- The second-stage positions. -/
abbrev mmS2 (q : Fin (cNa mL mR N.factor.ordinaryCount + 1)) :
    Fin (mmDim L0 hu i j N Z (mL := mL) (mR := mR)) :=
  lgS2 L0 i j (mbP L0 hu N Z) (3 + 3) (cNa mL mR N.factor.ordinaryCount) q

/-- The further auxiliary positions: clock after the left trim, clock before
the right trim, drift. -/
abbrev mmB2 (q : Fin 3) : Fin (mmDim L0 hu i j N Z (mL := mL) (mR := mR)) :=
  lgB L0 i j (mbP L0 hu N Z) (3 + 3) (cNa mL mR N.factor.ordinaryCount) (Fin.natAdd 3 q)

/-- The library call at the argument coordinates. -/
def mmCall : Fin 1 → PrimitiveCall (mmDim L0 hu i j N Z (mL := mL) (mR := mR)) :=
  fun _ => ⟨cNa mL mR N.factor.ordinaryCount, M.admitted rfl lib,
    ⟨fun q => mmS2 L0 hu i j N Z (Fin.castAdd 1 q), fun q q' h => by
      simpa [lgS2, Fin.ext_iff] using h⟩⟩

local notation "Q" => mmCall L0 hu i j N Z D M lib
local notation "NA" => cNa mL mR N.factor.ordinaryCount

/-- Positions, abbreviated. -/
abbrev mmT (t : Fin 4) := mgT L0 hu i j N Z 3 NA t
abbrev mmX (s : Fin (mbP L0 hu N Z)) := mgX L0 hu i j N Z 3 NA s
abbrev mmB (q : Fin 3) := mgB L0 hu i j N Z 3 NA q

/-- The straightened slope. -/
abbrev mmPhat : TerminalExpression Q := mgPhatPsi (Qc := Q) L0 hu i j N Z 3 NA

/-- The signed straightened slope. -/
def mmKP : TerminalExpression Q := .mul (.constant κr) (mmPhat L0 hu i j N Z D M lib)

/-- The trim clock length. -/
def mmTau : TerminalExpression Q :=
  .mul (.constant ΔW) (.inv (mmKP L0 hu i j N Z D M lib κr))

/-- The clock after the left trim. -/
def mmTh1Psi : TerminalExpression Q :=
  .add (.coordinate (mmT L0 hu i j N Z (mL := mL) (mR := mR) 0)) (mmTau L0 hu i j N Z D M lib ΔW κr)

/-- The clock before the right trim. -/
def mmTh2Psi : TerminalExpression Q :=
  .add (.coordinate (mmT L0 hu i j N Z (mL := mL) (mR := mR) 2))
    (.mul (.constant (-1)) (mmTau L0 hu i j N Z D M lib ΔW κr))

/-- The drift of the trimmed interval. -/
def mmDrPsi : TerminalExpression Q :=
  .add (.mul (mmPhat L0 hu i j N Z D M lib)
      (.add (.coordinate (mmT L0 hu i j N Z (mL := mL) (mR := mR) 2))
        (.mul (.constant (-1)) (.coordinate (mmT L0 hu i j N Z (mL := mL) (mR := mR) 0)))))
    (.constant (-(2 * (ΔW / κr))))

/-- The auxiliary ties. -/
def mmψB : Fin (3 + 3) → TerminalExpression Q :=
  Fin.append (mgψ3 (Qc := Q) L0 hu i j N Z 3 NA)
    ![mmTh1Psi L0 hu i j N Z D M lib ΔW κr, mmTh2Psi L0 hu i j N Z D M lib ΔW κr,
      mmDrPsi L0 hu i j N Z D M lib ΔW κr]

/-- The forward trim passage. -/
def mmXf : ArgsData (mmDim L0 hu i j N Z (mL := mL) (mR := mR)) N.profiles.count
    N.factor.ordinaryCount where
  θL := ⟨1, mmT L0 hu i j N Z (mL := mL) (mR := mR) 0, 0⟩
  θR := ⟨1, mmB2 L0 hu i j N Z (mL := mL) (mR := mR) 0, 0⟩
  vL := ⟨1, mmB L0 hu i j N Z (mL := mL) (mR := mR) 0, 0⟩
  sA := 1
  iA := mmB L0 hu i j N Z (mL := mL) (mR := mR) 2
  iχ := fun c => mmX L0 hu i j N Z (mL := mL) (mR := mR) (mbLC L0 hu N Z c)
  iord := fun l => mmX L0 hu i j N Z (mL := mL) (mR := mR) (mbLO L0 hu N Z l)

/-- The backward trim passage, in the reversed clock. -/
def mmXb : ArgsData (mmDim L0 hu i j N Z (mL := mL) (mR := mR)) N.profiles.count
    N.factor.ordinaryCount where
  θL := ⟨-1, mmT L0 hu i j N Z (mL := mL) (mR := mR) 2, 0⟩
  θR := ⟨-1, mmB2 L0 hu i j N Z (mL := mL) (mR := mR) 1, 0⟩
  vL := ⟨1, mmB L0 hu i j N Z (mL := mL) (mR := mR) 1, 0⟩
  sA := -1
  iA := mmB L0 hu i j N Z (mL := mL) (mR := mR) 2
  iχ := fun c => mmX L0 hu i j N Z (mL := mL) (mR := mR) (mbLC L0 hu N Z c)
  iord := fun l => mmX L0 hu i j N Z (mL := mL) (mR := mR) (mbLO L0 hu N Z l)

variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')

/-- The trim towers. -/
abbrev mmTf : TowerData Q D.spec := (mmXf L0 hu i j N Z (mL := mL) (mR := mR)).tower D Rf hRf
abbrev mmTb : TowerData Q D.reverse.spec :=
  (mmXb L0 hu i j N Z (mL := mL) (mR := mR)).tower D.reverse Rb hRb

/-- The trim transfer expressions. -/
abbrev mmIF : TerminalExpression Q :=
  iterExprX Bf (mmTf L0 hu i j N Z D M lib Rf hRf).G Rf hRf Nf Nf
abbrev mmIB : TerminalExpression Q :=
  iterExprX Bb (mmTb L0 hu i j N Z D M lib Rb hRb).G Rb hRb Nb Nb

/-- The state after the left trim; the slope times the trim clock length is
the clock-ratio length divided by the sign. -/
def mmV1 : TerminalExpression Q :=
  .add (.coordinate (mmB L0 hu i j N Z (mL := mL) (mR := mR) 0))
    (.add (.constant (ΔW / κr)) (mmIF L0 hu i j N Z D M lib Bf Nf Rf hRf))

/-- The state before the right trim. -/
def mmV2 : TerminalExpression Q :=
  .add (.coordinate (mmB L0 hu i j N Z (mL := mL) (mR := mR) 1))
    (.add (.constant (-(ΔW / κr))) (mmIB L0 hu i j N Z D M lib Bb Nb Rb hRb))

/-- A trimmed-kernel amplitude: profile coefficient times an affine
exponential of the ties times the exponential of the left trim transfer. -/
def mmAmp (c : ℝ) (w : Space (mmDim L0 hu i j N Z (mL := mL) (mR := mR))) (q : Fin N.profiles.count) :
    TerminalExpression Q :=
  .mul (.coordinate (mmX L0 hu i j N Z (mL := mL) (mR := mR) (mbLC L0 hu N Z q)))
    (.mul (.affineExponential c w)
      (.analytic _ (expOp R' hR') (fun _ => .mul (.constant (D.β q : ℝ))
        (mmIF L0 hu i j N Z D M lib Bf Nf Rf hRf))))

/-- The left amplitudes of the trimmed kernel, at the clock after the left trim. -/
def mmAmpL (l : Fin mL) : TerminalExpression Q :=
  mmAmp L0 hu i j N Z D M lib Bf Nf Rf hRf R' hR' ((D.β (D.σ (.inl l)) : ℝ) * (ΔW / κr))
    (supp1 (mmB2 L0 hu i j N Z (mL := mL) (mR := mR) 0) (D.a (D.σ (.inl l)) : ℝ) +
      supp1 (mmB L0 hu i j N Z (mL := mL) (mR := mR) 0) (D.β (D.σ (.inl l)) : ℝ)) (D.σ (.inl l))

/-- The right amplitudes of the trimmed kernel, at the clock before the right
trim. -/
def mmAmpR (l : Fin mR) : TerminalExpression Q :=
  mmAmp L0 hu i j N Z D M lib Bf Nf Rf hRf R' hR' ((D.β (D.σ (.inr l)) : ℝ) * (ΔW / κr))
    (supp1 (mmB2 L0 hu i j N Z (mL := mL) (mR := mR) 1) (D.a (D.σ (.inr l)) : ℝ) +
      supp1 (mmB L0 hu i j N Z (mL := mL) (mR := mR) 0) (D.β (D.σ (.inr l)) : ℝ) +
      supp1 (mmB2 L0 hu i j N Z (mL := mL) (mR := mR) 2) (D.β (D.σ (.inr l)) : ℝ)) (D.σ (.inr l))

/-- The trimmed-kernel arguments. -/
def mmArgs : Fin NA → TerminalExpression Q :=
  Fin.addCases (fun _ => .add (.coordinate (mmB2 L0 hu i j N Z (mL := mL) (mR := mR) 1))
    (.mul (.constant (-1)) (.coordinate (mmB2 L0 hu i j N Z (mL := mL) (mR := mR) 0))))
  (Fin.addCases (fun _ => .mul (.constant (D.κ : ℝ))
    (.coordinate (mmB2 L0 hu i j N Z (mL := mL) (mR := mR) 2)))
  (Fin.addCases (fun l => mmAmpL L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf R' hR' l)
  (Fin.addCases (fun l => mmAmpR L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf R' hR' l)
  (Fin.addCases (fun _ => .constant 0)
    (fun s => Fin.lastCases (.coordinate (mmB L0 hu i j N Z (mL := mL) (mR := mR) 2))
      (fun t => .coordinate (mmX L0 hu i j N Z (mL := mL) (mR := mR) (mbLO L0 hu N Z t))) s)))))

/-- The output tie. -/
def mmOut : TerminalExpression Q :=
  .add (mmV2 L0 hu i j N Z D M lib ΔW κr Bb Nb Rb hRb)
    (.add (.mul (.constant (-1)) (mmV1 L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf))
      (.mul (.constant (-1)) (.coordinate (mmB2 L0 hu i j N Z (mL := mL) (mR := mR) 2))))

/-- All second-stage ties. -/
def mmψE : Fin (NA + 1) → TerminalExpression Q :=
  Fin.append (mmArgs L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf R' hR')
    (fun _ => mmOut L0 hu i j N Z D M lib ΔW κr Bf Nf Rf hRf Bb Nb Rb hRb)

/-- The kernel row. -/
def mmT0 : TerminalExpression Q :=
  .add (.coordinate (mmS2 L0 hu i j N Z (Fin.natAdd NA 0))) (.mul (.constant (-1)) (.primitive 0 []))

end Hilbert16.TerminalAnnuli

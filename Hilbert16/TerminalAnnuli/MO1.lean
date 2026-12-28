import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerMargins
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MG1
import Hilbert16.TerminalAnnuli.MG3
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Mixed-trimmed one-rate letters: tie expressions

The system of a mixed-trimmed one-rate letter has the three operation ties,
one further auxiliary tie (the slope drift of the trimmed interval), the
one-rate kernel arguments and the output as explicit ties, and calls the
library kernel once. The kernel arguments are finite expressions in the
logarithmic ties, the parameter, the auxiliary ties and the forward trim
passage; the output is the trimmed straightened displacement.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A}
  (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {ε : ℝ} (N : AnnulusData P' ε) (Z : L3CellData (shortAtlas L0 hu) N)
variable {mL mR oL oR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
variable (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
  (M : LayerRoom LO.spec) (hthr : 0 < M.thr)
  (lib : RetestablePrimitiveLibrary (.layer LO.spec (M.certificate hthr)))
variable (Δ : ℝ)

/-- The number of one-rate kernel arguments. -/
abbrev oNa (oL oR k ns : ℕ) : ℕ := 1 + (oL + (oR + (1 + layerParDim k ns)))

/-- The system dimension. -/
abbrev moDim : ℕ := mgDim L0 hu i j N Z 1 (oNa oL oR N.factor.ordinaryCount Z.S0.card)

/-- The second-stage positions. -/
abbrev moS2 (q : Fin (oNa oL oR N.factor.ordinaryCount Z.S0.card + 1)) :
    Fin (moDim L0 hu i j N Z (oL := oL) (oR := oR)) :=
  lgS2 L0 i j (mbP L0 hu N Z) (3 + 1) (oNa oL oR N.factor.ordinaryCount Z.S0.card) q

/-- The drift-tie position. -/
abbrev moDr : Fin (moDim L0 hu i j N Z (oL := oL) (oR := oR)) :=
  lgB L0 i j (mbP L0 hu N Z) (3 + 1) (oNa oL oR N.factor.ordinaryCount Z.S0.card) (Fin.natAdd 3 0)

/-- The library call at the argument coordinates. -/
def moCall : Fin 1 → PrimitiveCall (moDim L0 hu i j N Z (oL := oL) (oR := oR)) :=
  fun _ => ⟨oNa oL oR N.factor.ordinaryCount Z.S0.card, M.admitted hthr lib,
    ⟨fun q => moS2 L0 hu i j N Z (Fin.castAdd 1 q), fun q q' h => by
      simpa [lgS2, Fin.ext_iff] using h⟩⟩

local notation "Q" => moCall L0 hu i j N Z LO M hthr lib
local notation "NA" => oNa oL oR N.factor.ordinaryCount Z.S0.card

/-- Positions, abbreviated. -/
abbrev moT (t : Fin 4) := mgT L0 hu i j N Z 1 NA t
abbrev moX (s : Fin (mbP L0 hu N Z)) := mgX L0 hu i j N Z 1 NA s
abbrev moB (q : Fin 3) := mgB L0 hu i j N Z 1 NA q

/-- The trimmed length. -/
def moLenE : TerminalExpression Q :=
  .add (.coordinate (moT L0 hu i j N Z (oL := oL) (oR := oR) 2))
    (.add (.mul (.constant (-1)) (.coordinate (moT L0 hu i j N Z (oL := oL) (oR := oR) 0)))
      (.constant (-(2 * Δ))))

/-- The drift tie: slope times trimmed length. -/
def moDrPsi : TerminalExpression Q :=
  .mul (mgPhatPsi (Qc := Q) L0 hu i j N Z 1 NA) (moLenE L0 hu i j N Z LO M hthr lib Δ)

/-- The auxiliary ties. -/
def moψB : Fin (3 + 1) → TerminalExpression Q :=
  Fin.append (mgψ3 (Qc := Q) L0 hu i j N Z 1 NA) (fun _ => moDrPsi L0 hu i j N Z LO M hthr lib Δ)

/-- The forward trim passage. -/
def moXf : ArgsData (moDim L0 hu i j N Z (oL := oL) (oR := oR)) N.profiles.count
    N.factor.ordinaryCount where
  θL := ⟨1, moT L0 hu i j N Z (oL := oL) (oR := oR) 0, 0⟩
  θR := ⟨1, moT L0 hu i j N Z (oL := oL) (oR := oR) 0, Δ⟩
  vL := ⟨1, moB L0 hu i j N Z (oL := oL) (oR := oR) 0, 0⟩
  sA := 1
  iA := moB L0 hu i j N Z (oL := oL) (oR := oR) 2
  iχ := fun c => moX L0 hu i j N Z (oL := oL) (oR := oR) (mbLC L0 hu N Z c)
  iord := fun l => moX L0 hu i j N Z (oL := oL) (oR := oR) (mbLO L0 hu N Z l)

/-- The backward trim passage, in the reversed clock. -/
def moXb : ArgsData (moDim L0 hu i j N Z (oL := oL) (oR := oR)) N.profiles.count
    N.factor.ordinaryCount where
  θL := ⟨-1, moT L0 hu i j N Z (oL := oL) (oR := oR) 2, 0⟩
  θR := ⟨-1, moT L0 hu i j N Z (oL := oL) (oR := oR) 2, Δ⟩
  vL := ⟨1, moB L0 hu i j N Z (oL := oL) (oR := oR) 1, 0⟩
  sA := -1
  iA := moB L0 hu i j N Z (oL := oL) (oR := oR) 2
  iχ := fun c => moX L0 hu i j N Z (oL := oL) (oR := oR) (mbLC L0 hu N Z c)
  iord := fun l => moX L0 hu i j N Z (oL := oL) (oR := oR) (mbLO L0 hu N Z l)

variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')

/-- The trim towers. -/
abbrev moTf : TowerData Q D.spec := (moXf L0 hu i j N Z (oL := oL) (oR := oR) Δ).tower D Rf hRf
abbrev moTb : TowerData Q D.reverse.spec :=
  (moXb L0 hu i j N Z (oL := oL) (oR := oR) Δ).tower D.reverse Rb hRb

/-- The trim transfer expressions. -/
abbrev moIF : TerminalExpression Q :=
  iterExprX Bf (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf).G Rf hRf Nf Nf
abbrev moIB : TerminalExpression Q :=
  iterExprX Bb (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb).G Rb hRb Nb Nb

/-- The state after the left trim. -/
def moV1 : TerminalExpression Q :=
  .add (.coordinate (moB L0 hu i j N Z (oL := oL) (oR := oR) 0))
    (.add (.mul (.constant Δ) (.coordinate (moB L0 hu i j N Z (oL := oL) (oR := oR) 2)))
      (moIF L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf))

/-- The state before the right trim. -/
def moV2 : TerminalExpression Q :=
  .add (.coordinate (moB L0 hu i j N Z (oL := oL) (oR := oR) 1))
    (.add (.mul (.constant (-Δ)) (.coordinate (moB L0 hu i j N Z (oL := oL) (oR := oR) 2)))
      (moIB L0 hu i j N Z D LO M hthr lib Δ Bb Nb Rb hRb))

/-- An amplitude after the left trim: profile coefficient times an affine
exponential of the ties times the exponential of the trim transfer. -/
def moAmp (c : ℝ) (w : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR))) (β : ℝ)
    (q : Fin N.profiles.count) : TerminalExpression Q :=
  .mul (.coordinate (moX L0 hu i j N Z (oL := oL) (oR := oR) (mbLC L0 hu N Z q)))
    (.mul (.affineExponential c w)
      (.analytic _ (expOp R' hR') (fun _ => .mul (.constant β)
        (moIF L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf))))

/-- The clock power and state power of a layer profile. -/
abbrev moA (q : Fin N.profiles.count) : ℝ := ((l3aq (shortAtlas L0 hu) N q : ℚ) : ℝ)
abbrev moBe (q : Fin N.profiles.count) : ℝ := ((LO.I.β q : ℚ) : ℝ)

/-- The amplitude of a left-trim profile at clock `θ_L + Δ`. -/
def moAmpL (q : Fin N.profiles.count) : TerminalExpression Q :=
  moAmp L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR'
    (moA L0 hu N q * Δ)
    (supp1 (moT L0 hu i j N Z (oL := oL) (oR := oR) 0) (moA L0 hu N q) +
      supp1 (moB L0 hu i j N Z (oL := oL) (oR := oR) 0) (moBe L0 hu N Z LO q) +
      supp1 (moB L0 hu i j N Z (oL := oL) (oR := oR) 2) (moBe L0 hu N Z LO q * Δ))
    (moBe L0 hu N Z LO q) q

/-- The amplitude of a right profile at clock `θ_R - Δ`. -/
def moAmpR (q : Fin N.profiles.count) : TerminalExpression Q :=
  moAmp L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR'
    (-(moA L0 hu N q * Δ))
    (supp1 (moT L0 hu i j N Z (oL := oL) (oR := oR) 2) (moA L0 hu N q) +
      supp1 (moB L0 hu i j N Z (oL := oL) (oR := oR) 0) (moBe L0 hu N Z LO q) +
      supp1 (moB L0 hu i j N Z (oL := oL) (oR := oR) 2) (moBe L0 hu N Z LO q * Δ) +
      supp1 (moDr L0 hu i j N Z (oL := oL) (oR := oR)) (moBe L0 hu N Z LO q))
    (moBe L0 hu N Z LO q) q

/-- The ordinary block of the one-rate parameter. -/
def moParE (s : Fin (layerParDim N.factor.ordinaryCount Z.S0.card)) : TerminalExpression Q :=
  Fin.lastCases (.mul (.constant (LO.I.κ : ℝ)) (.coordinate (moDr L0 hu i j N Z (oL := oL) (oR := oR))))
    (fun t => Fin.addCases
      (fun u => Fin.lastCases (.coordinate (moB L0 hu i j N Z (oL := oL) (oR := oR) 2))
        (fun l => .coordinate (moX L0 hu i j N Z (oL := oL) (oR := oR) (mbLO L0 hu N Z l))) u)
      (fun s' => moAmpL L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR' (LO.I.τ (.inr (.inr s'))))
      t) s

/-- The one-rate kernel arguments. -/
def moArgs : Fin NA → TerminalExpression Q :=
  Fin.addCases (fun _ => .mul (.constant (1 / (LO.Da : ℝ))) (moLenE L0 hu i j N Z LO M hthr lib Δ))
  (Fin.addCases (fun l => moAmpL L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR' (LO.I.τ (.inl l)))
  (Fin.addCases (fun l => moAmpR L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR'
      (LO.I.τ (.inr (.inl l))))
  (Fin.addCases (fun _ => .constant 0)
    (moParE L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR'))))

/-- The output tie. -/
def moOut : TerminalExpression Q :=
  .add (moV2 L0 hu i j N Z D LO M hthr lib Δ Bb Nb Rb hRb)
    (.add (.mul (.constant (-1)) (moV1 L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf))
      (.mul (.constant (-1)) (.coordinate (moDr L0 hu i j N Z (oL := oL) (oR := oR)))))

/-- All second-stage ties. -/
def moψE : Fin (NA + 1) → TerminalExpression Q :=
  Fin.append (moArgs L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR')
    (fun _ => moOut L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb)

/-- The kernel row. -/
def moT0 : TerminalExpression Q :=
  .add (.coordinate (moS2 L0 hu i j N Z (Fin.natAdd NA 0))) (.mul (.constant (-1)) (.primitive 0 []))

end Hilbert16.TerminalAnnuli

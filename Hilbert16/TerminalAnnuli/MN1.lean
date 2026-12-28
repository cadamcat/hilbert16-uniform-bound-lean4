import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.CompIn1
import Hilbert16.TerminalAnnuli.GenN
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LMGraph
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MH1
import Hilbert16.TerminalAnnuli.MH3
import Hilbert16.TerminalAnnuli.MO1
import Hilbert16.TerminalAnnuli.MixedAdmitted
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Chained mixed letters: tie expressions

The system of a chained mixed letter has three stages of explicit
auxiliary ties: the operation ties with the two interior clocks and the
drift of the middle interval; the arguments of the left one-rate library
passage; the arguments of the middle mixed library passage, which read the
first call. The last stage ties the one-rate kernel arguments of the letter,
which read the second call, and the output. Both clock trims are stepped
passages of the large rooms. The expressions are written over any call list
with three calls.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A}
  (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {ε : ℝ} (N : AnnulusData P' ε) (Z : L3CellData (shortAtlas L0 hu) N)
variable {mL mR uL uR oL oR : ℕ}

/-- The counts of the three kernel argument blocks. -/
abbrev mnU (uL uR : ℕ) := oNa uL uR N.factor.ordinaryCount Z.S0.card
abbrev mnM (mL mR : ℕ) := cNa mL mR N.factor.ordinaryCount
abbrev mnO (oL oR : ℕ) := oNa oL oR N.factor.ordinaryCount Z.S0.card

/-- The system dimension. -/
abbrev mnDim (mL mR uL uR oL oR : ℕ) : ℕ :=
  mhDim L0 hu i j N Z 3 (mnU L0 hu N Z uL uR) (mnM N mL mR) (mnO L0 hu N Z oL oR)

local notation "DIM" => mnDim L0 hu i j N Z mL mR uL uR oL oR
local notation "NU" => mnU L0 hu N Z uL uR
local notation "NM" => mnM N mL mR
local notation "NO" => mnO L0 hu N Z oL oR
local notation "AQ" => l3aq (shortAtlas L0 hu) N

/-- Positions. -/
abbrev mnT (t : Fin 4) : Fin DIM := mhT L0 hu i j N Z 3 NU NM NO t
abbrev mnX (s : Fin (mbP L0 hu N Z)) : Fin DIM := mhX L0 hu i j N Z 3 NU NM NO s
abbrev mnB (q : Fin 3) : Fin DIM := mhB L0 hu i j N Z 3 NU NM NO q
abbrev mnB2 (q : Fin 3) : Fin DIM :=
  lmB L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO (Fin.natAdd 3 q)
abbrev mnC (q : Fin NU) : Fin DIM := lmC L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO q
abbrev mnD (q : Fin NM) : Fin DIM := lmD L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO q
abbrev mnS (q : Fin (NO + 1)) : Fin DIM := lmS2 L0 i j (mbP L0 hu N Z) (3 + 3) NU NM NO q

section Calls

variable {k : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
  (M : MixedRoom D.spec) (libM : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
  (LU : LogLayerData uL uR Z.S0.card N.profiles.count N.factor.ordinaryCount)
  (MU : LayerRoom LU.spec) (hthrU : 0 < MU.thr)
  (libU : RetestablePrimitiveLibrary (.layer LU.spec (MU.certificate hthrU)))
  (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
  (MO : LayerRoom LO.spec) (hthrO : 0 < MO.thr)
  (libO : RetestablePrimitiveLibrary (.layer LO.spec (MO.certificate hthrO)))

/-- The three library calls: the left one-rate passage at the third-stage
block, the middle mixed passage at the fourth-stage block, and the one-rate
kernel at the argument block. -/
def mnCall : Fin 3 → PrimitiveCall DIM :=
  ![⟨NU, MU.admitted hthrU libU, ⟨fun q => mnC L0 hu i j N Z (mL := mL) (mR := mR) (oL := oL)
      (oR := oR) q, fun q q' h => by simpa [lmC, Fin.ext_iff] using h⟩⟩,
    ⟨NM, M.admitted rfl libM, ⟨fun q => mnD L0 hu i j N Z (uL := uL) (uR := uR) (oL := oL)
      (oR := oR) q, fun q q' h => by simpa [lmD, Fin.ext_iff] using h⟩⟩,
    ⟨NO, MO.admitted hthrO libO, ⟨fun q => mnS L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL)
      (uR := uR) (Fin.castAdd 1 q), fun q q' h => by simpa [lmS2, Fin.ext_iff] using h⟩⟩]

end Calls

variable {Qc : Fin 3 → PrimitiveCall (mnDim L0 hu i j N Z mL mR uL uR oL oR)}
variable (Δ ΔW κr : ℝ)

/-- The straightened slope and its sign-adjusted value. -/
abbrev mnPhat : TerminalExpression Qc := mhPhatPsi (Qc := Qc) L0 hu i j N Z 3 NU NM NO
def mnKP : TerminalExpression Qc := .mul (.constant κr) (mnPhat (Qc := Qc) L0 hu i j N Z)

/-- The one-rate clock length. -/
def mnTau : TerminalExpression Qc :=
  .mul (.constant ΔW) (.inv (mnKP (Qc := Qc) L0 hu i j N Z κr))

/-- Coordinates as expressions. -/
abbrev mnCT (t : Fin 4) : TerminalExpression Qc := .coordinate (mnT L0 hu i j N Z (mL := mL)
  (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR) t)
abbrev mnCB (q : Fin 3) : TerminalExpression Qc := .coordinate (mnB L0 hu i j N Z (mL := mL)
  (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR) q)
abbrev mnCB2 (q : Fin 3) : TerminalExpression Qc := .coordinate (mnB2 L0 hu i j N Z (mL := mL)
  (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR) q)

/-- The clock after the left one-rate passage. -/
def mnThbPsi : TerminalExpression Qc :=
  .add (mnCT (Qc := Qc) L0 hu i j N Z 0) (.add (.constant Δ) (mnTau (Qc := Qc) L0 hu i j N Z ΔW κr))

/-- The clock before the last one-rate stretch. -/
def mnThcPsi : TerminalExpression Qc :=
  .add (mnCT (Qc := Qc) L0 hu i j N Z 2)
    (.add (.constant (-Δ)) (.mul (.constant (-1)) (mnTau (Qc := Qc) L0 hu i j N Z ΔW κr)))

/-- The drift of the middle interval. -/
def mnDrPsi : TerminalExpression Qc :=
  .add (.mul (mnPhat (Qc := Qc) L0 hu i j N Z)
      (.add (mnCT (Qc := Qc) L0 hu i j N Z 2) (.add (.mul (.constant (-1)) (mnCT (Qc := Qc) L0 hu i j N Z 0))
        (.constant (-(2 * Δ))))))
    (.constant (-(2 * (ΔW / κr))))

/-- The first-stage ties. -/
def mnψB : Fin (3 + 3) → TerminalExpression Qc :=
  Fin.append (mhψ3 (Qc := Qc) L0 hu i j N Z 3 NU NM NO)
    ![mnThbPsi (Qc := Qc) L0 hu i j N Z Δ ΔW κr, mnThcPsi (Qc := Qc) L0 hu i j N Z Δ ΔW κr,
      mnDrPsi (Qc := Qc) L0 hu i j N Z Δ ΔW κr]

/-- The forward clock trim. -/
def mnXf : ArgsData DIM N.profiles.count N.factor.ordinaryCount where
  θL := ⟨1, mnT L0 hu i j N Z 0, 0⟩
  θR := ⟨1, mnT L0 hu i j N Z 0, Δ⟩
  vL := ⟨1, mnB L0 hu i j N Z 0, 0⟩
  sA := 1
  iA := mnB L0 hu i j N Z 2
  iχ := fun c => mnX L0 hu i j N Z (mbLC L0 hu N Z c)
  iord := fun l => mnX L0 hu i j N Z (mbLO L0 hu N Z l)

/-- The backward clock trim, in the reversed clock. -/
def mnXb : ArgsData DIM N.profiles.count N.factor.ordinaryCount where
  θL := ⟨-1, mnT L0 hu i j N Z 2, 0⟩
  θR := ⟨-1, mnT L0 hu i j N Z 2, Δ⟩
  vL := ⟨1, mnB L0 hu i j N Z 1, 0⟩
  sA := -1
  iA := mnB L0 hu i j N Z 2
  iχ := fun c => mnX L0 hu i j N Z (mbLC L0 hu N Z c)
  iord := fun l => mnX L0 hu i j N Z (mbLO L0 hu N Z l)

variable (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
variable (LU : LogLayerData uL uR Z.S0.card N.profiles.count N.factor.ordinaryCount)
variable (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R1 R2 R3 : ℝ) (hR1 : 0 < R1) (hR2 : 0 < R2) (hR3 : 0 < R3)

/-- The trim towers and transfers. -/
abbrev mnTf : TowerData Qc D.spec :=
  (mnXf L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR) Δ).tower
    D Rf hRf
abbrev mnTb : TowerData Qc D.reverse.spec :=
  (mnXb L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL) (oR := oR) Δ).tower
    D.reverse Rb hRb
abbrev mnIF : TerminalExpression Qc :=
  iterExprX Bf (mnTf (Qc := Qc) L0 hu i j N Z Δ D Rf hRf).G Rf hRf Nf Nf
abbrev mnIB : TerminalExpression Qc :=
  iterExprX Bb (mnTb (Qc := Qc) L0 hu i j N Z Δ D Rb hRb).G Rb hRb Nb Nb

/-- The state after the left clock trim. -/
def mnG1 : TerminalExpression Qc :=
  .add (mnCB (Qc := Qc) L0 hu i j N Z 0)
    (.add (.mul (.constant Δ) (mnCB (Qc := Qc) L0 hu i j N Z 2)) (mnIF (Qc := Qc) L0 hu i j N Z Δ D Bf Nf Rf hRf))

/-- The state before the right clock trim. -/
def mnV2 : TerminalExpression Qc :=
  .add (mnCB (Qc := Qc) L0 hu i j N Z 1)
    (.add (.mul (.constant (-Δ)) (mnCB (Qc := Qc) L0 hu i j N Z 2)) (mnIB (Qc := Qc) L0 hu i j N Z Δ D Bb Nb Rb hRb))

/-- The transfers read by the amplitudes of the three later stages. -/
abbrev mnXC : TerminalExpression Qc := mnIF (Qc := Qc) L0 hu i j N Z Δ D Bf Nf Rf hRf
abbrev mnXD : TerminalExpression Qc := .add (mnIF (Qc := Qc) L0 hu i j N Z Δ D Bf Nf Rf hRf) (.primitive 0 [])
abbrev mnXE : TerminalExpression Qc :=
  .add (mnIF (Qc := Qc) L0 hu i j N Z Δ D Bf Nf Rf hRf) (.add (.primitive 0 []) (.primitive 1 []))

/-- A profile amplitude: coefficient times an affine exponential of the ties
times the exponential of a transfer expression. -/
def mnAmp (R : ℝ) (hR : 0 < R) (X : TerminalExpression Qc) (c : ℝ) (w : Space DIM) (β : ℝ)
    (q : Fin N.profiles.count) : TerminalExpression Qc :=
  .mul (.coordinate (mnX L0 hu i j N Z (mL := mL) (mR := mR) (uL := uL) (uR := uR) (oL := oL)
      (oR := oR) (mbLC L0 hu N Z q)))
    (.mul (.affineExponential c w) (.analytic _ (expOp R hR) (fun _ => .mul (.constant β) X)))

/-- Weight vectors. -/
abbrev wT (t : Fin 4) (v : ℝ) : Space DIM := supp1 (mnT L0 hu i j N Z t) v
abbrev wB (q : Fin 3) (v : ℝ) : Space DIM := supp1 (mnB L0 hu i j N Z q) v
abbrev wB2 (q : Fin 3) (v : ℝ) : Space DIM := supp1 (mnB2 L0 hu i j N Z q) v

/-- Clock and state powers. -/
abbrev mnA (q : Fin N.profiles.count) : ℝ := ((AQ q : ℚ) : ℝ)
abbrev mnBU (q : Fin N.profiles.count) : ℝ := ((LU.I.β q : ℚ) : ℝ)
abbrev mnBO (q : Fin N.profiles.count) : ℝ := ((LO.I.β q : ℚ) : ℝ)

/-- Left-passage amplitude at the clock after the left trim. -/
def mnAmpUL (q : Fin N.profiles.count) : TerminalExpression Qc :=
  mnAmp (Qc := Qc) L0 hu i j N Z R1 hR1 (mnXC (Qc := Qc) L0 hu i j N Z Δ D Bf Nf Rf hRf)
    (mnA L0 hu N q * Δ)
    (wT L0 hu i j N Z 0 (mnA L0 hu N q) + wB L0 hu i j N Z 0 (mnBU L0 hu N Z LU q) +
      wB L0 hu i j N Z 2 (mnBU L0 hu N Z LU q * Δ)) (mnBU L0 hu N Z LU q) q

/-- Left-passage amplitude at the clock after the left one-rate passage. -/
def mnAmpUR (q : Fin N.profiles.count) : TerminalExpression Qc :=
  mnAmp (Qc := Qc) L0 hu i j N Z R1 hR1 (mnXC (Qc := Qc) L0 hu i j N Z Δ D Bf Nf Rf hRf)
    (mnBU L0 hu N Z LU q * (ΔW / κr))
    (wB2 L0 hu i j N Z 0 (mnA L0 hu N q) + wB L0 hu i j N Z 0 (mnBU L0 hu N Z LU q) +
      wB L0 hu i j N Z 2 (mnBU L0 hu N Z LU q * Δ)) (mnBU L0 hu N Z LU q) q

/-- The left one-rate passage arguments (third stage). -/
def mnψC : Fin NU → TerminalExpression Qc :=
  Fin.addCases (fun _ => .mul (.constant (1 / (LU.Da : ℝ)))
    (.add (mnCB2 (Qc := Qc) L0 hu i j N Z 0) (.add (.mul (.constant (-1)) (mnCT (Qc := Qc) L0 hu i j N Z 0))
      (.constant (-Δ)))))
  (Fin.addCases (fun l => mnAmpUL (Qc := Qc) L0 hu i j N Z Δ D LU Bf Nf Rf hRf R1 hR1 (LU.I.τ (.inl l)))
  (Fin.addCases (fun l => mnAmpUR (Qc := Qc) L0 hu i j N Z Δ ΔW κr D LU Bf Nf Rf hRf R1 hR1
      (LU.I.τ (.inr (.inl l))))
  (Fin.addCases (fun _ => .constant 0)
    (fun s => Fin.lastCases (.constant ((LU.I.κ : ℝ) * (ΔW / κr)))
      (fun t => Fin.addCases
        (fun u => Fin.lastCases (mnCB (Qc := Qc) L0 hu i j N Z 2)
          (fun l => .coordinate (mnX L0 hu i j N Z (mbLO L0 hu N Z l))) u)
        (fun s' => mnAmpUL (Qc := Qc) L0 hu i j N Z Δ D LU Bf Nf Rf hRf R1 hR1
          (LU.I.τ (.inr (.inr s')))) t) s))))

/-- Middle-passage amplitudes (fourth stage). -/
def mnAmpML (l : Fin mL) : TerminalExpression Qc :=
  mnAmp (Qc := Qc) L0 hu i j N Z R2 hR2 (mnXD (Qc := Qc) L0 hu i j N Z Δ D Bf Nf Rf hRf)
    ((D.β (D.σ (.inl l)) : ℝ) * (ΔW / κr))
    (wB2 L0 hu i j N Z 0 (D.a (D.σ (.inl l)) : ℝ) + wB L0 hu i j N Z 0 (D.β (D.σ (.inl l)) : ℝ) +
      wB L0 hu i j N Z 2 ((D.β (D.σ (.inl l)) : ℝ) * Δ)) (D.β (D.σ (.inl l)) : ℝ) (D.σ (.inl l))

def mnAmpMR (l : Fin mR) : TerminalExpression Qc :=
  mnAmp (Qc := Qc) L0 hu i j N Z R2 hR2 (mnXD (Qc := Qc) L0 hu i j N Z Δ D Bf Nf Rf hRf)
    ((D.β (D.σ (.inr l)) : ℝ) * (ΔW / κr))
    (wB2 L0 hu i j N Z 1 (D.a (D.σ (.inr l)) : ℝ) + wB L0 hu i j N Z 0 (D.β (D.σ (.inr l)) : ℝ) +
      wB L0 hu i j N Z 2 ((D.β (D.σ (.inr l)) : ℝ) * Δ) +
      wB2 L0 hu i j N Z 2 (D.β (D.σ (.inr l)) : ℝ)) (D.β (D.σ (.inr l)) : ℝ) (D.σ (.inr l))

/-- The middle mixed passage arguments (fourth stage). -/
def mnψD : Fin NM → TerminalExpression Qc :=
  Fin.addCases (fun _ => .add (mnCB2 (Qc := Qc) L0 hu i j N Z 1)
    (.mul (.constant (-1)) (mnCB2 (Qc := Qc) L0 hu i j N Z 0)))
  (Fin.addCases (fun _ => .mul (.constant (D.κ : ℝ)) (mnCB2 (Qc := Qc) L0 hu i j N Z 2))
  (Fin.addCases (fun l => mnAmpML (Qc := Qc) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf R2 hR2 l)
  (Fin.addCases (fun l => mnAmpMR (Qc := Qc) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf R2 hR2 l)
  (Fin.addCases (fun _ => .constant 0)
    (fun s => Fin.lastCases (mnCB (Qc := Qc) L0 hu i j N Z 2)
      (fun t => .coordinate (mnX L0 hu i j N Z (mbLO L0 hu N Z t))) s)))))

/-- Last-stretch amplitudes (last stage). -/
def mnAmpOL (q : Fin N.profiles.count) : TerminalExpression Qc :=
  mnAmp (Qc := Qc) L0 hu i j N Z R3 hR3 (mnXE (Qc := Qc) L0 hu i j N Z Δ D Bf Nf Rf hRf)
    (mnBO L0 hu N Z LO q * (ΔW / κr))
    (wB2 L0 hu i j N Z 1 (mnA L0 hu N q) + wB L0 hu i j N Z 0 (mnBO L0 hu N Z LO q) +
      wB L0 hu i j N Z 2 (mnBO L0 hu N Z LO q * Δ) + wB2 L0 hu i j N Z 2 (mnBO L0 hu N Z LO q)) (mnBO L0 hu N Z LO q) q

def mnAmpOR (q : Fin N.profiles.count) : TerminalExpression Qc :=
  mnAmp (Qc := Qc) L0 hu i j N Z R3 hR3 (mnXE (Qc := Qc) L0 hu i j N Z Δ D Bf Nf Rf hRf)
    (-(mnA L0 hu N q * Δ) + 2 * (mnBO L0 hu N Z LO q * (ΔW / κr)))
    (wT L0 hu i j N Z 2 (mnA L0 hu N q) + wB L0 hu i j N Z 0 (mnBO L0 hu N Z LO q) +
      wB L0 hu i j N Z 2 (mnBO L0 hu N Z LO q * Δ) + wB2 L0 hu i j N Z 2 (mnBO L0 hu N Z LO q)) (mnBO L0 hu N Z LO q) q

/-- The one-rate kernel arguments of the letter. -/
def mnArgs : Fin NO → TerminalExpression Qc :=
  Fin.addCases (fun _ => .mul (.constant (1 / (LO.Da : ℝ)))
    (.add (mnCT (Qc := Qc) L0 hu i j N Z 2) (.add (.mul (.constant (-1)) (mnCB2 (Qc := Qc) L0 hu i j N Z 1))
      (.constant (-Δ)))))
  (Fin.addCases (fun l => mnAmpOL (Qc := Qc) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3 (LO.I.τ (.inl l)))
  (Fin.addCases (fun l => mnAmpOR (Qc := Qc) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3
      (LO.I.τ (.inr (.inl l))))
  (Fin.addCases (fun _ => .constant 0)
    (fun s => Fin.lastCases (.constant ((LO.I.κ : ℝ) * (ΔW / κr)))
      (fun t => Fin.addCases
        (fun u => Fin.lastCases (mnCB (Qc := Qc) L0 hu i j N Z 2)
          (fun l => .coordinate (mnX L0 hu i j N Z (mbLO L0 hu N Z l))) u)
        (fun s' => mnAmpOL (Qc := Qc) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3
          (LO.I.τ (.inr (.inr s')))) t) s))))

/-- The state after the middle passage. -/
def mnG4 : TerminalExpression Qc :=
  .add (mnG1 (Qc := Qc) L0 hu i j N Z Δ D Bf Nf Rf hRf)
    (.add (.constant (ΔW / κr)) (.add (.primitive 0 []) (.add (mnCB2 (Qc := Qc) L0 hu i j N Z 2) (.primitive 1 []))))

/-- The output tie. -/
def mnOut : TerminalExpression Qc :=
  .add (mnV2 (Qc := Qc) L0 hu i j N Z Δ D Bb Nb Rb hRb)
    (.add (.mul (.constant (-1)) (mnG4 (Qc := Qc) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf))
      (.constant (-(ΔW / κr))))

/-- The last-stage ties. -/
def mnψE : Fin (NO + 1) → TerminalExpression Qc :=
  Fin.append (mnArgs (Qc := Qc) L0 hu i j N Z Δ ΔW κr D LO Bf Nf Rf hRf R3 hR3)
    (fun _ => mnOut (Qc := Qc) L0 hu i j N Z Δ ΔW κr D Bf Nf Rf hRf Bb Nb Rb hRb)

/-- The kernel row. -/
def mnT0 : TerminalExpression Qc :=
  .add (.coordinate (mnS L0 hu i j N Z (Fin.natAdd NO 0))) (.mul (.constant (-1)) (.primitive 2 []))

end Hilbert16.TerminalAnnuli

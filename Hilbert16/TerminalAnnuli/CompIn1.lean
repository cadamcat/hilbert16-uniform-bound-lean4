import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.CompLetter
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.LBGraph
import Hilbert16.TerminalAnnuli.LBLetter
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedAdmitted
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.RoomMargins
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Trimmed logarithmic letters: tie expressions

A trimmed letter computes its two bounded trims by stepped passages of the
large rooms, records the drift `A₀ L'` of the trimmed interval in one
auxiliary tie, and ties the library-kernel arguments and the output to
finite expressions in the logarithmic ties, the parameter, the auxiliary tie
and the two nested passage expressions. The library kernel itself is one
primitive call.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {nL nR r k : ℕ} (D : LogSpecData nL nR r k)
variable (M : MixedRoom D.spec) (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
variable (Δ : ℝ)

/-- The number of library-kernel arguments. -/
abbrev cNa (nL nR k : ℕ) : ℕ := 1 + (1 + (nL + (nR + (1 + (k + 1)))))

/-- The system dimension of a trimmed letter. -/
abbrev cDim : ℕ := lbDim L0 hu i j 1 (cNa nL nR k) (k := k) (r := r)

/-- The library call at the argument coordinates. -/
def cCall : Fin 1 → PrimitiveCall (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)) :=
  fun _ => ⟨cNa nL nR k, M.admitted rfl lib,
    ⟨fun q => lbS2 L0 hu i j 1 (cNa nL nR k) (Fin.castAdd 1 q), fun q q' h => by
      simpa [lbS2, Fin.ext_iff] using h⟩⟩

local notation "Q" => cCall L0 hu i j D M lib

/-- The forward trim passage. -/
def cXf : ArgsData (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)) r k where
  θL := ⟨1, lbTie L0 hu i j 1 (cNa nL nR k) 0, 0⟩
  θR := ⟨1, lbTie L0 hu i j 1 (cNa nL nR k) 0, Δ⟩
  vL := ⟨1, lbTie L0 hu i j 1 (cNa nL nR k) 1, 0⟩
  sA := 1
  iA := lbA0 L0 hu i j 1 (cNa nL nR k)
  iχ := lbChi L0 hu i j 1 (cNa nL nR k)
  iord := lbOrd L0 hu i j 1 (cNa nL nR k)

/-- The backward trim passage, in the reversed clock. -/
def cXb : ArgsData (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)) r k where
  θL := ⟨-1, lbTie L0 hu i j 1 (cNa nL nR k) 2, 0⟩
  θR := ⟨-1, lbTie L0 hu i j 1 (cNa nL nR k) 2, Δ⟩
  vL := ⟨1, lbTie L0 hu i j 1 (cNa nL nR k) 3, 0⟩
  sA := -1
  iA := lbA0 L0 hu i j 1 (cNa nL nR k)
  iχ := lbChi L0 hu i j 1 (cNa nL nR k)
  iord := lbOrd L0 hu i j 1 (cNa nL nR k)

variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')

/-- The forward trim tower. -/
abbrev cTf : TowerData Q D.spec := (cXf L0 hu i j (nL := nL) (nR := nR) Δ).tower D Rf hRf

/-- The backward trim tower. -/
abbrev cTb : TowerData Q D.reverse.spec := (cXb L0 hu i j (nL := nL) (nR := nR) Δ).tower D.reverse Rb hRb

/-- The forward trim transfer expression. -/
abbrev cIF : TerminalExpression Q :=
  iterExprX Bf (cTf L0 hu i j D M lib Δ Rf hRf).G Rf hRf Nf Nf

/-- The backward trim transfer expression. -/
abbrev cIB : TerminalExpression Q :=
  iterExprX Bb (cTb L0 hu i j D M lib Δ Rb hRb).G Rb hRb Nb Nb

/-- Coordinates of the trimmed letter. -/
abbrev cT (t : Fin 4) : TerminalExpression Q := .coordinate (lbTie L0 hu i j 1 (cNa nL nR k) t)
abbrev cA0 : TerminalExpression Q := .coordinate (lbA0 L0 hu i j 1 (cNa nL nR k))
abbrev cDr : TerminalExpression Q := .coordinate (lbB L0 hu i j 1 (cNa nL nR k) 0)

/-- The trimmed length. -/
def cLen : TerminalExpression Q :=
  .add (cT L0 hu i j D M lib 2) (.add (.mul (.constant (-1)) (cT L0 hu i j D M lib 0))
    (.constant (-(2 * Δ))))

/-- The state after the left trim. -/
def cV1 : TerminalExpression Q :=
  .add (cT L0 hu i j D M lib 1) (.add (.mul (.constant Δ) (cA0 L0 hu i j D M lib))
    (cIF L0 hu i j D M lib Δ Bf Nf Rf hRf))

/-- The state before the right trim. -/
def cV2 : TerminalExpression Q :=
  .add (cT L0 hu i j D M lib 3) (.add (.mul (.constant (-Δ)) (cA0 L0 hu i j D M lib))
    (cIB L0 hu i j D M lib Δ Bb Nb Rb hRb))

/-- The auxiliary tie: the drift of the trimmed interval. -/
def cψB (_ : Fin 1) : TerminalExpression Q := .mul (cA0 L0 hu i j D M lib) (cLen L0 hu i j D M lib Δ)

/-- The trimmed-kernel arguments. -/
def cArgs : Fin (cNa nL nR k) → TerminalExpression Q :=
  Fin.addCases (fun _ => cLen L0 hu i j D M lib Δ)
  (Fin.addCases (fun _ => .mul (.constant (D.κ : ℝ)) (cDr L0 hu i j D M lib))
  (Fin.addCases (fun l => .mul (.coordinate (lbChi L0 hu i j 1 (cNa nL nR k) (D.σ (.inl l))))
      (.mul (.affineExponential ((D.a (D.σ (.inl l)) : ℝ) * Δ)
        (supp1 (lbTie L0 hu i j 1 (cNa nL nR k) 0) (D.a (D.σ (.inl l)) : ℝ) +
          supp1 (lbTie L0 hu i j 1 (cNa nL nR k) 1) (D.β (D.σ (.inl l)) : ℝ) +
          supp1 (lbA0 L0 hu i j 1 (cNa nL nR k)) ((D.β (D.σ (.inl l)) : ℝ) * Δ)))
        (.analytic _ (expOp R' hR') (fun _ => .mul (.constant (D.β (D.σ (.inl l)) : ℝ))
          (cIF L0 hu i j D M lib Δ Bf Nf Rf hRf)))))
  (Fin.addCases (fun l => .mul (.coordinate (lbChi L0 hu i j 1 (cNa nL nR k) (D.σ (.inr l))))
      (.mul (.affineExponential (-((D.a (D.σ (.inr l)) : ℝ) * Δ))
        (supp1 (lbTie L0 hu i j 1 (cNa nL nR k) 2) (D.a (D.σ (.inr l)) : ℝ) +
          supp1 (lbTie L0 hu i j 1 (cNa nL nR k) 1) (D.β (D.σ (.inr l)) : ℝ) +
          supp1 (lbA0 L0 hu i j 1 (cNa nL nR k)) ((D.β (D.σ (.inr l)) : ℝ) * Δ) +
          supp1 (lbB L0 hu i j 1 (cNa nL nR k) 0) (D.β (D.σ (.inr l)) : ℝ)))
        (.analytic _ (expOp R' hR') (fun _ => .mul (.constant (D.β (D.σ (.inr l)) : ℝ))
          (cIF L0 hu i j D M lib Δ Bf Nf Rf hRf)))))
  (Fin.addCases (fun _ => .constant 0)
    (fun s => Fin.lastCases (cA0 L0 hu i j D M lib)
      (fun t => .coordinate (lbOrd L0 hu i j 1 (cNa nL nR k) t)) s)))))

/-- The output tie. -/
def cOut : TerminalExpression Q :=
  .add (cV2 L0 hu i j D M lib Δ Bb Nb Rb hRb)
    (.add (.mul (.constant (-1)) (cV1 L0 hu i j D M lib Δ Bf Nf Rf hRf))
      (.mul (.constant (-1)) (cDr L0 hu i j D M lib)))

/-- All second-stage ties. -/
def cψE : Fin (cNa nL nR k + 1) → TerminalExpression Q :=
  Fin.append (cArgs L0 hu i j D M lib Δ Bf Nf Rf hRf R' hR')
    (fun _ => cOut L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb)

/-- The kernel row. -/
def cT0 : TerminalExpression Q :=
  .add (.coordinate (lbS2 L0 hu i j 1 (cNa nL nR k) (Fin.natAdd (cNa nL nR k) 0)))
    (.mul (.constant (-1)) (.primitive 0 []))

end Hilbert16.TerminalAnnuli

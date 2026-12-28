import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CollectedTerms
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.NetWidthProduct
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SpanCosts
/-! # Monomial products of lifted formulas

Read an arithmetic product after exposing the monomials already
named by the table. Impose the same condition on each independent
argument of an analytic expression and on the input of a jet.
Source: `05-elimination.tex:264–281,283–317,419–423,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r d l M K : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {f g : PacketFormula d l M K} {γ : Space M}

def coveredFormula (R : LiftRequest X I L) (f : PacketFormula d l M K) : Prop :=
  Packages.FormulaPacketClosure source → f.allReadings R.coveredOrder

namespace coveredFormula

theorem base {i : Fin d} : R.coveredFormula (.base i : PacketFormula d l M K) :=
  fun _ => .base coveredOrder.zero i

theorem ordinary {i : Fin l} : R.coveredFormula (.ordinary i : PacketFormula d l M K) :=
  fun _ => .ordinary coveredOrder.zero i

theorem const {a : ℝ} : R.coveredFormula (.const a : PacketFormula d l M K) :=
  fun _ => .const coveredOrder.zero a

theorem monomial (paid : R.coveredOrder γ) :
    R.coveredFormula (.monomial γ : PacketFormula d l M K) :=
  fun _ => .monomial paid

theorem add (h : R.coveredFormula f) (j : R.coveredFormula g) : R.coveredFormula (f.add g) :=
  fun calculus => (h calculus).add (j calculus)

theorem mul (h : R.coveredFormula f) (j : R.coveredFormula g) : R.coveredFormula (f.mul g) :=
  fun calculus => (h calculus).mul (j calculus) (fun _ _ => coveredOrder.add calculus)

theorem deriv (h : R.coveredFormula f) (i : Fin l) : R.coveredFormula (.deriv i f) :=
  fun calculus => (h calculus).deriv coveredOrder.zero i

theorem freeDeriv (h : R.coveredFormula f) (i : Fin K) : R.coveredFormula (.freeDeriv i f) :=
  fun calculus => (h calculus).freeDeriv coveredOrder.zero i

theorem analytic {s : ℕ} {fs : Fin s → PacketFormula d l M K} {G : ComplexSpace s → ℂ}
    {O : Set (ComplexSpace s)} (h : ∀ i, R.coveredFormula (fs i)) :
    R.coveredFormula (.analytic s G O fs) :=
  fun calculus => .analytic coveredOrder.zero G O (fun i => h i calculus)

theorem logUnit {c : ℝ} {a : Space l} :
    R.coveredFormula (.logUnit c a : PacketFormula d l M K) :=
  analytic (fun _ => ordinary)

theorem diff (h : R.coveredFormula f) (j : R.coveredFormula g) : R.coveredFormula (f.diff g) :=
  add h (mul const j)

theorem pow (h : R.coveredFormula f) (j : ℕ) : R.coveredFormula (f.pow j) := by
  induction j with
  | zero => exact const
  | succ j ih => exact ih.mul h

theorem width_equation {power : ℕ} : R.coveredFormula (Replacement.widthEquation d l M K power) :=
  diff ordinary (mul (pow base power) ordinary)

theorem numerator (j : Fin d) (ν μ : Space M)
    (h : R.coveredFormula g) (cost : R.coveredOrder μ) :
    R.coveredFormula ((PacketFormula.numeratorUnit j g ν).mul (.monomial (ν + μ))) :=
  fun calculus => .numerator j g ν μ ((mul base (mul h (monomial cost))) calculus)

#print axioms mul
#print axioms analytic
#print axioms width_equation
#print axioms numerator

end coveredFormula

def coveredInstruction (R : LiftRequest X I L) : Instruction → Prop
  | .absorb f => R.coveredFormula f
  | _ => True

end Hilbert16.CleanRoom.LiftRequest

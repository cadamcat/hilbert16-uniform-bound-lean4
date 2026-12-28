import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CommonArguments
import Hilbert16.CleanRoom.CommonRadii
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OperandPositions
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.Retest.PrefixSupport
/-! # The common width on the operand tree

Keep every assigned slot and every matching of occurrences.
Changing the scale affects only the argument estimates and
the relative corrections of the monomials.
Source: `05-elimination.tex:264–332,403–435,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' acc prec pw order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {p : CommonInputs U W R.mode.fresh}
  {N slot : ℕ → ℕ}

set_option maxHeartbeats 1300000 in
def Operand.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M) {f : U.Expression} {g : W.Expression}
    (cmp : R.Operand V slot R.ambientReferenceTransverse pw order prec p f g) (high : acc ≤ prec) :
    R.Operand V slot R.ambientReferenceWidth (R.mode.power * pw) order acc p f g := by
  induction cmp with
  | base same => exact .base same
  | ordinary i => exact .ordinary i
  | const c => exact .const c
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | mul split _ _ h₁ h₂ => exact .mul split h₁ h₂
  | deriv i _ h => exact .deriv i h
  | freeDeriv i _ h => exact .freeDeriv i h
  | derivSum i _ h => exact .derivSum i h
  | derivProduct i _ h => exact .derivProduct i h
  | derivComposition i _ h => exact .derivComposition i h
  | freeDerivSum i _ h => exact .freeDerivSum i h
  | freeDerivProduct i _ h => exact .freeDerivProduct i h
  | freeDerivComposition i _ h => exact .freeDerivComposition i h
  | analytic σ calls _ args => exact .analytic σ (calls.in_width calculus keep high) args
  | jet fromJet => exact .jet fromJet
  | unchanged ok => exact .unchanged (ok.in_width calculus keep high)
  | corrected ok => exact .corrected (ok.in_width calculus keep high)
  | correctedWidth split ok _ h => exact .correctedWidth split (ok.in_width calculus keep high) h
  | correctedAgain split inside ok _ _ h₁ h₂ =>
      exact .correctedAgain split inside (ok.in_width calculus keep high) h₁ h₂
  | storedProduct many _ h => exact .storedProduct many h
  | collect many _ h => exact .collect many h

theorem operands.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M)
    (cmp : R.operands V R.ambientReferenceTransverse N order prec) (high : acc ≤ prec) :
    R.operands V R.ambientReferenceWidth (fun i => R.mode.power * N i) order acc := by
  obtain ⟨τ, mono, start, each⟩ := cmp
  refine ⟨τ, mono, start, ?_⟩
  intro i hi q hq
  obtain ⟨store, solve⟩ := each i hi q hq
  refine ⟨?_, solve⟩
  intro f write
  obtain ⟨s, hs, size, g, project, dest, retain, ⟨op⟩⟩ := store f write
  exact ⟨s, hs, size, g, project, dest, retain, ⟨op.in_width calculus keep high⟩⟩

theorem relativeWidths.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M)
    (cmp : R.relativeWidths V R.ambientReferenceTransverse N order prec) (high : acc ≤ prec) :
    R.relativeWidths V R.ambientReferenceWidth (fun i => R.mode.power * N i) order acc := by
  intro i hi c hc _ γ unit factor
  obtain ⟨j, hj, offset, d, hd, project, ν, mult, retain, same, active, rel⟩ :=
    cmp i hi c hc γ unit factor
  exact ⟨j, hj, offset, d, hd, project, ν, mult, retain, same, active,
    rel.in_width calculus keep high⟩

theorem relativeDivisors.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M)
    (cmp : R.relativeDivisors V R.ambientReferenceTransverse N order prec) (high : acc ≤ prec) :
    R.relativeDivisors V R.ambientReferenceWidth (fun i => R.mode.power * N i) order acc := by
  intro i hi q hq _ f store γ mem neg
  obtain ⟨s, hs, g, unit, project, ν, write, reads, retain, same, uses, good, rel⟩ :=
    cmp i hi q hq f store γ mem neg
  exact ⟨s, hs, g, unit, project, ν, write, reads, retain, same, uses, good,
    rel.in_width calculus keep high⟩

theorem argumentComparisons.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M)
    (cmp : R.argumentComparisons V R.ambientReferenceTransverse N order prec) (high : acc ≤ prec) :
    R.argumentComparisons V R.ambientReferenceWidth (fun i => R.mode.power * N i) order acc := by
  obtain ⟨stores, calls, widths, divisors, eqs⟩ := cmp
  refine ⟨stores.in_width calculus keep high, calls.in_width calculus keep high,
    widths.in_width calculus keep high, divisors.in_width calculus keep high, ?_⟩
  intro i hi c hc active l q d b u idx read
  obtain ⟨j, hj, offset, target, l', d', b', idx', entry, project, hu, hw, retain, test⟩ :=
    eqs i hi c hc active l q d b u idx read
  exact ⟨j, hj, offset, target, l', d', b', idx', entry, project, hu, hw, retain,
    test.lower calculus high⟩

#print axioms Operand.in_width
#print axioms operands.in_width
#print axioms relativeWidths.in_width
#print axioms relativeDivisors.in_width
#print axioms argumentComparisons.in_width

end Hilbert16.CleanRoom.LiftRequest

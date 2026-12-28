import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestTerminalCorrectionAtoms
import Hilbert16.CleanRoom.Tools.RetestTerminalIdentityTaylor
import Hilbert16.CleanRoom.Tools.RetestTerminalJetPullback
import Hilbert16.CleanRoom.Tools.RetestTerminalUnknownJets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained terminal equation coefficients on independent inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)

/-- The selected ordinary parameter coordinates and the complete fixed
unknown block give one complex selector on the independent inputs. -/
def independentSelectorIndex : Fin (E.n+q) → Fin (D.n+q) :=
  Fin.addCases (fun l => Fin.castAdd q (p.ordinary l)) (Fin.natAdd D.n)

def independentComplexSelector : ComplexSpace (D.n+q) →L[ℂ] ComplexSpace (E.n+q) :=
  coordinateSelector (p.independentSelectorIndex (q := q))

/-- The complex selector leaves the original full unknown block fixed. -/
theorem independentComplexSelector_append (t : ComplexSpace D.n) (x : ComplexSpace q) :
    p.independentComplexSelector (Fin.append t x) = Fin.append (t ∘ p.ordinary) x := by
  funext l
  induction l using Fin.addCases <;> simp [independentComplexSelector,independentSelectorIndex]

/-- The given real selector and this complex selector agree on real
independent inputs, including the unknown coordinates. -/
theorem independentComplexSelector_real
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (t : Space (D.n+q)) :
    p.independentComplexSelector (fun l => (t l : ℂ)) = fun l => (π t l : ℂ) := by
  let r : Space D.n := fun l => t (Fin.castAdd q l)
  let x : Space q := fun l => t (Fin.natAdd D.n l)
  have split : Fin.append r x = t := by
    funext l
    induction l using Fin.addCases <;> simp [r,x]
  rw [← split,select]
  funext l
  induction l using Fin.addCases <;> simp [independentComplexSelector,independentSelectorIndex]

/-- Restoring the terminal owning exponent at a retained node commutes
with extending the entire zero prefix. -/
theorem raiseTerminalExponent (j : Fin E.m) (oldLast : owningTailStart j = Fin.last E.m)
    (newLast : owningTailStart (p.node j) = Fin.last D.m) (v : ℝ) :
    raiseExponent p.node (exponentOfCoordinates E.m ((PacketLabel.child j 0 v).terminalExponent oldLast)) =
      exponentOfCoordinates D.m ((PacketLabel.child (p.node j) 0 v).terminalExponent newLast) := by
  rw [terminalExponent_zeroPrefix oldLast,terminalExponent_zeroPrefix newLast]
  have eq := p.updateOwning_raise j v 0
  rw [show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero] at eq
  have zero (r : ℕ) : exponentCoordinates r (0 : Retest.FlagExponent r) = 0 := by
    rw [← exponentOfCoordinates_zero r,exponentCoordinates_ofCoordinates]
  simpa only [zero] using eq.symm

variable {TU TW : Type}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}

/-- Retention of the actual independent equation arrays identifies each
final owning coefficient as a holomorphic ordinary germ. -/
theorem terminalEquationFactor_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (sign : Bool) (j : Fin E.m) (oldLast : owningTailStart j = Fin.last E.m)
    (newLast : owningTailStart (p.node j) = Fin.last D.m) (v : ℝ) (i : Fin q) :
    (terminalEquationFactor PW sign (p.node j) newLast v i).value =ᶠ[𝓝 (fun l => ((Fin.append D.b u l : ℝ) : ℂ))]
      (terminalEquationFactor PU sign j oldLast v i).value ∘ p.independentComplexSelector := by
  apply OrdinaryCoefficient.complex_pullback_of_germ
    (terminalEquationFactor PU sign j oldLast v i) (terminalEquationFactor PW sign (p.node j) newLast v i)
    π base p.independentComplexSelector (p.independentComplexSelector_real π select)
  have read := (eqs i).1 sign (exponentOfCoordinates E.m ((PacketLabel.child j 0 v).terminalExponent oldLast))
  rw [p.raiseTerminalExponent j oldLast newLast v] at read
  exact read

/-- All terminal unknown derivatives of the retained equation
coefficients commute with the same independent ordinary pullback. -/
theorem terminalEquationJet_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (sign : Bool) (j : Fin E.m) (oldLast : owningTailStart j = Fin.last E.m)
    (newLast : owningTailStart (p.node j) = Fin.last D.m) (v : ℝ) (i : Fin q) (word : List (Fin q)) :
    terminalUnknownJet word (terminalEquationFactor PW sign (p.node j) newLast v i).value =ᶠ[
      𝓝 (fun l => ((Fin.append D.b u l : ℝ) : ℂ))]
      terminalUnknownJet word (terminalEquationFactor PU sign j oldLast v i).value ∘ p.independentComplexSelector := by
  let X := terminalEquationFactor PU sign j oldLast v i
  let Y := terminalEquationFactor PW sign (p.node j) newLast v i
  have center : p.independentComplexSelector (fun l => ((Fin.append D.b u l : ℝ) : ℂ)) =
      fun l => ((Fin.append E.b u l : ℝ) : ℂ) := by
    rw [p.independentComplexSelector_real π select,base]
  apply terminalUnknownJet_pullback p.independentComplexSelector (fun t => t ∘ p.ordinary)
    p.independentComplexSelector_append
    (by rw [center]; exact X.analytic _ X.contains_germ)
    (Y.analytic _ Y.contains_germ)
    (p.terminalEquationFactor_compare π base select eqs sign j oldLast newLast v i) word

#print axioms independentComplexSelector_real
#print axioms raiseTerminalExponent
#print axioms terminalEquationJet_compare

end Hilbert16.CleanRoom.Retention

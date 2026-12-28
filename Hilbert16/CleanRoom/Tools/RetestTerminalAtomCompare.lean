import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Pending.OrdinaryCoefficientZero
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestTerminalCorrectionAtoms
import Hilbert16.CleanRoom.Tools.RetestTerminalEquationCompare
import Hilbert16.CleanRoom.Tools.RetestTerminalIdentityTaylor
import Hilbert16.CleanRoom.Tools.RetestTerminalJetPullback
import Hilbert16.CleanRoom.Tools.RetestTerminalUnknownJets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained ordinary atoms and absent terminal equation seeds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  (P : OrdinaryImplicitProblem Tag F n q b u) (sign : Bool) (j : Fin m)
  (last : owningTailStart j = Fin.last m)

/-- A positive exponent missing from the owning seed set has zero
ordinary coefficient in every equation. -/
theorem terminalEquationFactor_absent (v : ℝ) (positive : 0 < v)
    (absent : owningExponent v ∉ (fullOwningSeeds P sign j).support) (i : Fin q) :
    ((P.equation i).tree.array sign).coeff (exponentOfCoordinates m
      ((PacketLabel.child j 0 v).terminalExponent last)) = 0 := by
  let ν := (PacketLabel.child j 0 v).terminalExponent last
  have prefixEq : PacketLabel.takePrefix ν j = 0 := by
    change PacketLabel.takePrefix ((PacketLabel.child j 0 v).terminalExponent last) j = 0
    rw [terminalExponent_zeroPrefix last]
    funext l
    have ne : (⟨l.val,lt_trans l.isLt j.isLt⟩ : Fin m) ≠ j := fun eq => (Nat.ne_of_lt l.isLt) (congrArg Fin.val eq)
    exact Function.update_of_ne ne _ _
  have value : ν j = v := by
    change (PacketLabel.child j 0 v).terminalExponent last j = v
    rw [terminalExponent_zeroPrefix last,Function.update_self]
  apply (P.equation i).tree.absent_leaf sign ν j
  rw [prefixEq,value]
  intro present
  exact absent ((fullOwningSeeds_mem P sign j (owningExponent v)).mpr ⟨positive,i,present⟩)

/-- The actual terminal Taylor tensors attached to a positive absent
seed vanish on the whole ordinary complex neighborhood. -/
theorem terminalOwningAtom_absent (v : ℝ) (positive : 0 < v)
    (absent : owningExponent v ∉ (fullOwningSeeds P sign j).support)
    (h : ℕ) (color : Fin h → Fin q) (i : Fin q) :
    terminalOwningAtom P sign j last (.tensor v h color i) =ᶠ[
      𝓝 (fun l => ((Fin.append b u l : ℝ) : ℂ))] 0 := by
  let f := terminalEquationFactor P sign j last v i
  have zero := f.eventually_zero_nhds (terminalEquationFactor_absent P sign j last v positive absent i)
  have jet := terminalUnknownJet_zeroNear (f.analytic _ f.contains_germ) zero (List.ofFn color)
  filter_upwards [jet] with z hz
  change (if v = 0 ∧ h = 0 then 0 else (1 / (h.factorial : ℂ)) * terminalUnknownJet (List.ofFn color) f.value z) = 0
  simp only [hz,Pi.zero_apply,mul_zero,ite_self]

#print axioms terminalEquationFactor_absent
#print axioms terminalOwningAtom_absent

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.Retention
open Set Filter Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : Endpoint source} (p : Retention E D) {q : ℕ} {u : Space q}
  (π : Space (D.n+q) →L[ℝ] Space (E.n+q)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {TU TW : Type}
  {PU : OrdinaryImplicitProblem TU E.F E.n q E.b u} {PW : OrdinaryImplicitProblem TW D.F D.n q D.b u}

/-- Each canonical ordinary correction atom, including the inverse of
the zero-child Jacobian, agrees under the same retained independent map. -/
theorem terminalOwningAtom_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (sign : Bool) (j : Fin E.m) (oldLast : owningTailStart j = Fin.last E.m)
    (newLast : owningTailStart (p.node j) = Fin.last D.m) (atom : OwningTaylorAtom q) :
    terminalOwningAtom PW sign (p.node j) newLast atom =ᶠ[𝓝 (fun l => ((Fin.append D.b u l : ℝ) : ℂ))]
      terminalOwningAtom PU sign j oldLast atom ∘ p.independentComplexSelector := by
  cases atom with
  | tensor v h color i =>
    filter_upwards [p.terminalEquationJet_compare π base select eqs sign j oldLast newLast v i (List.ofFn color)] with z hz
    simp only [terminalOwningAtom,Function.comp_apply] at hz ⊢
    rw [hz]
  | inverse i l =>
    have all := eventually_all.mpr (fun row => eventually_all.mpr (fun col =>
      p.terminalEquationJet_compare π base select eqs sign j oldLast newLast 0 row [col]))
    filter_upwards [all] with z hz
    have matrix : terminalOwningMatrix PW sign (p.node j) newLast z =
        terminalOwningMatrix PU sign j oldLast (p.independentComplexSelector z) := by
      ext row col
      exact hz row col
    change (terminalOwningMatrix PW sign (p.node j) newLast z)⁻¹ i l =
      (terminalOwningMatrix PU sign j oldLast (p.independentComplexSelector z))⁻¹ i l
    rw [matrix]

#print axioms terminalOwningAtom_compare

end Hilbert16.CleanRoom.Retention

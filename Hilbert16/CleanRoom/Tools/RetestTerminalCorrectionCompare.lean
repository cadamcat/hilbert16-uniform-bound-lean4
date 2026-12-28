import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestImplicitOldEntries
import Hilbert16.CleanRoom.Tools.RetestOwningPolynomialSeeds
import Hilbert16.CleanRoom.Tools.RetestTerminalAtomCompare
import Hilbert16.CleanRoom.Tools.RetestTerminalCorrectionAtoms
import Hilbert16.CleanRoom.Tools.RetestTerminalCorrectionFormula
import Hilbert16.CleanRoom.Tools.RetestTerminalEquationCompare
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Naturality of the actual final implicit correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

/-- Finite polynomial evaluation commutes with passage to the ordinary
function germ, using its fixed constant coefficient ring. -/
theorem owningPolynomial_germ {X : Type*} (l : Filter X) {q : ℕ}
    (v : OwningTaylorAtom q → X → ℂ) (poly : OwningCoefficientPolynomial q) :
    ((fun x => MvPolynomial.eval (fun atom => v atom x) poly) : Germ l ℂ) =
      MvPolynomial.eval₂Hom ((Germ.coeRingHom l).comp (Pi.constRingHom X ℂ))
        (fun atom => (v atom : Germ l ℂ)) poly := by
  induction poly using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C,MvPolynomial.eval₂Hom_C]; rfl
  | add f g hf hg =>
    rw [map_add,← hf,← hg]
    simp only [map_add]
    rfl
  | mul_X f atom hf =>
    rw [map_mul,MvPolynomial.eval₂Hom_X',← hf]
    simp only [map_mul,MvPolynomial.eval_X]
    rfl

#print axioms owningPolynomial_germ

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
  {SU : RealSquarePacketSystem PU} {SW : RealSquarePacketSystem PW}

/-- The two final owning correction polynomials agree as holomorphic
ordinary germs even when their syntactic positive seed supports differ. -/
theorem terminalCorrectionPolynomial_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (sign : Bool) (j : Fin E.m) (oldLast : owningTailStart j = Fin.last E.m)
    (newLast : owningTailStart (p.node j) = Fin.last D.m) (a : ℝ) (i : Fin q) :
    (fun z => MvPolynomial.eval (fun atom => terminalOwningAtom PW sign (p.node j) newLast atom z)
      (owningCoefficientPolynomial (fullOwningSeeds PW sign (p.node j)) (owningExponent a) i)) =ᶠ[
      𝓝 (fun l => ((Fin.append D.b u l : ℝ) : ℂ))]
      fun z => MvPolynomial.eval (fun atom => terminalOwningAtom PU sign j oldLast atom (p.independentComplexSelector z))
        (owningCoefficientPolynomial (fullOwningSeeds PU sign j) (owningExponent a) i) := by
  let center : ComplexSpace (D.n+q) := fun l => ((Fin.append D.b u l : ℝ) : ℂ)
  let U := fullOwningSeeds PU sign j
  let W := fullOwningSeeds PW sign (p.node j)
  let ρ := (Germ.coeRingHom (𝓝 center)).comp (Pi.constRingHom (ComplexSpace (D.n+q)) ℂ)
  let v (atom : OwningTaylorAtom q) := ((terminalOwningAtom PU sign j oldLast atom ∘ p.independentComplexSelector) : Germ (𝓝 center) ℂ)
  let w (atom : OwningTaylorAtom q) := ((terminalOwningAtom PW sign (p.node j) newLast atom) : Germ (𝓝 center) ℂ)
  have all (atom : OwningTaylorAtom q) : v atom = w atom := Germ.coe_eq.mpr
    (p.terminalOwningAtom_compare π base select eqs sign j oldLast newLast atom).symm
  have oldOnly (r : ℝ) (inU : owningExponent r ∈ insert 0 U.support)
      (outW : owningExponent r ∉ insert 0 W.support) (h : ℕ) (color : Fin h → Fin q) (row : Fin q) :
      v (.tensor r h color row) = 0 := by
    have pos : 0 < r := by
      rcases Set.mem_insert_iff.mp inU with zero | present
      · exact False.elim (outW (Or.inl zero))
      · exact ((fullOwningSeeds_mem PU sign j (owningExponent r)).mp present).1
    rw [all]
    exact Germ.coe_eq.mpr (terminalOwningAtom_absent PW sign (p.node j) newLast r pos
      (fun h => outW (Or.inr h)) h color row)
  have newOnly (r : ℝ) (outU : owningExponent r ∉ insert 0 U.support)
      (inW : owningExponent r ∈ insert 0 W.support) (h : ℕ) (color : Fin h → Fin q) (row : Fin q) :
      w (.tensor r h color row) = 0 := by
    have pos : 0 < r := by
      rcases Set.mem_insert_iff.mp inW with zero | present
      · exact False.elim (outU (Or.inl zero))
      · exact ((fullOwningSeeds_mem PW sign (p.node j) (owningExponent r)).mp present).1
    have atBase : p.independentComplexSelector center = fun l => ((Fin.append E.b u l : ℝ) : ℂ) := by
      rw [p.independentComplexSelector_real π select,base]
    have tend : Tendsto p.independentComplexSelector (𝓝 center) (𝓝 (fun l => ((Fin.append E.b u l : ℝ) : ℂ))) := by
      rw [← atBase]
      exact p.independentComplexSelector.continuous.continuousAt
    rw [← all]
    exact Germ.coe_eq.mpr ((terminalOwningAtom_absent PU sign j oldLast r pos
      (fun h => outU (Or.inr h)) h color row).comp_tendsto tend)
  have eq := owningCoefficientPolynomial_eval₂_compare (S := U) (T := W) ρ v w
    (fun row col => all (.inverse row col)) (fun r _ _ h color row => all (.tensor r h color row))
    oldOnly newOnly (owningExponent a) i
  apply Germ.coe_eq.mp
  rw [owningPolynomial_germ,owningPolynomial_germ]
  exact eq.symm

/-- The selected original correction tails at the two retained final
bands have identical terminal signed coefficient germs under pullback. -/
theorem terminalCorrection_compare
    (select : ∀ (t : Space D.n) (x : Space q), π (Fin.append t x) = Fin.append (t ∘ p.ordinary) x)
    (eqs : ∀ i, p.IndependentArrays π base (PU.equation i).tree (PW.equation i).tree)
    (sign : Bool) (j : Fin E.m) (oldLast : owningTailStart j = Fin.last E.m)
    (newLast : owningTailStart (p.node j) = Fin.last D.m) (a : ℝ) (i : Fin q)
    (old : AmbientCoefficientTail SU j a i) (new : AmbientCoefficientTail SW (p.node j) a i)
    (requestU : PacketRequest E.m (E.n+q) E.k (Fin.append E.b u))
    (requestW : PacketRequest D.m (D.n+q) D.k (Fin.append D.b u)) :
    (new.atlas.tree.array sign).coeff 0 = ComplexOrdinaryGerm.pullback π (π.analyticAt _) base
      ((old.atlas.tree.array sign).coeff 0) := by
  apply Subtype.ext
  change ((new.atlas.tree.array sign).coeff 0).val = ((old.atlas.tree.array sign).coeff 0).val.compTendsto π
    (base ▸ π.continuous.continuousAt)
  rw [old.terminal_formula oldLast requestU,new.terminal_formula newLast requestW,Germ.coe_compTendsto]
  apply Germ.coe_eq.mpr
  have cont : Continuous (fun t : Space (D.n+q) => fun l => (t l : ℂ)) :=
    continuous_pi fun l => Complex.continuous_ofReal.comp (continuous_apply l)
  have near := (p.terminalCorrectionPolynomial_compare π base select eqs sign j oldLast newLast a i).comp_tendsto
    (cont.continuousAt (x := Fin.append D.b u))
  filter_upwards [near] with t ht
  simpa only [Function.comp_apply,p.independentComplexSelector_real π select] using ht

#print axioms terminalCorrectionPolynomial_compare
#print axioms terminalCorrection_compare

end Hilbert16.CleanRoom.Retention

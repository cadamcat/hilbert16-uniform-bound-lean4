import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CoefficientAtomSupport
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.LiftedOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Tools.RetestTerminalCorrectionAtoms
import Hilbert16.CleanRoom.Tools.RetestTerminalUnknownJets
import Hilbert16.CleanRoom.Tools.RetestTerminalZeroTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The actual correction window and its ordinary terminal atoms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {sign : Bool} {j : Fin m} {a : ℝ} (last : owningTailStart j = Fin.last m)

namespace OwningCoefficientWindow

variable (R : OwningCoefficientWindow P sign j a) {y : ComplexSpace (n+k)} {x : ComplexSpace q}

local notation "oldOrd" => (fun l : Fin n => y (Fin.castAdd k l))
local notation "z₀" => Fin.append oldOrd x

/-- The selected original child is the same local function of the
independent unknown as the actual stored ordinary terminal coefficient. -/
theorem terminal_child_germ (room : (y,x) ∈ R.room) (v : ℝ)
    (present : v = 0 ∨ v ∈ fullOwningSeedValues P sign j ∧ v ≤ a) (i : Fin q)
    (ordinary : z₀ ∈ (terminalEquationFactor P sign j last v i).domain) :
    (fun w => R.child v (y,w) i) =ᶠ[𝓝 x]
      fun w => (terminalEquationFactor P sign j last v i).value (Fin.append oldOrd w) := by
  let f := terminalEquationFactor P sign j last v i
  have contRoom : Continuous (fun w : ComplexSpace q => (y,w)) := continuous_const.prodMk continuous_id
  have contOrd : Continuous (fun w : ComplexSpace q => Fin.append oldOrd w) := by
    apply continuous_pi
    intro l
    induction l using Fin.addCases with
    | left r => simpa only [Fin.append_left] using (continuous_const : Continuous (fun _ : ComplexSpace q => oldOrd r))
    | right r => simpa only [Fin.append_right] using (continuous_apply r : Continuous (fun w : ComplexSpace q => w r))
  filter_upwards [(R.opened.preimage contRoom).mem_nhds room,
    (f.domain_open.preimage contOrd).mem_nhds ordinary] with w hw hf
  obtain ⟨rep,value⟩ := R.actual v present (y,w) hw i
  let α := PacketLabel.child j 0 v
  have αeq := α.leaf_terminalExponent last
  have ordEq : (fun l => ordinaryGraphInput y w (Fin.castAdd k l)) = Fin.append oldOrd w := by
    funext l
    exact Fin.append_left _ _ l
  have read := (P.equation i).toPacketAtlas.terminal_identity sign (α.terminalExponent last)
  rw [αeq] at read
  have h := read rep.representative _ rep.contains (ordEq.symm ▸ hf)
  change rep.value = _ at h
  rw [ordEq] at h
  exact value.trans h

/-- Every used tensor is computed from its actual terminal ordinary
coefficient with the unknown held independent. -/
theorem terminal_tensor (room : (y,x) ∈ R.room) (v : ℝ)
    (present : v = 0 ∨ v ∈ fullOwningSeedValues P sign j ∧ v ≤ a) (i : Fin q)
    (ordinary : z₀ ∈ (terminalEquationFactor P sign j last v i).domain)
    (h : ℕ) (color : Fin h → Fin q) :
    R.atom (.tensor v h color i) (y,x) =
      terminalOwningAtom P sign j last (.tensor v h color i) z₀ := by
  rw [R.tensor _ _ _ _ _ room,terminalOwningAtom]
  rw [(unknownWirtingerJet_eventuallyEq (R.terminal_child_germ last room v present i ordinary)
    (List.ofFn color)).self_of_nhds]
  dsimp only
  erw [terminalUnknownJet_append (terminalEquationFactor P sign j last v i).domain_open
    (terminalEquationFactor P sign j last v i).analytic _ _ _ ordinary]

/-- The actual inverse atom is the ordinary inverse matrix of the
zero-child terminal Jacobian. -/
theorem terminal_inverse (room : (y,x) ∈ R.room)
    (ordinary : ∀ i, z₀ ∈ (terminalEquationFactor P sign j last 0 i).domain) (i l : Fin q) :
    R.atom (.inverse i l) (y,x) = terminalOwningAtom P sign j last (.inverse i l) z₀ := by
  let A (t : OwningTaylorAtom q) := R.atom t (y,x)
  let M := terminalOwningMatrix P sign j last z₀
  let B : Matrix (Fin q) (Fin q) ℂ := fun row col => A (.inverse row col)
  have entry (row col : Fin q) : A (.tensor 0 1 (fun _ => col) row) = M row col := by
    have read := R.terminal_tensor last room 0 (.inl rfl) row (ordinary row) 1 (fun _ => col)
    simpa [A,M,terminalOwningAtom,terminalOwningMatrix,List.ofFn_succ,List.ofFn_zero] using read
  have linear (v : ComplexSpace q) : owningLinearTerm A v = M.mulVec v := by
    funext row
    unfold owningLinearTerm Matrix.mulVec dotProduct
    simp only [Fin.prod_univ_one]
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin q))
    intro c
    have color : c = fun _ => c 0 := by
      funext t
      exact congrArg c (Subsingleton.elim t 0)
    conv_lhs => rw [color]
    rw [entry]
    rfl
  have inverse (v : ComplexSpace q) : owningInverseTerm A v = B.mulVec v := rfl
  have left : B * M = 1 := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec,← linear,← inverse,Matrix.one_mulVec]
    exact (R.inverse _ room).1 v
  have eq := Matrix.inv_eq_left_inv left
  exact (congrArg (fun N : Matrix (Fin q) (Fin q) ℂ => N i l) eq).symm

/-- The actual independent correction equals the canonical finite
polynomial of its terminal ordinary equation atoms. -/
theorem terminal_value (room : (y,x) ∈ R.room)
    (ordinary : ∀ v, v = 0 ∨ v ∈ fullOwningSeedValues P sign j ∧ v ≤ a →
      ∀ i, z₀ ∈ (terminalEquationFactor P sign j last v i).domain) (i : Fin q) :
    R.value i (y,x) = MvPolynomial.eval (fun atom => terminalOwningAtom P sign j last atom z₀)
      (owningCoefficientPolynomial (fullOwningSeeds P sign j) (owningExponent a) i) := by
  let poly := owningCoefficientPolynomial (fullOwningSeeds P sign j) (owningExponent a) i
  change MvPolynomial.eval (fun atom => R.atom atom (y,x)) poly = _
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro atom allowed _
  have h := owningCoefficientPolynomial_allowed (fullOwningSeeds P sign j) (owningExponent a) i atom allowed
  cases atom with
  | inverse row col => exact R.terminal_inverse last room (ordinary 0 (.inl rfl)) row col
  | tensor v d color row =>
    have present : v = 0 ∨ v ∈ fullOwningSeedValues P sign j ∧ v ≤ a := by
      rcases Set.mem_insert_iff.mp h.1 with zero | pos
      · exact Or.inl (congrArg Prod.fst (congrArg ofLex zero))
      · exact Or.inr ⟨(fullOwningSeeds_mem P sign j (owningExponent v)).mp pos,
          Prod.Lex.monotone_fst _ _ h.2⟩
    exact R.terminal_tensor last room v present row (ordinary v present row) d color

end OwningCoefficientWindow

#print axioms OwningCoefficientWindow.terminal_tensor
#print axioms OwningCoefficientWindow.terminal_inverse
#print axioms OwningCoefficientWindow.terminal_value

end Hilbert16.Blueprint

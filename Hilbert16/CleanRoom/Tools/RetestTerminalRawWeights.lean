import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RawTaylorFibers
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryCoefficientZero
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Tools.RetestTerminalCorrectionAtoms
import Hilbert16.CleanRoom.Tools.RetestTerminalCorrectionFormula
import Hilbert16.CleanRoom.Tools.RetestTerminalIdentityTaylor
import Hilbert16.CleanRoom.Tools.RetestTerminalJetPullback
import Hilbert16.CleanRoom.Tools.RetestTerminalRawFormula
import Hilbert16.CleanRoom.Tools.RetestTerminalUnknownJets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The finite collision weights of an actual terminal raw tail -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {s : Fin (m+1)} (U : LaterTailAtlas Tag F (n+q) (Fin.append b u) s)
  (j : Fin m) (last : owningTailStart j = Fin.last m) (sign : Bool)
  (tails : AmbientCoefficientTails S)

/-- The ordinary analytic weight of a raw collision is defined even
when it does not occur in the syntactic finite raw fiber. -/
def terminalRawWeight (p : Retest.FlagExponent 1 × List (Retest.FlagExponent 1))
    (z : ComplexSpace (n+q)) : ℂ :=
  ∑ color : Fin p.2.length → Fin q,
    ((1 / (p.2.length.factorial : ℂ)) * terminalUnknownJet (List.ofFn color)
      (terminalRawFactor U j last sign (ofLex p.1).1).value z) *
      ∏ t, (terminalCorrectionFactor j sign tails (ofLex (p.2.get t)).1 (color t)).value z

/-- The actual terminal formula sums precisely these ordinary weights
over its full syntactic collision fiber. -/
theorem terminalRawFormula_sum (a : ℝ) (z : ComplexSpace (n+q)) :
    terminalRawFormula U j last a sign tails z = ∑ p ∈
      rawOwningTaylorFiber U.tree (fullOwningSeeds P sign j) sign j 0 a,
      terminalRawWeight U j last sign tails p z := by
  rw [← Finset.sum_coe_sort]
  rfl

/-- A raw child absent from the syntactic owning support has a zero
ordinary terminal coefficient. -/
theorem terminalRawFactor_absent (v : ℝ) (absent : v ∉ U.tree.children sign j 0) :
    (U.tree.array sign).coeff (exponentOfCoordinates m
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
  apply U.tree.absent_leaf sign ν j
  rwa [prefixEq,value]

/-- The actual terminal correction has zero coefficient germ wherever
the finite positive semigroup cannot generate its exponent. -/
theorem AmbientCoefficientTail.terminal_zero_outside {a : ℝ} {i : Fin q}
    (K : AmbientCoefficientTail S j a i) (last : owningTailStart j = Fin.last m)
    (request : PacketRequest m (n+q) k (Fin.append b u))
    (outside : owningExponent a ∉ implicitPositiveClosure (fullOwningSeeds P sign j)) :
    (K.atlas.tree.array sign).coeff 0 = 0 := by
  apply Subtype.ext
  rw [K.terminal_formula last request,owningCoefficientPolynomial_zero _ _ outside]
  simp only [map_zero]
  rfl

/-- A raw collision with an absent original child or an increment
outside its positive semigroup contributes the zero ordinary germ. -/
theorem terminalRawWeight_zeroNear (p : Retest.FlagExponent 1 × List (Retest.FlagExponent 1))
    (request : PacketRequest m (n+q) k (Fin.append b u))
    (absent : (ofLex p.1).1 ∉ U.tree.children sign j 0 ∨
      ∃ v ∈ p.2, v ∉ implicitPositiveClosure (fullOwningSeeds P sign j)) :
    terminalRawWeight U j last sign tails p =ᶠ[𝓝 (fun l => ((Fin.append b u l : ℝ) : ℂ))] 0 := by
  rcases absent with parent | ⟨v,hv,missing⟩
  · let f := terminalRawFactor U j last sign (ofLex p.1).1
    have zero := f.eventually_zero_nhds (terminalRawFactor_absent U j last sign _ parent)
    have near := eventually_all.mpr (fun color : Fin p.2.length → Fin q => terminalUnknownJet_zeroNear
      (f.analytic _ f.contains_germ) zero (List.ofFn color))
    filter_upwards [near] with z hz
    unfold terminalRawWeight
    apply Finset.sum_eq_zero
    intro color _
    have read := hz color
    change terminalUnknownJet (List.ofFn color) f.value z = 0 at read
    rw [show (terminalRawFactor U j last sign (ofLex p.1).1).value = f.value from rfl,read,mul_zero,zero_mul]
  · obtain ⟨t,read⟩ := List.mem_iff_get.mp hv
    have out : owningExponent (ofLex (p.2.get t)).1 ∉ implicitPositiveClosure (fullOwningSeeds P sign j) := by
      rw [owningExponent_head,read]
      exact missing
    have zeroFactor (i : Fin q) := AmbientCoefficientTail.terminal_zero_outside (j := j) (sign := sign)
      (tails j (ofLex (p.2.get t)).1 i) last request out
    have near := eventually_all.mpr (fun i : Fin q =>
      (terminalCorrectionFactor j sign tails (ofLex (p.2.get t)).1 i).eventually_zero_nhds
        (by simpa only [exponentOfCoordinates_zero] using zeroFactor i))
    filter_upwards [near] with z hz
    unfold terminalRawWeight
    apply Finset.sum_eq_zero
    intro color _
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (hz (color t)),mul_zero]

#print axioms terminalRawFormula_sum
#print axioms AmbientCoefficientTail.terminal_zero_outside
#print axioms terminalRawWeight_zeroNear

end Hilbert16.Blueprint

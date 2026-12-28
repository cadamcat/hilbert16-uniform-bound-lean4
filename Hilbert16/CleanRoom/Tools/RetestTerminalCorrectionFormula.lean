import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Tools.RetestTerminalCorrectionAtoms
import Hilbert16.CleanRoom.Tools.RetestTerminalCorrectionReads
import Hilbert16.CleanRoom.Tools.RetestTerminalCorrectionRegular
import Hilbert16.CleanRoom.Tools.RetestTerminalFormulaLaw
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The complete ordinary formula for a final owning correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {sign : Bool} {j : Fin m} {a : ℝ} {i : Fin q}
  (last : owningTailStart j = Fin.last m)

/-- The selected final correction tail records precisely the ordinary
analytic finite polynomial in the actual old equation derivatives. -/
theorem AmbientCoefficientTail.terminal_formula (K : AmbientCoefficientTail S j a i)
    (request : PacketRequest m (n+q) k (Fin.append b u)) :
    ((K.atlas.tree.array sign).coeff 0).val =
      ((fun t : Space (n+q) => MvPolynomial.eval
        (fun atom => terminalOwningAtom P sign j last atom (fun l => (t l : ℂ)))
        (owningCoefficientPolynomial (fullOwningSeeds P sign j) (owningExponent a) i)) :
        Germ (𝓝 (Fin.append b u)) ℂ) := by
  let poly := owningCoefficientPolynomial (fullOwningSeeds P sign j) (owningExponent a) i
  let f (z : ComplexSpace (n+q)) := MvPolynomial.eval (fun atom => terminalOwningAtom P sign j last atom z) poly
  apply K.data.terminal_formula S.contextData request last j rfl sign f
    (terminalOwningPolynomial_analytic P sign j last (terminalOwningMatrix_regular P sign j last) poly)
  let U := insert 0 ((fullOwningSeedValues_left_finite P sign j a).toFinset)
  have domain (v : ℝ) (hv : v ∈ U) (l : Fin q) :
      ∀ᶠ t in 𝓝 (fun l => ((Fin.append b u l : ℝ) : ℂ)),
        t ∈ (terminalEquationFactor P sign j last v l).domain :=
    (terminalEquationFactor P sign j last v l).domain_open.mem_nhds
      (terminalEquationFactor P sign j last v l).contains_germ
  have all := (eventually_all_finset U).mpr (fun v hv => eventually_all.mpr (domain v hv))
  filter_upwards [all] with t near r z hz proj
  let sample : RepresentativeAt (K.atlas.raw sign ⟨owningTailStart j,0⟩)
      ((K.atlas.raw sign ⟨owningTailStart j,0⟩).tag r) z := ⟨r,hz,rfl⟩
  obtain ⟨fixed,read,_⟩ := (K.toFixed sign).sample sample
  rw [show (K.atlas.raw sign ⟨owningTailStart j,0⟩).value r z = fixed.value from read]
  let y := (ordinaryGraphPair z).1
  let x := (ordinaryGraphPair z).2
  have inputEq : ordinaryGraphInput y x = z := ordinaryGraphInput_pair z
  have ordEq : Fin.append (fun l : Fin n => y (Fin.castAdd k l)) x = t := by
    rw [← proj,← inputEq]
    funext l
    exact (Fin.append_left _ _ l).symm
  have room : (y,x) ∈ fixed.representative.room := fixed.contains
  have nearAll (v : ℝ) (present : v = 0 ∨ v ∈ fullOwningSeedValues P sign j ∧ v ≤ a) (l : Fin q) :
      Fin.append (fun r : Fin n => y (Fin.castAdd k r)) x ∈ (terminalEquationFactor P sign j last v l).domain := by
    rw [ordEq]
    apply near v _ l
    rcases present with rfl | ⟨mem,le⟩
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      exact (fullOwningSeedValues_left_finite P sign j a).mem_toFinset.mpr ⟨mem,le⟩
  change fixed.representative.value i (y,x) = f t
  rw [fixed.representative.terminal_value last room nearAll i,ordEq]

#print axioms AmbientCoefficientTail.terminal_formula

end Hilbert16.Blueprint

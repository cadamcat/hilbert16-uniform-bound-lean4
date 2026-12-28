import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedCalculation
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Values
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The leaves of the canonical list of a presentation

The canonical list of a presentation is formed on the frame by the rules of the law of a list. Its leaves realize the
leaves of the presentation: the ordinary coordinate of a field carries the coordinate germ at exponent zero only, with
the coordinate as central value (`coordinateCore_built`), and the monomial of a member in its scales is the displayed
monomial (`monomialAtom_built`).
Source: `04-calculus.tex:185–209,315–354`; `11-counting.tex:853–879`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.PacketCalculus Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The ordinary coordinate of a field has the coordinate as central value, and its tree carries the coordinate germ at
exponent zero and nothing else. -/
theorem coordinateCore_ordinary (P : RealPacketField Tag F n b) (j : Fin n) :
    RootExpression.ordinary (fun t => t j) (fun z => z j)
      ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt b) (coordinateCore P j) := by
  refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
  · intro sign
    change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b)
      (coordinateGerm b j)).coeff (0 : Retest.FlagExponent m) = _
    rw [Retest.CoefficientArray.coeff_constantHom, ite_eq_left rfl]
    rfl
  · intro sign ν ne
    change (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b)
      (coordinateGerm b j)).coeff ν = 0
    rw [Retest.CoefficientArray.coeff_constantHom, ite_eq_right ne]

/-- The ordinary coordinate of a field realizes the coordinate of a presentation. -/
theorem coordinateCore_built (C : RealFlagCoordinates F n b) (P : RealPacketField Tag F n b) (j : Fin n) :
    (RootExpression.coordinate j : RootExpression C).built (coordinateCore P j) :=
  coordinateCore_ordinary P j

/-- The monomial of a member in its own scales realizes the monomial of a presentation. -/
theorem monomialAtom_built (C : RealFlagCoordinates F n b) {K : PacketCore Tag F n b} (X : FrameAtom K)
    (γ : Space m) : (RootExpression.monomial γ : RootExpression C).built (JointGrowth.monomialAtom X γ).core :=
  ⟨X.core, (Calculation.current_core_spec X.core γ).1⟩

#print axioms coordinateCore_ordinary
#print axioms coordinateCore_built
#print axioms monomialAtom_built

end Hilbert16.CleanRoom

import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestAlongProof
import Hilbert16.CleanRoom.Tools.RetestBackgroundHistory
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestFormulaInduction
import Hilbert16.CleanRoom.Tools.RetestFormulaLeaves
import Hilbert16.CleanRoom.Tools.RetestImplicitTransition
import Hilbert16.CleanRoom.Tools.RetestMonomialFull
import Hilbert16.CleanRoom.Tools.RetestSolvedStage
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Reduction of the finite retest to the actual regular square -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The full formal comparison of every explicit formula is preserved
along a matched history once its actual regular squares preserve the
signed scalar and background arrays. -/
theorem Retention.chronological.formulaSeriesLeaves_of_implicit
    (implicit : RetainedImplicitTransition source) {E D : Endpoint source} {p : Retention E D}
    {sub : ℕ → ℕ} (chron : p.chronological sub) : p.FormulaSeriesLeaves := by
  have background := chron.backgroundSeries_of_implicit implicit.background
  apply p.formulaSeriesLeaves_of_background_monomial background
  intro C C' oldCut newCut γ sign
  apply p.taylorTree_retained γ _ sign
  intro l dep s
  rw [oldCut.backgroundAtlas,newCut.backgroundAtlas]
  exact background l dep s

/-- The real finite replay, its exact room and clock, and all explicit
formal operations reduce to comparison of the actual regular implicit
square at each occurrence in the history. -/
theorem retestAlong_of_implicitTransition (calculus : Packages.FormulaPacketClosure source)
    (implicit : RetainedImplicitTransition source) (E J : Endpoint source) (g : Retention E.first J) :
    RetestAlong E J g :=
  retestAlong_of_formal calculus (fun _ _ _ _ chron => chron.formulaSeriesLeaves_of_implicit implicit)
    implicit.scalar E J g

#print axioms Retention.chronological.formulaSeriesLeaves_of_implicit
#print axioms retestAlong_of_implicitTransition

end Hilbert16.CleanRoom

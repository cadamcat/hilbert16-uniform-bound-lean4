import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RetestAlongHistory
import Hilbert16.CleanRoom.Tools.RetestFormulaInduction
import Hilbert16.CleanRoom.Tools.RetestReplayAdjust
import Hilbert16.CleanRoom.Tools.RetestReplayAffine
import Hilbert16.CleanRoom.Tools.RetestReplayCuts
import Hilbert16.CleanRoom.Tools.RetestReplayPassive
import Hilbert16.CleanRoom.Tools.RetestReplayStore
import Hilbert16.CleanRoom.Tools.RetestReplayStructural
import Hilbert16.CleanRoom.Tools.RetestSolvedStage
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Transport
/-! # The finite retest from its signed formal calculation rules -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The actual finite replay follows from the formal rules of the
stored expressions and the regular implicit substitutions. Every
operation also retains its real regime, clock and added room. -/
theorem replayAlongSteps_of_formal (calculus : Packages.FormulaPacketClosure source)
    (formula : RetainedFormulaSeries source) (implicit : RetainedImplicitSeries source) :
    ReplayAlongSteps source := by
  constructor
  · intro Tag M K N d G c Y B free H ready f adm ok pos can replay
    exact replayAlong_store calculus formula replay f adm ok pos can
  · intro Tag M K N L d G c c' Y B free H move ok points replay
    cases move with
    | affine c c' linear => exact replayAlong_affine replay c' linear ok
    | passive c r z hz => exact replayAlong_passive calculus replay r z hz ok points
    | «section» N => exact replayAlong_section calculus H.endpoint.history replay ok points
  · intro Tag M K N d q G c root Y B free H idx ready reg ok s strict along replay
    exact replayAlong_implicit calculus implicit H.endpoint.history replay idx reg ok s strict along
  · intro Tag M K N d G c Y B free H offset small fixed ok replay
    exact replayAlong_adjust replay offset small fixed ok
  · intro Tag M K N d G c Y B free H U W cut points replay
    exact replayAlong_narrow replay cut points
  · intro Tag M K N d G c Y B free H s strict replay
    exact replayAlong_select replay s strict

/-- The matched-history retest reduces to the retained monomial,
independent derivative and implicit-substitution coefficient laws. -/
theorem retestAlong_of_formal (calculus : Packages.FormulaPacketClosure source)
    (leaves : ∀ (E D : Endpoint source) (p : Retention E D) (sub : ℕ → ℕ),
      p.chronological sub → p.FormulaSeriesLeaves)
    (implicit : RetainedImplicitSeries source) (E J : Endpoint source) (g : Retention E.first J) :
    RetestAlong E J g :=
  retestAlong_of_steps (replayAlongSteps_of_formal calculus (retainedFormulaSeries_of_leaves leaves) implicit) E J g

#print axioms replayAlongSteps_of_formal
#print axioms retestAlong_of_formal

end Hilbert16.CleanRoom

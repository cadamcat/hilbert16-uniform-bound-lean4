import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.CleanRoom.Calculus.RetainedSymbolGerms
import Hilbert16.CleanRoom.Calculus.SolvedMarkGerms
/-! # The owning symbols of the context are read at the marks of the free paths

The retained owning symbols of a scalar have its germs band by band (`retainedSymbols_germs`). So when the context of a
square system is read at the marks of the free paths, so are the raw functions of its owning derivative symbols in the
unknowns, in the depth of each band.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:90–109,223–241,356–402`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- The raw functions of the owning symbols of the context in the unknowns are read at the marks of a chart wherever the
context is. Source: `04-calculus.tex:90–109,223–241,356–402`. -/
theorem functionsReadAtMarks_symbolRaws (V : ServedChart S.context) (context : ReadsAtMarks V.carrier V.mark S.context) :
    FunctionsReadAtMarks V.carrier V.mark (symbolRaws S) := by
  intro W ι A rooms carries seed
  obtain ⟨far, common, reads⟩ := context A rooms carries seed
  exact ⟨far, common, fun i sign j z hz ready s =>
    retainedSymbols_germs S.context S.contextData _ _ sign j _ _ _ (reads i sign j z hz ready) _ s.2.2.2.property⟩

end Hilbert16.CleanRoom

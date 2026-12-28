import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComparedHistoryIdentity
import Hilbert16.CleanRoom.Tools.ComparedHistoryMove
import Hilbert16.CleanRoom.Tools.ComparedHistoryNarrow
import Hilbert16.CleanRoom.Tools.ComparedHistorySolve
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Transport
/-! # The corresponding operations of a finite calculated history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The extra receipt required to repeat the literal product sets
of an old cut on the independently chosen corresponding field.
Smaller admitted cuts retain the same real comparison. -/
def LiteralNarrowReplay (source : RootCertificate P A) : Prop :=
  ∀ (U : Endpoint source) (O : Set (Space U.n)) (W : Set (Space U.k))
    (cut : Stage.cuttable U.slots O W) (points : ∀ a, U.anchors.point a ∈ productSet O W),
    ComparedStepAlong U (U.narrowTo O W cut points) (.narrow O W)

/-- Every actual step has a corresponding fresh replay once literal
cut admission is available. The fresh regular graph need only agree
with the old input map along each common admitted regime. -/
theorem each_compared_along (E : Endpoint source) (calculus : Packages.FormulaPacketClosure source)
    (narrow : LiteralNarrowReplay source) : E.EachStep ComparedStepAlong := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    exact ih.append (.absorb f) id (fun a => a + (Stage.store_tail Y B f ok r can).choose) rfl
      (fun _ => ((StageHistory.mk free H).compared_store calculus f adm ok pos can).withSelection.along)
  | move H M ok points ih =>
    exact ih.append M.instruction (M.input _) id rfl
      (fun _ => ((StageHistory.mk free H).compared_move calculus M ok points).along)
  | @implicit _ _ _ _ b u Y B H idx r reg ok s hs along ih =>
    exact ih.append (.solve b u idx) ((Stage.solveWithRaws Y B idx r reg).get ok).input s rfl
      (fun _ => (StageHistory.mk free H).compared_solve calculus idx reg ok s hs along)
  | adjust H offset small fixed ok ih =>
    exact ih.append .adjust id id rfl
      (fun _ => ((StageHistory.mk free H).compared_adjust offset small fixed ok).withSelection.along)
  | narrow H U W cut inside ih =>
    exact ih.append (.narrow U W) id id rfl (fun _ => narrow H.endpoint U W cut inside)
  | subsequence H s hs ih =>
    exact ih.append .select id s rfl
      (fun _ => ((StageHistory.mk free H).compared_subsequence s hs).withSelection.along)

#print axioms each_compared_along

end Hilbert16.CleanRoom.Endpoint

import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestAffineMove
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionFreeIdentity
import Hilbert16.CleanRoom.Tools.RestrictionFreeMoves
import Hilbert16.CleanRoom.Tools.RestrictionFreeSolve
import Hilbert16.CleanRoom.Tools.RestrictionFreeStore
import Hilbert16.CleanRoom.Transport
/-! # The calculations at consecutive matched chronological positions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The actual operation connecting two consecutive endpoints of a
history, with all its calculation and regime receipts. -/
inductive ActualStep : Endpoint source → Endpoint source → Instruction → Prop
  | absorb (U : Endpoint source) (f : U.Expression)
      (adm : Stage.wellFormed U.slots U.anchors f) (ok : (U.history.packet f).isSome)
      (pos : ((U.history.packet f).get ok).Positive) (can : Stage.canStore U.slots U.anchors f ok) :
      ActualStep U (U.history.absorb f adm ok pos can).endpoint (.absorb f)
  | move (U : Endpoint source) {l : ℕ} {c : Space l} (M : Move U.b c)
      (ok : (M.calculate U.slots).isSome)
      (points : RegimeAt (M.slots U.slots ok 0).core (M.sample U.k U.anchors.point)) :
      ActualStep U (U.afterMove M ok points) M.instruction
  | solve {Tag : Type} {M K l q d : ℕ} {G : FlagSignature M K}
      {c : Space l} {u : Space q} {Y : Fin (d+1) → RealPacketField Tag G (l+q) (Fin.append c u)}
      {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
      (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx)
      (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome)
      (s : ℕ → ℕ) (strict : StrictMono s)
      (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
        (fun a => eraseGraphState (B.point (s a)))) :
      ActualStep H.endpoint (H.implicit idx reg ok s strict along).endpoint (.solve c u idx)
  | adjust (U : Endpoint source) (offset : ℕ → Space (U.n+U.k))
      (small : Tendsto offset atTop (𝓝 0)) (fixed : ∀ a i, offset a (Fin.natAdd U.n (U.oldFree i)) = 0)
      (ok : RegimeAt (U.slots 0).core (fun a => U.anchors.point a + offset a)) :
      ActualStep U (U.adjustCoordinates offset small fixed ok) .adjust
  | narrow (E : Endpoint source) (U : Set (Space E.n)) (W : Set (Space E.k))
      (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point a ∈ productSet U W) :
      ActualStep E (E.narrowTo U W cut points) (.narrow U W)
  | select (U : Endpoint source) (s : ℕ → ℕ) (grows : StrictMono s) :
      ActualStep U (U.selectAnchors s grows) .select

theorem Endpoint.each_actual (E : Endpoint source) : E.EachStep ActualStep := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    exact ih.append (.absorb f) id s rfl (fun _ => ActualStep.absorb H.endpoint f adm ok pos can)
  | move H M ok points ih =>
    exact ih.append M.instruction (M.input _) id rfl (fun _ => ActualStep.move H.endpoint M ok points)
  | @implicit Tag n d q b u Y B H idx r reg ok s strict along ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    exact ih.append (.solve b u idx) J.input s rfl (fun _ => ActualStep.solve H.endpoint.history idx reg ok s strict along)
  | adjust H offset small fixed ok ih =>
    exact ih.append .adjust id id rfl (fun _ => ActualStep.adjust H.endpoint offset small fixed ok)
  | narrow H U W cut points ih =>
    exact ih.append (.narrow U W) id id rfl (fun _ => ActualStep.narrow H.endpoint U W cut points)
  | subsequence H s strict ih =>
    exact ih.append .select id s rfl (fun _ => ActualStep.select H.endpoint s strict)

namespace Retention

variable {E D : Endpoint source}

/-- At a pair of prefixes with equal scalar counts, the retained
names are determined along with the coordinate embeddings. -/
theorem eq_of_embeddings {p q : Retention E D} (node : p.node = q.node)
    (free : p.free = q.free) (ordinary : p.ordinary = q.ordinary) (count : E.d = D.d) : p = q := by
  have slots : p.slot = q.slot := by
    ext i
    exact congrArg Fin.val ((p.slot_eq_cast count i).trans (q.slot_eq_cast count i).symm)
  cases p
  cases q
  cases node
  cases free
  cases ordinary
  cases slots
  rfl

theorem passive_ordinary_eq {p q : Retention E D} (hp : p.Passive) (hq : q.Passive) :
    p.ordinary = q.ordinary := by
  ext i
  exact (hp.1 i).trans (hq.1 i).symm

theorem eq_of_sameInsertion {p q : Retention E D} (hp : p.Passive) (ins : p.sameInsertion q)
    (count : E.d = D.d) :
    p = q := eq_of_embeddings (eq_of_heq ins.1).symm (eq_of_heq ins.2.1).symm
      (passive_ordinary_eq hp ins.2.2.1) count

end Retention

#print axioms Endpoint.each_actual
#print axioms Retention.eq_of_sameInsertion

end Hilbert16.CleanRoom

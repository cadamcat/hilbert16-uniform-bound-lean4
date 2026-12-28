import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestFiniteCorrection
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.MatchedRoomHistory
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
/-! # The finite replay on one matching of the root indices -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The selected replay retains exact hits on a part of the specified matching.
Every explicit free cut admits the preimage of the final old free room, and
every correction of the replay keeps the added inputs. -/
def ReplayAlongHistory (E : Endpoint source) : Prop :=
  ∀ (J : Endpoint source) (g : Retention E.first J) (s u v : ℕ → ℕ),
    g.Primitive s → StrictMono u → StrictMono v →
    (∀ a, J.index (u a) = E.index (v a)) → FloorPlan.correctedAt (V := E) g v u →
    Reached source fun D => D.first = J ∧
      ∃ (p : Retention E D) (w : ℕ → ℕ), StrictMono w ∧ p.sameInsertion g ∧
        p.chronological (v ∘ w) ∧
        (∀ a, p.project (D.anchors.point a) = E.anchors.point (v (w a))) ∧
        p.KeepsAddedAt J (u ∘ w) ∧
        D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain) ∧
        p.CorrectionsKeepAdded

/-- An empty history admits all retained free inputs in its explicit cuts. -/
theorem StageChain.cutsAdmit_of_empty {Tag : Type} {M K N d : ℕ}
    {G : FlagSignature M K} {c : Space N} {Y : Fin (d+1) → RealPacketField Tag G N c}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k ↪o Fin K}
    (H : StageChain source free Y B) (empty : H.path = []) (old : Space K → Prop) : H.cutsAdmit old := by
  cases H <;> simp [StageChain.path, Position.append, StageChain.cutsAdmit] at empty ⊢

/-- Before any chart change, choose the common tail of the primitive
comparison. This selection preserves the added inputs exactly. -/
theorem replayAlongHistory_empty (E : Endpoint source) (empty : E.path = []) : ReplayAlongHistory E := by
  intro J g s u v prim hu hv tick _
  have first : E.first = E := by simp [Endpoint.first, empty]
  have beginReplay : ∀ (X : Endpoint source) (_ : X = E) (q : Retention X J), q.Primitive s →
      Reached source fun D => D.first = J ∧
        ∃ (p : Retention E D) (w : ℕ → ℕ), StrictMono w ∧ p.sameInsertion q ∧
          p.chronological (v ∘ w) ∧
          (∀ a, p.project (D.anchors.point a) = E.anchors.point (v (w a))) ∧
          p.KeepsAddedAt J (u ∘ w) ∧
          D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain) ∧
          p.CorrectionsKeepAdded := by
    intro X same q prim
    subst X
    obtain ⟨N, late⟩ := eventually_atTop.mp (hu.tendsto_atTop.eventually
      (prim.2.2.2.1.2.1.and prim.2.2.2.1.2.2.1))
    let w (a : ℕ) := a + N
    have hw : StrictMono w := fun _ _ h => Nat.add_lt_add_right h _
    have ready (a : ℕ) := late (w a) (Nat.le_add_left N a)
    let D := J.selectAnchors (u ∘ w) (hu.comp hw)
    have align : s ∘ (u ∘ w) = v ∘ w := by
      funext a
      exact E.history.strict.injective ((ready a).2.symm.trans (tick (w a)))
    have chron := q.chronological_initialSelect (hu.comp hw) prim
    rw [align] at chron
    refine D.reached _ ⟨(J.first_selectAnchors (u ∘ w) (hu.comp hw)).trans (by simp [Endpoint.first, prim.2.1]),
      q.selectRefined (hu.comp hw), w, hw, ⟨HEq.rfl, HEq.rfl, prim.2.2.1, rfl⟩, chron, ?_, ?_, ?_, ?_⟩
    · intro a
      exact (ready a).1.trans (congrArg E.anchors.point (congrFun align a))
    · intro a
      refine ⟨rfl, fun i l eq _ => ?_, fun i l eq _ => ?_⟩
      · obtain rfl : i = l := Fin.ext eq
        rfl
      · obtain rfl : i = l := Fin.ext eq
        rfl
    · change J.history.chain.cutsAdmit _
      exact J.history.chain.cutsAdmit_of_empty prim.2.1 _
    · apply Retention.correctionsKeepAdded_of_none
      intro c hc
      have ins : D.instructions = J.instructions ++ [.select] :=
        J.history.subsequence_instructions (u ∘ w) (hu.comp hw)
      have none : J.instructions = [] := by simp [Endpoint.instructions, prim.2.1]
      rw [ins, none, List.nil_append] at hc
      rcases c with _ | c <;> simp at hc
  exact beginReplay _ first g prim

/-- A witnessed old operation can be appended to the replay of its prefix. -/
def ReplayAlongAdvance (E E' : Endpoint source) : Prop :=
  ReplayAlongHistory E → ReplayAlongHistory E'

/-- Each constructor of a finite history has its corresponding replay.
The store and implicit steps include their actual calculated receipts. -/
structure ReplayAlongSteps (source : RootCertificate P A) : Prop where
  absorb : ∀ {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
    {free : Fin k ↪o Fin K} (H : StageChain source free Y B) (ready : Stage.Ready Y)
    (f : PacketFormula (d+1) N M K) (adm : Stage.wellFormed Y B f)
    (ok : (f.interpret Y B).isSome) (pos : ((f.interpret Y B).get ok).Positive)
    (can : Stage.canStore Y B f ok),
    ReplayAlongAdvance H.endpoint (H.absorb ready f adm ok pos can).endpoint
  move : ∀ {Tag : Type} {M K N L d : ℕ} {G : FlagSignature M K} {c : Space N} {c' : Space L}
    {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
    {free : Fin k ↪o Fin K} (H : StageChain source free Y B) (M' : Move c c')
    (ok : (M'.calculate Y).isSome) (points : RegimeAt (M'.slots Y ok 0).core (M'.sample K B.point)),
    ReplayAlongAdvance H.endpoint (H.move M' ok points).endpoint
  implicit : ∀ {Tag : Type} {M K N d q : ℕ} {G : FlagSignature M K} {c : Space N} {root : Space q}
    {Y : Fin (d+1) → RealPacketField Tag G (N+q) (Fin.append c root)}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k ↪o Fin K}
    (H : StageChain source free Y B) (idx : Fin q → Fin (d+1)) (ready : Stage.Ready Y) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))),
    ReplayAlongAdvance H.endpoint (H.implicit idx ready reg ok s strict along).endpoint
  adjust : ∀ {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
    {free : Fin k ↪o Fin K} (H : StageChain source free Y B) (offset : ℕ → Space (N+K))
    (small : Tendsto offset atTop (𝓝 0)) (fixed : ∀ a i, offset a (Fin.natAdd N (free i)) = 0)
    (ok : RegimeAt (Y 0).core (fun a => B.point a + offset a)),
    ReplayAlongAdvance H.endpoint (H.adjust offset small fixed ok).endpoint
  narrow : ∀ {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
    {free : Fin k ↪o Fin K} (H : StageChain source free Y B) (U : Set (Space N)) (W : Set (Space K))
    (cut : Stage.cuttable Y U W) (points : ∀ a, B.point a ∈ productSet U W),
    ReplayAlongAdvance H.endpoint (H.narrow U W cut points).endpoint
  select : ∀ {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
    {free : Fin k ↪o Fin K} (H : StageChain source free Y B) (s : ℕ → ℕ) (strict : StrictMono s),
    ReplayAlongAdvance H.endpoint (H.subsequence s strict).endpoint

/-- Replaying the finite list of actual operations preserves the
common matching, with a possible initial selection. -/
theorem replayAlongHistory_of_steps (steps : ReplayAlongSteps source) (E : Endpoint source) : ReplayAlongHistory E := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change ReplayAlongHistory H.endpoint
  induction H with
  | start O h => exact replayAlongHistory_empty _ rfl
  | absorb H ready f adm ok pos can ih => exact steps.absorb H ready f adm ok pos can ih
  | move H M ok points ih => exact steps.move H M ok points ih
  | implicit H idx ready reg ok s strict along ih => exact steps.implicit H idx ready reg ok s strict along ih
  | adjust H offset small fixed ok ih => exact steps.adjust H offset small fixed ok ih
  | narrow H U W cut points ih => exact steps.narrow H U W cut points ih
  | subsequence H s strict ih => exact steps.select H s strict ih

/-- The history and its explicit cuts give the entire added power room. -/
theorem retestAlong_of_replayAlongHistory {E J : Endpoint source} (g : Retention E.first J)
    (replay : ReplayAlongHistory E) : RetestAlong E J g := by
  apply retestAlong_of_history g
  intro s u v prim hu hv clock corrected r pos limit initial
  refine ⟨prim.receipt,?_⟩
  obtain ⟨Tag,M,K,N,d,G,c,Y,B,H,first,p,w,hw,ins,chron,hit,keep,cuts,_⟩ :=
    replay J g s u v prim hu hv clock corrected
  exact H.endpoint.reached _ ⟨first,p,v ∘ w,w,hw,ins,chron,keep,cuts⟩

theorem retestAlong_of_steps (steps : ReplayAlongSteps source) (E J : Endpoint source)
    (g : Retention E.first J) : RetestAlong E J g :=
  retestAlong_of_replayAlongHistory g (replayAlongHistory_of_steps steps E)

#print axioms replayAlongHistory_empty
#print axioms replayAlongHistory_of_steps
#print axioms retestAlong_of_steps

end Hilbert16.CleanRoom

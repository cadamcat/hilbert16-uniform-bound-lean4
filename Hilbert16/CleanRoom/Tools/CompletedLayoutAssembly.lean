import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ComparedFinalRoom
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.CompletedComparedLayout
import Hilbert16.CleanRoom.Tools.ConsumedTraceReplay
import Hilbert16.CleanRoom.Tools.StageCommonAlong
/-! # The whole completed layout at the corresponding reference -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E I' E' : Endpoint source} {B : Segment X I E} {C : Segment X I' E'}

/-- The recorded slots followed by the exogenous slots enumerate
all independent additions in their specified respective orders. -/
def referenceEmbedding (L : Layout B e r) : Fin (r+e) ↪ Fin (I.n+I.k) :=
  ⟨Fin.addCases L.records L.exogenous,by
    intro i j eq
    induction i using Fin.addCases <;> induction j using Fin.addCases
    all_goals simp only [Fin.addCases_left,Fin.addCases_right] at eq
    · exact congrArg (Fin.castAdd e) (L.records.injective eq)
    · exact False.elim (Set.disjoint_left.mp L.disjoint ⟨_,rfl⟩ ⟨_,eq.symm⟩)
    · exact False.elim (Set.disjoint_left.mp L.disjoint ⟨_,eq.symm⟩ ⟨_,rfl⟩)
    · exact congrArg (Fin.natAdd r) (L.exogenous.injective eq)⟩

@[simp] theorem referenceEmbedding_records (L : Layout B e r) (i : Fin r) :
    L.referenceEmbedding (Fin.castAdd e i) = L.records i := by
  change Fin.addCases (motive := fun _ => Fin (I.n+I.k)) (fun j : Fin r => L.records j) (fun j : Fin e => L.exogenous j) (Fin.castAdd e i) = _
  simp only [Fin.addCases_left]

@[simp] theorem referenceEmbedding_exogenous (L : Layout B e r) (i : Fin e) :
    L.referenceEmbedding (Fin.natAdd r i) = L.exogenous i := by
  change Fin.addCases (motive := fun _ => Fin (I.n+I.k)) (fun j : Fin r => L.records j) (fun j : Fin e => L.exogenous j) (Fin.natAdd r i) = _
  simp only [Fin.addCases_right]

theorem references (L : Layout B e r) : References B L.referenceEmbedding := by
  intro j
  rw [← L.added j]
  constructor
  · rintro ⟨i,rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i,by simp⟩
    | right i => exact Or.inr ⟨i,by simp⟩
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨Fin.castAdd e i,by simp⟩
    · exact ⟨Fin.natAdd r i,by simp⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A genuine corresponding segment on a common actual final room
carries the full regular layout, all exogenous and record positions,
and the same direct record-consumption assignment. This also applies
without any final bookkeeping, as required before a zero section. -/
theorem regular_consumes_on_compared (L : Layout B e r)
    (regular : L.Regular) (consumes : L.consumes)
    (calculus : Packages.FormulaPacketClosure source)
    {x : ℕ → Space (I.n+I.k)} {u : ℕ → ℕ} (ref : I.ComparedFieldsAt I' x u)
    (t : ℕ → ℕ) (ht : StrictMono t) (last : E.ComparedFinalRoom E' t)
    (hits : C.Hits) (idx : C.index = B.index ∘ t)
    (map : ∀ (x : Space (E'.n+E'.k)), x ∈ E'.field.core.realDomain →
      ∀ y : Space (E.n+E.k), HEq x y →
        C.input x = B.input y ∧ HEq (C.atStart x) (B.atStart y))
    (position : HEq C.retention.position B.retention.position) (oldFree : HEq C.oldFree B.oldFree)
    (extra : List (Change I.m I.k))
    (changes : HEq C.changes (B.changes ++ extra)) (bookkeeping : ∀ c ∈ extra, c.shape = none)
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c) :
    ∃ L' : Layout C e r, HEq L'.perm L.perm ∧ HEq L'.records L.records ∧
      HEq L'.exogenous L.exogenous ∧ L'.Regular ∧ L'.consumes ∧ HEq L'.referenceEmbedding L.referenceEmbedding := by
  have refCopy := ref
  obtain ⟨TagI,ZI,BI,HI,rfl,_,_,_,_⟩ := refCopy
  obtain ⟨TagE,ZE,BE,HE,rfl,points,global⟩ := last
  have exactInput (x : Space (E.n+E.k)) (hx : x ∈ HE.endpoint.field.core.realDomain) :
      C.input x = B.input x := (map x hx x HEq.rfl).1
  have exactMap (x : Space (E.n+E.k)) (hx : x ∈ HE.endpoint.field.core.realDomain) :
      C.atStart x = B.atStart x := eq_of_heq (map x hx x HEq.rfl).2
  have list := eq_of_heq changes
  have retained : HEq (C.changes.take B.changes.length) B.changes := by rw [list,List.take_left]
  obtain ⟨L',perm,records,exogenous,_,_,_,reg⟩ :=
    L.completed_compared_replay regular calculus t ht points hits idx global exactInput exactMap extra list bookkeeping
      (eq_of_heq position) (eq_of_heq oldFree)
  have read := L.consumes_replay_traced L' consumes regular ref retained records valid
  refine ⟨L',perm,records,exogenous,reg valid,read,?_⟩
  have rEq := eq_of_heq records
  have eEq := eq_of_heq exogenous
  apply heq_of_eq
  apply Function.Embedding.ext
  intro i
  induction i using Fin.addCases with
  | left i =>
    exact (referenceEmbedding_records L' i).trans ((congrArg (fun f : Fin r ↪ Fin (I.n+I.k) => f i) rEq).trans (referenceEmbedding_records L i).symm)
  | right i =>
    exact (referenceEmbedding_exogenous L' i).trans ((congrArg (fun f : Fin e ↪ Fin (I.n+I.k) => f i) eEq).trans (referenceEmbedding_exogenous L i).symm)


#print axioms referenceEmbedding
#print axioms references
#print axioms regular_consumes_on_compared

end Hilbert16.CleanRoom.Layout

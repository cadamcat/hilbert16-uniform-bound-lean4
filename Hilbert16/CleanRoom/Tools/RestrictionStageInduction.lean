import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SelectionPosition
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
/-! # Induction on the matched chronological positions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source}

/-- Comparison for one pair of actual steps with the prescribed
matching of their instructions and their unchanged insertion. -/
def AdjacentComparison (source : RootCertificate P A) : Prop :=
  ∀ {U V U' V' : Endpoint source} {i j : Instruction}
    (p : Retention U V) (out : Retention U' V'),
    p.Passive → p.sameInsertion out → U.d = V.d → U'.d = V'.d →
    ActualStep U U' i → ActualStep V V' j →
    p.step i j → p.MatchesAlongFree → out.MatchesAlongFree

/-- At each matched position there is the prescribed retention, both
actual operations, and a comparison of their instructions. -/
theorem StageReceipts.adjacent_instructions {p : Retention E D} {skip : ℕ}
    (receipts : p.StageReceipts skip) {a : ℕ} (ha : a < E.path.length) :
    ∃ (g : Retention (E.atStep a) (D.atStep (a+skip))) (s : ℕ → ℕ) (i j : Instruction),
      g.SameStage s ∧ p.sameInsertion g ∧ g.step i j ∧
      ActualStep (E.atStep a) (E.atStep (a+1)) i ∧
      ActualStep (D.atStep (a+skip)) (D.atStep (a+1+skip)) j ∧
      E.instructions[a]? = some i ∧ D.instructions[a+skip]? = some j := by
  have rel := List.forall₂_iff_get.mp receipts
  have hb : a < (D.path.drop skip).length := rel.1 ▸ ha
  let old := E.path[a]'ha
  let new := (D.path.drop skip)[a]'hb
  obtain ⟨g,s,stage,ins,step⟩ := rel.2 a ha hb
  have getOld : E.path[a]? = some old := List.getElem?_eq_getElem ha
  have getNew : D.path[a+skip]? = some new := by
    rw [Nat.add_comm a skip,← List.getElem?_drop,List.getElem?_eq_getElem hb]
  have first : E.atStep a = old.before := by
    simp [Endpoint.atStep,getOld]
  have second : D.atStep (a+skip) = new.before := by
    simp [Endpoint.atStep,getNew]
  have ri : E.instructions[a]? = some old.instruction := by
    rw [Endpoint.instructions,List.getElem?_map,getOld]
    rfl
  have rj : D.instructions[a+skip]? = some new.instruction := by
    rw [Endpoint.instructions,List.getElem?_map,getNew]
    rfl
  have oldActual := E.each_actual a old.instruction ri
  have newActual := D.each_actual (a+skip) new.instruction rj
  rw [first,second]
  rw [first] at oldActual
  rw [second,Nat.add_right_comm a skip 1] at newActual
  exact ⟨g,s,old.instruction,new.instruction,stage,ins,step,oldActual,newActual,ri,rj⟩

/-- The matched operation at the two aligned stages. -/
theorem StageReceipts.adjacent {p : Retention E D} {skip : ℕ}
    (receipts : p.StageReceipts skip) {a : ℕ} (ha : a < E.path.length) :
    ∃ (g : Retention (E.atStep a) (D.atStep (a+skip))) (s : ℕ → ℕ) (i j : Instruction),
      g.SameStage s ∧ p.sameInsertion g ∧ g.step i j ∧
      ActualStep (E.atStep a) (E.atStep (a+1)) i ∧
      ActualStep (D.atStep (a+skip)) (D.atStep (a+1+skip)) j := by
  obtain ⟨g,s,i,j,stage,ins,step,old,new,_,_⟩ := receipts.adjacent_instructions ha
  exact ⟨g,s,i,j,stage,ins,step,old,new⟩


/-- All aligned ancestors inherit the regime comparison by induction
over the actual pairs of chronological operations. -/
theorem StageReceipts.compare_at {p : Retention E D} {skip : ℕ}
    (receipts : p.StageReceipts skip) (advance : AdjacentComparison source)
    (counts : ∀ a, (E.atStep a).d = (D.atStep (a+skip)).d)
    (base : ∀ q : Retention (E.atStep 0) (D.atStep (0+skip)), p.sameInsertion q → q.MatchesAlongFree) :
    ∀ a ≤ E.path.length, ∀ q : Retention (E.atStep a) (D.atStep (a+skip)),
      p.sameInsertion q → q.MatchesAlongFree := by
  intro a
  induction a with
  | zero =>
    intro _ q ins
    exact base q ins
  | succ a ih =>
    intro ha q ins
    obtain ⟨g,s,i,j,stage,keep,step,old,new⟩ := receipts.adjacent (by omega : a < E.path.length)
    have compare := ih (by omega) g keep
    have same : g.sameInsertion q :=
      ⟨ins.1.trans keep.1.symm,ins.2.1.trans keep.2.1.symm,ins.2.2.1,
        ins.2.2.2.trans keep.2.2.2.symm⟩
    exact advance g q keep.2.2.1 same (counts a) (counts (a+1)) old new step compare

/-- Primitive comparison passes to an initial selection of the refined
chart. The selection only changes the reference sequence. -/
theorem primitive_selectRefined {g : Retention E D} {s : ℕ → ℕ} (h : g.Primitive s)
    {t : ℕ → ℕ} (strict : StrictMono t) : (g.selectRefined strict).MatchesAlongFree :=
  h.matchesAlongFree

/-- The selected initial pair inherits primitive comparison, including
the possible single initial selection in the refined chronology. -/
theorem initial_matchesAlongFree {p : Retention E D} {g : Retention E.first D.first}
    {s : ℕ → ℕ} (prim : g.Primitive s) (insertion : p.sameInsertion g)
    {skip : ℕ} (bound : skip ≤ 1) (selected : skip = 1 → D.instructions[0]? = some .select) :
    ∀ q : Retention (E.atStep 0) (D.atStep (0+skip)), p.sameInsertion q → q.MatchesAlongFree := by
  have count := initial_slot_count E D bound selected
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with rfl | rfl
  · rw [← E.first_eq_atStep,← D.first_eq_atStep] at count ⊢
    intro q keep
    have same : g.sameInsertion q :=
      ⟨keep.1.trans insertion.1.symm,keep.2.1.trans insertion.2.1.symm,keep.2.2.1,
        keep.2.2.2.trans insertion.2.2.2.symm⟩
    rw [← eq_of_sameInsertion insertion.2.2.1 same count]
    exact prim.matchesAlongFree
  · obtain ⟨t,strict,eq⟩ := D.each_selection 0 .select (selected rfl) rfl
    have point : D.first.selectAnchors t strict = D.atStep 1 := by
      rw [D.first_eq_atStep]
      exact eq
    rw [← E.first_eq_atStep,← point] at count ⊢
    intro q keep
    let g' := g.selectRefined strict
    have old : p.sameInsertion g' := insertion
    have same : g'.sameInsertion q :=
      ⟨keep.1.trans old.1.symm,keep.2.1.trans old.2.1.symm,keep.2.2.1,
        keep.2.2.2.trans old.2.2.2.symm⟩
    rw [← eq_of_sameInsertion old.2.2.1 same count]
    exact primitive_selectRefined prim strict

/-- A chronological comparison with its primitive receipt admits the
relative comparison on every final regime, once adjacent steps have
been established. -/
theorem chronological.matchesAlongFree_of_adjacent {p : Retention E D}
    {s : ℕ → ℕ} (chron : p.chronological s) {g : Retention E.first D.first}
    {u : ℕ → ℕ} (prim : g.Primitive u) (insertion : p.sameInsertion g)
    (advance : AdjacentComparison source) : p.MatchesAlongFree := by
  obtain ⟨_,pass,skip,bound,selected,steps⟩ := chron
  have receipts : p.StageReceipts skip := by
    apply List.Forall₂.imp _ steps
    rintro old new ⟨q,t,stage,ins,step,_,_⟩
    exact ⟨q,t,stage,ins,step⟩
  have len : D.path.length = E.path.length + skip := by
    have eq := steps.length_eq
    rw [List.length_drop] at eq
    by_cases hs : skip ≤ D.path.length
    · omega
    · have : skip = 1 := by omega
      have first := selected this
      have lt := (List.getElem?_eq_some_iff.mp first).choose
      simp [Endpoint.instructions] at lt
      omega
  have all := receipts.compare_at advance (receipts.count_at bound selected)
    (initial_matchesAlongFree prim insertion bound selected)
    E.path.length le_rfl
  rw [← len,E.atStep_length,D.atStep_length] at all
  exact all p ⟨HEq.rfl,HEq.rfl,pass,rfl⟩

#print axioms initial_matchesAlongFree
#print axioms chronological.matchesAlongFree_of_adjacent

#print axioms StageReceipts.adjacent
#print axioms StageReceipts.compare_at
#print axioms primitive_selectRefined

end Hilbert16.CleanRoom.Retention

import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionCofinalReplay
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRegularChanges
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionSingleChanges
import Hilbert16.Retest.PrefixSupport
/-! # Grouping the matched structural instructions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {e M K : ℕ}

/-- The matched five instructions of a regular change form the
same regular replacement on the extended chart. -/
theorem Change.replay_regular {d n m k : ℕ} (b : Space n) (z w : Space 1)
    (f : PacketFormula d (n+1) m k) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source e M K) (Replacement.regular b z w f) js) :
    ∃ c : Change M K, c.Structural ∧ c.instructions = js ∧ c.shape.isSome = true ∧
      ∀ a < e, ∀ sh, c.shape = some sh → sh.keeps (.ordinary a) (.ordinary a) := by
  unfold Replacement.regular Replacement.withFresh at matched
  obtain ⟨j₁,t₁,a₁,tail₁,rfl⟩ := List.forall₂_cons_left_iff.mp matched
  obtain ⟨j₂,t₂,a₂,tail₂,rfl⟩ := List.forall₂_cons_left_iff.mp tail₁
  obtain ⟨j₃,t₃,a₃,tail₃,rfl⟩ := List.forall₂_cons_left_iff.mp tail₂
  obtain ⟨j₄,t₄,a₄,tail₄,rfl⟩ := List.forall₂_cons_left_iff.mp tail₃
  obtain ⟨j₅,t₅,a₅,tail₅,rfl⟩ := List.forall₂_cons_left_iff.mp tail₄
  obtain rfl := List.forall₂_nil_left_iff.mp tail₅
  obtain ⟨f',read⟩ := a₁.absorb
  let b' := Fin.append (0 : Space e) b
  refine ⟨.regular b' z w f',trivial,?_,rfl,?_⟩
  · rw [read,a₂.passive,a₃.regular_affine,a₄.regular_equation,a₅.regular_solve]
    rfl
  · intro a ha sh hsh
    obtain rfl : sh = .regular b' z w := Option.some.inj hsh.symm
    exact ⟨by change a < e+n; omega,rfl⟩

private theorem Change.replay_lifted_single {m k : ℕ} (c : Change m k) (h : c.Structural)
    {i : Instruction} (one : c.instructions = [i]) {js : List Instruction}
    (matched : List.Forall₂ (LiftedInstruction source e M K) c.instructions js) :
    ∃ c' : Change M K, c'.Structural ∧ c'.instructions = js ∧
      c.shape.isSome = c'.shape.isSome ∧
      ∀ a < e, ∀ sh, c'.shape = some sh → sh.keeps (.ordinary a) (.ordinary a) := by
  rw [one] at matched
  obtain ⟨j,tail,pair,ht,rfl⟩ := List.forall₂_cons_left_iff.mp matched
  obtain rfl := List.forall₂_nil_left_iff.mp ht
  obtain ⟨U,V,U',V',p,pass,size,hm,hk,step,_,_,_⟩ := pair
  subst M K
  obtain ⟨c',struct,eq,shape,keep,_⟩ := c.replay_single h one p pass step
  exact ⟨c',struct,eq,shape,fun a ha => keep a (size ▸ ha)⟩

/-- Each structural change groups to a structural change of the
enlarged history with the same presence of a shape. -/
theorem Change.replay_lifted {m k : ℕ} (c : Change m k) (h : c.Structural) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source e M K) c.instructions js) :
    ∃ c' : Change M K, c'.Structural ∧ c'.instructions = js ∧
      c.shape.isSome = c'.shape.isSome ∧
      ∀ a < e, ∀ sh, c'.shape = some sh → sh.keeps (.ordinary a) (.ordinary a) := by
  cases c <;> try exact False.elim h
  all_goals try exact Change.replay_lifted_single _ h rfl matched
  case regular b z w f =>
    obtain ⟨c',struct,eq,shape,keep⟩ := Change.replay_regular b z w f js matched
    exact ⟨c',struct,eq,shape.symm,keep⟩
  case block d b u fs idx =>
    obtain ⟨c',struct,eq,shape,keep⟩ := Change.replay_block b u fs idx js matched
    exact ⟨c',struct,eq,shape.symm,keep⟩

/-- Group a whole matched list into its structural changes. -/
theorem Change.replay_lifted_list {m k : ℕ} (cs : List (Change m k))
    (h : ∀ c ∈ cs, c.Structural) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source e M K) (cs.flatMap Change.instructions) js) :
    ∃ cs' : List (Change M K), cs'.flatMap Change.instructions = js ∧
      (∀ c ∈ cs', c.Structural) ∧
      (cs.filterMap Change.shape).length = (cs'.filterMap Change.shape).length ∧
      ∀ a < e, ∀ sh ∈ cs'.filterMap Change.shape, sh.keeps (.ordinary a) (.ordinary a) := by
  induction cs generalizing js with
  | nil =>
    have eq : js = [] := List.forall₂_nil_left_iff.mp matched
    subst js
    exact ⟨[],rfl,by simp,rfl,by simp⟩
  | cons c cs ih =>
    let len := c.instructions.length
    have head := List.forall₂_take len matched
    have tail := List.forall₂_drop len matched
    simp only [List.flatMap_cons] at head tail
    rw [List.take_append_of_le_length (by rfl),List.take_of_length_le (by rfl)] at head
    rw [List.drop_append_of_le_length (by rfl),List.drop_of_length_le (by rfl),
      List.nil_append] at tail
    simp only [len,Nat.sub_self,List.drop_zero] at tail
    obtain ⟨c',struct,eq,shape,keep⟩ := c.replay_lifted (h c (by simp)) _ head
    obtain ⟨cs',eqs,structs,shapes,keeps⟩ := ih (fun c hc => h c (by simp [hc])) _ tail
    refine ⟨c'::cs',?_,?_,?_,?_⟩
    · rw [List.flatMap_cons,eq,eqs]
      exact List.take_append_drop _ _
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact struct
      · exact structs a ha
    · cases hc : c.shape <;> cases hc' : c'.shape <;>
        simp [List.filterMap_cons,hc,hc',shapes] at shape ⊢
    · intro a ha sh hsh
      rcases List.mem_filterMap.mp hsh with ⟨c'',mem,readShape⟩
      rcases List.mem_cons.mp mem with same | mem
      · exact keep a ha sh (same ▸ readShape)
      · exact keeps a ha sh (List.mem_filterMap.mpr ⟨c'',mem,readShape⟩)

namespace Retention

/-- Actual paired positions give the instruction relation in the
original and enlarged histories. -/
theorem StageReceipts.lifted_instructions {Y J : Endpoint source}
    {p : Retention Y J} {skip : ℕ} (receipts : p.StageReceipts skip)
    (bound : skip ≤ 1) (selected : skip = 1 → J.instructions[0]? = some .select)
    (size : J.n-Y.n = e) (hm : J.m = M) (hk : J.k = K) :
    List.Forall₂ (LiftedInstruction source e M K) Y.instructions (J.instructions.drop skip) := by
  rw [Endpoint.instructions,Endpoint.instructions,← List.map_drop,
    List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  apply List.forall₂_iff_get.mpr
  refine ⟨receipts.length_eq,?_⟩
  intro a ha hb
  let old := Y.path[a]'ha
  let new := (J.path.drop skip)[a]'hb
  obtain ⟨g,s,stage,ins,step⟩ := (List.forall₂_iff_get.mp receipts).2 a ha hb
  have getOld : Y.path[a]? = some old := List.getElem?_eq_getElem ha
  have getNew : J.path[a+skip]? = some new := by
    rw [Nat.add_comm a skip,← List.getElem?_drop,List.getElem?_eq_getElem hb]
  have first : Y.atStep a = old.before := by simp [Endpoint.atStep,getOld]
  have second : J.atStep (a+skip) = new.before := by simp [Endpoint.atStep,getNew]
  have ri : Y.instructions[a]? = some old.instruction := by
    rw [Endpoint.instructions,List.getElem?_map,getOld]
    rfl
  have rj : J.instructions[a+skip]? = some new.instruction := by
    rw [Endpoint.instructions,List.getElem?_map,getNew]
    rfl
  have oldActual := Y.each_actual a old.instruction ri
  have newActual := J.each_actual (a+skip) new.instruction rj
  rw [first] at oldActual
  rw [second] at newActual
  have earlier : new.before.Earlier J := J.before_earlier (List.mem_of_getElem? getNew)
  have names := receipts.count_at bound selected a
  rw [first,second] at names
  exact ⟨_,_,_,_,g,ins.2.2.1,ins.2.2.2.trans size,
    earlier.current.choose.symm.trans hm,(Endpoint.inputAt_free earlier).choose.trans hk,
    step,oldActual,newActual,names⟩

end Retention

namespace InductionCases

/-- The full structural prefix can be regrouped from its aligned
chronological receipts before the final exact selection and cut. -/
theorem restrictionChangesReplay (source : RootCertificate P A) :
    RestrictionChangesReplay source := by
  intro X Y I J B p q skip plain structural active pass receipts bound selected earlier len ins
  have matched := receipts.lifted_instructions bound selected ins.2.2.2.symm
    earlier.current.choose (Endpoint.inputAt_free earlier).choose.symm
  have suffix := List.forall₂_drop X.path.length matched
  rw [← B.expands,List.drop_append_of_le_length (by simp [Endpoint.instructions]),
    List.drop_of_length_le (by simp [Endpoint.instructions]),List.nil_append] at suffix
  simp only [Endpoint.instructions,List.length_map,Nat.sub_self,List.drop_zero] at suffix
  rw [List.drop_drop, Nat.add_comm skip X.path.length,← len] at suffix
  obtain ⟨cs,eq,struct,shape,keep⟩ := Change.replay_lifted_list _ structural _ suffix
  refine ⟨cs,?_,struct,shape ▸ active,keep⟩
  rw [eq,← earlier.instructions_eq]
  exact List.take_append_drop _ _

theorem restriction (origin : RootCertificate P A) : Restriction origin :=
  restriction_of_changes origin (restrictionChangesReplay origin.prepared)

#print axioms restrictionChangesReplay
#print axioms restriction

end InductionCases

end Hilbert16.CleanRoom

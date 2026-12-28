import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationRead
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedRetestFreeChanges
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedLogUnit
import Hilbert16.CleanRoom.Tools.RetestedPromotionBlock
import Hilbert16.CleanRoom.Tools.RetestedPromotionInstructions
import Hilbert16.CleanRoom.Tools.RetestedResidualGrouping
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The changes of a completed calculation replayed with added ordinary inputs

A retest may add bounded ordinary inputs in one passive block in front of the
old ones. Every structural change and every thickness is replayed as the same
kind of change. A promotion is replayed as a promotion: its stored affine
logarithm reads only the inputs with nonzero coefficient, so on the larger
chart it is the affine logarithm whose coefficients vanish on the added inputs.
Its residual is the same input, shifted past the added block.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–118,233–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences PacketFormula

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The stores of a promotion depend on its unit only through the stored formula. -/
theorem Replacement.promotionOn_formula {d n m k : ℕ} (b : Space n) (p : Promotion n m k)
    {u u' : RetestedLogUnit (n+1)} (same : (u.formula : PacketFormula d (n+1) m k) = u'.formula)
    (c : Option (PacketFormula d (n+1) m k)) :
    Replacement.promotionOn d b p u c = Replacement.promotionOn d b p u' c := by
  simp only [Replacement.promotionOn,RetestedLogUnit.width,same]

/-- The promoted input of a replayed promotion is the old one: a free input
through the free embedding, a bounded input shifted past the added block. -/
def Residual.Shifted (e : ℕ) {n n' k K : ℕ} (f : Fin k ↪o Fin K) : Residual n k → Residual n' K → Prop
  | .bounded i, .bounded j => j.val = e + i.val
  | .free i, .free j => f i = j
  | _, _ => False

/-- The literal stores and solve of a promotion, replayed with `e` added
ordinary inputs, are the stores and solve of a promotion of the larger chart.
Its exponent is the old one on the larger flag, its affine remainder is the old
one extended by zero, and it consumes the same input: a free input through the
given free embedding, a bounded input shifted past the added block.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:100–118,254–269`. -/
theorem Change.replay_lifted_promotion {d n m k e M K : ℕ} (f : Fin k ↪o Fin K)
    (b : Space n) (p : Promotion n m k) (c : Option (PacketFormula d (n+1) m k)) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source e M K) (Replacement.promotion d b p c) js) :
    ∃ (q : Promotion (e+n) M K) (v : Option (PacketFormula d ((e+n)+1) M K)) (z : Fin m ↪o Fin M),
      js = (Change.promotion d (Fin.append (0 : Space e) b) q v).instructions ∧
      p.retains q f ∧ q.exponent = extendScaleCoefficient z p.exponent ∧ c.isSome = v.isSome ∧
      Residual.Shifted e f p.residual q.residual := by
  let u := RetestedLogUnit.original p.constant p.remainder
  have buf : List.Forall₂ (LiftedInstruction source e M K) (Replacement.promotionOn d b p u c) js := by
    rw [show u = RetestedLogUnit.original p.constant p.remainder from rfl,Replacement.promotionOn_original]
    exact matched
  obtain ⟨o,g,z,q,shift,exponent,sign,constant,_,remainder,_,formula⟩ :=
    LiftedInstruction.promotion_block b p u (RetestedLogUnit.original_remainder _ _) rfl c js buf
  have mono : StrictMono o := by
    intro i j h
    change (o i).val < (o j).val
    rw [shift,shift]
    exact Nat.add_lt_add_left h e
  have same : ((u.reindex o).formula : PacketFormula d ((e+n)+1) M K) =
      (RetestedLogUnit.original q.constant q.remainder).formula := by
    rw [← RetestedLogUnit.formula_reindex u o id g (extendScaleCoefficient z),
      RetestedLogUnit.original_formula,RetestedLogUnit.original_formula,
      PacketFormula.logUnit_map id o mono g (extendScaleCoefficient z),remainder,constant]
    rfl
  rw [Replacement.promotionOn_formula _ _ same,Replacement.promotionOn_original] at formula
  let residual : Residual (e+n) K := match p.residual with
    | .bounded i => .bounded ⟨e + i.val,by omega⟩
    | .free i => .free (f i)
  let q' : Promotion (e+n) M K := { q with residual := residual }
  refine ⟨q',_,z,formula,⟨sign.symm,constant.symm,o,?_,?_,?_,?_⟩,exponent,?_,?_⟩
  · intro i
    rw [shift]
    omega
  · intro i
    change q.remainder (o i) = p.remainder i
    rw [remainder,pad_apply]
  · intro j fresh
    change q.remainder j = 0
    rw [remainder,pad_zero o _ _ fresh]
  · cases hp : p.residual with
    | bounded i =>
      simp only [q',residual,hp]
      apply Fin.ext
      simp only [Fin.val_castSucc]
      exact shift _
    | free i => simp only [q',residual,hp]
  · cases c <;> rfl
  · cases hp : p.residual <;> simp only [q',residual,hp,Residual.Shifted]

/-- Whether a change is a promotion. -/
def Change.isPromotion {m k : ℕ} : Change m k → Bool
  | .promotion .. => true
  | _ => false

/-- A change and its replay with `e` added ordinary inputs: the literal
operations are paired, the kind of change is kept, a scaling is replayed as the
thickness which it executes, and the added inputs are kept by the new change.
Source: `05-elimination.tex:233–269,750–766`. -/
def LiftedRetestedChange (source : RootCertificate P A) (e : ℕ) {m k M K : ℕ} (a : Change m k) (b : Change M K) :
    Prop :=
  List.Forall₂ (LiftedInstruction source e M K) a.instructions b.instructions ∧ a.shape.isSome = b.shape.isSome ∧
  a.isPromotion = b.isPromotion ∧ (a.Structural ↔ b.Structural) ∧
  (b.StructuralOrThickness ∨ b.isPromotion = true) ∧
  ∀ x < e, ∀ sh, b.shape = some sh → sh.keeps (.ordinary x) (.ordinary x)

/-- The promoted input of the replayed promotion is the old one: a free
residual through the free embedding, a bounded residual shifted past the added
block. Source: `05-elimination.tex:100–118,233–269`. -/
def LiftedResidual (e : ℕ) {m k M K : ℕ} (f : Fin k ↪o Fin K) : Change m k → Change M K → Prop
  | .promotion _ _ p _, .promotion _ _ q _ => Residual.Shifted e f p.residual q.residual
  | .promotion .., _ | _, .promotion .. => False
  | _, _ => True

/-- The other data of a replayed promotion: the same signed affine remainder,
the old exponent on the larger flag, and a correction exactly when there was one. -/
def LiftedPromotion {m k M K : ℕ} (f : Fin k ↪o Fin K) : Change m k → Change M K → Prop
  | .promotion _ _ p c, .promotion _ _ q v =>
    p.retains q f ∧ (∃ z : Fin m ↪o Fin M, q.exponent = extendScaleCoefficient z p.exponent) ∧ c.isSome = v.isSome
  | .promotion .., _ | _, .promotion .. => False
  | _, _ => True

theorem LiftedResidual.of_other {e m k M K : ℕ} (f : Fin k ↪o Fin K) {c : Change m k} {d : Change M K}
    (hc : c.isPromotion = false) (hd : d.isPromotion = false) :
    LiftedResidual e f c d ∧ LiftedPromotion f c d := by
  cases c <;> cases d <;>
    first | exact ⟨trivial,trivial⟩ | exact Bool.noConfusion (show true = false from hc) |
      exact Bool.noConfusion (show true = false from hd)

/-- Every change of a completed list is replayed as a change of the larger
chart with the same literal operations.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–118,233–269,750–766`. -/
theorem Change.replay_lifted_change {m k e M K : ℕ} (f : Fin k ↪o Fin K) (c : Change m k) (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source e M K) c.instructions js) :
    ∃ d : Change M K, d.instructions = js ∧ LiftedRetestedChange source e c d ∧ LiftedResidual e f c d ∧
      LiftedPromotion f c d := by
  have ordinary (c : Change m k) (allowed : c.StructuralOrThickness) (other : c.isPromotion = false)
      (matched : List.Forall₂ (LiftedInstruction source e M K) c.instructions js) :
      ∃ d : Change M K, d.instructions = js ∧ LiftedRetestedChange source e c d ∧ LiftedResidual e f c d ∧
        LiftedPromotion f c d := by
    obtain ⟨d,eq,pairs,kind,structural,shape,keeps⟩ := c.replay_structural_or_thickness allowed js matched
    have other' : d.isPromotion = false := by
      cases d <;> first | rfl | exact False.elim kind
    exact ⟨d,eq,⟨pairs,shape,other.trans other'.symm,structural,.inl kind,keeps⟩,
      LiftedResidual.of_other f other other'⟩
  cases c <;> try exact ordinary _ trivial rfl matched
  case promotion d₀ b p v =>
    obtain ⟨q,w,z,formula,retains,exponent,present,residual⟩ := Change.replay_lifted_promotion f b p v js matched
    refine ⟨.promotion d₀ (Fin.append (0 : Space e) b) q w,formula.symm,
      ⟨formula ▸ matched,rfl,rfl,Iff.rfl,.inr rfl,?_⟩,residual,retains,⟨z,exponent⟩,present⟩
    intro x hx sh hsh
    obtain rfl : sh = .promotion (Fin.append (0 : Space e) b) q := Option.some.inj hsh.symm
    refine ⟨Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _),?_,rfl⟩
    intro same
    cases hp : p.residual <;> cases hq : q.residual <;> simp only [hp,hq,Residual.Shifted] at residual <;>
      simp only [hq,InputPlace.residual,reduceCtorEq] at same
    · rename_i i j
      have := InputPlace.ordinary.inj same
      omega
  case scaling d₀ b u z pos l hl corr =>
    let a := Change.scaling d₀ b u z pos l hl corr
    have pairs : List.Forall₂ (LiftedInstruction source e M K) a.asThickness.instructions js := by
      rw [Change.asThickness_instructions]
      exact matched
    obtain ⟨d,eq,rel,residual,promotion⟩ := ordinary a.asThickness trivial rfl pairs
    refine ⟨d,eq,⟨?_,rel.2.1,rel.2.2.1,rel.2.2.2.1,rel.2.2.2.2⟩,?_,?_⟩
    · rw [← Change.asThickness_instructions a]
      exact rel.1
    · have other : d.isPromotion = false := rel.2.2.1.symm
      exact (LiftedResidual.of_other (e := e) (c := a) f rfl other).1
    · have other : d.isPromotion = false := rel.2.2.1.symm
      exact (LiftedResidual.of_other (e := e) (c := a) f rfl other).2

/-- The list version: one change for each change of the completed list.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269`. -/
theorem Change.replay_retested_list {m k e M K : ℕ} (f : Fin k ↪o Fin K) (cs : List (Change m k))
    (js : List Instruction)
    (matched : List.Forall₂ (LiftedInstruction source e M K) (cs.flatMap Change.instructions) js) :
    ∃ ds : List (Change M K), ds.flatMap Change.instructions = js ∧
      List.Forall₂ (fun c d => LiftedRetestedChange source e c d ∧ LiftedResidual e f c d ∧
        LiftedPromotion f c d) cs ds := by
  induction cs generalizing js with
  | nil => exact ⟨[],(List.forall₂_nil_left_iff.mp matched).symm,.nil⟩
  | cons c cs ih =>
    let len := c.instructions.length
    have head := List.forall₂_take len matched
    have tail := List.forall₂_drop len matched
    simp only [List.flatMap_cons] at head tail
    rw [List.take_append_of_le_length (by rfl),List.take_of_length_le (by rfl)] at head
    rw [List.drop_append_of_le_length (by rfl),List.drop_of_length_le (by rfl),List.nil_append] at tail
    change List.Forall₂ (LiftedInstruction source e M K) (cs.flatMap Change.instructions) (js.drop len) at tail
    obtain ⟨d,hd,pair⟩ := c.replay_lifted_change f _ head
    obtain ⟨ds,hds,pairs⟩ := ih _ tail
    refine ⟨d::ds,?_,.cons pair pairs⟩
    rw [List.flatMap_cons,hd,hds]
    exact List.take_append_drop _ _

private theorem stores_at_step (E : Endpoint source) (i : ℕ) :
    Position.scalarStores (E.path.take i) = (E.atStep i).d := by
  by_cases lt : i < E.path.length
  · have eq : E.path[i]? = some E.path[i] := List.getElem?_eq_getElem lt
    rw [Endpoint.atStep, eq]
    exact Endpoint.scalarStores_before eq
  · rw [Endpoint.atStep, List.getElem?_eq_none (Nat.le_of_not_gt lt),
      List.take_of_length_le (Nat.le_of_not_gt lt)]
    exact E.scalarStores

/-- A run of selections stores no name. -/
theorem Endpoint.selections_store_nothing (D : Endpoint source) {skip : ℕ}
    (select : ∀ i < skip, D.instructions[i]? = some .select) :
    Position.scalarStores (D.path.take skip) = 0 := by
  unfold Position.scalarStores
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp hq
  rw [List.length_take] at hi
  have small : i < skip := lt_of_lt_of_le hi (min_le_left _ _)
  have inside : i < D.path.length := lt_of_lt_of_le hi (min_le_right _ _)
  have at_i := select i small
  rw [Endpoint.instructions,List.getElem?_map,List.getElem?_eq_getElem inside] at at_i
  rw [← read,List.getElem_take]
  have kind : (D.path[i]'inside).instruction = .select := Option.some.inj at_i
  rw [kind]
  rfl

namespace Retention

variable {E D : Endpoint source}

/-- After a run of selections a synchronized retest adds the same names at
every paired prefix. -/
theorem StageReceipts.count_after_selections {p : Retention E D} {skip : ℕ}
    (h : p.StageReceipts skip) (select : ∀ i < skip, D.instructions[i]? = some .select) (i : ℕ) :
    (E.atStep i).d = (D.atStep (i+skip)).d := by
  have pairs := List.forall₂_take i h
  have stores : Position.scalarStores (E.path.take i) =
      Position.scalarStores ((D.path.drop skip).take i) := by
    apply Position.scalarStores_steps
    apply pairs.imp
    rintro old new ⟨g, _, _, _, step⟩
    exact Retention.step.scalarStores g step
  rw [← stores_at_step, ← stores_at_step, Nat.add_comm i skip, List.take_add,
    Position.scalarStores_append, D.selections_store_nothing select, Nat.zero_add]
  exact stores

/-- The paired operations after a run of selections are actual operations of
the two charts with the same names. -/
theorem StageReceipts.lifted_after_selections {Y J : Endpoint source} {e M K : ℕ}
    {p : Retention Y J} {skip : ℕ} (receipts : p.StageReceipts skip)
    (select : ∀ i < skip, J.instructions[i]? = some .select)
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
  have names := receipts.count_after_selections select a
  rw [first,second] at names
  exact ⟨_,_,_,_,g,ins.2.2.1,ins.2.2.2.trans size,
    earlier.current.choose.symm.trans hm,(Endpoint.inputAt_free earlier).choose.trans hk,
    step,oldActual,newActual,names⟩

variable {X I J K : Endpoint source} {p : Retention E K}

/-- The completed changes of `B`, replayed on a retest of its end, are changes
of the retest of its start, with the same literal operations.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,793–816`. -/
theorem StageReceipts.replayed_segment {skip : ℕ} (receipts : p.StageReceipts skip)
    (select : ∀ i < skip, K.instructions[i]? = some .select)
    (B : Segment X I E) (later : J.Earlier K) (boundary : J.path.length = I.path.length + skip)
    (q : Retention I J) {u : ℕ → ℕ} (start : (B.retention.compose q).Starts (B.clock ∘ u)) :
    ∃ C : Segment X J K, C.retention = B.retention.compose q ∧ C.clock = B.clock ∘ u ∧ C.earlier = later ∧
      List.Forall₂ (fun c d => LiftedRetestedChange source (K.n-E.n) c d ∧ LiftedResidual (K.n-E.n) q.free c d ∧
        LiftedPromotion q.free c d) B.changes C.changes := by
  let flags : K.m = J.m := later.current.choose
  let free : J.k = K.k := (Endpoint.inputAt_free later).choose
  have all := receipts.lifted_after_selections select rfl flags free.symm
  have matched : List.Forall₂ (LiftedInstruction source (K.n-E.n) J.m J.k)
      (B.changes.flatMap Change.instructions) (K.instructions.drop J.path.length) := by
    have suffix := List.forall₂_drop I.path.length all
    rw [← B.expands,show I.path.length = I.instructions.length from (List.length_map _).symm,
      List.drop_left,List.drop_drop] at suffix
    have position : skip + I.instructions.length = J.path.length := by
      simp only [Endpoint.instructions,List.length_map]
      omega
    rwa [position] at suffix
  obtain ⟨cs,build,paired⟩ := Change.replay_retested_list q.free B.changes _ matched
  have expands : J.instructions ++ cs.flatMap Change.instructions = K.instructions := by
    rw [build,← later.instructions_eq,List.take_append_drop]
  exact ⟨{ retention := B.retention.compose q
           clock := B.clock ∘ u
           initial := start
           earlier := later
           sameFlag := flags.symm
           sameFree := free
           changes := cs
           expands := expands },rfl,rfl,rfl,paired⟩

end Retention

#print axioms Replacement.promotionOn_formula
#print axioms Change.replay_lifted_promotion
#print axioms Change.replay_lifted_change
#print axioms Change.replay_retested_list
#print axioms Endpoint.selections_store_nothing
#print axioms Retention.StageReceipts.count_after_selections
#print axioms Retention.StageReceipts.lifted_after_selections
#print axioms Retention.StageReceipts.replayed_segment

end Hilbert16.CleanRoom

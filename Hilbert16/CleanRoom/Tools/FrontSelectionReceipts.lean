import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RepeatedStartAncestor
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RetestCollectedStores
import Hilbert16.CleanRoom.Tools.RetestNamedTable
import Hilbert16.FlagSequences.ExponentTransport
/-! # Retests which start with a run of selections

A retest may select its anchors several times before it repeats the old
operations. Selections remember no monomial, so the paired prefixes still have
the same remembered monomials and the same collected store at every paired
position.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–239,254–281`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A run of selections remembers no monomial. -/
theorem selections_named {J : Endpoint source} {M : ℕ} :
    ∀ {skip : ℕ}, (∀ i < skip, J.instructions[i]? = some .select) →
      Factors.named M (J.instructions.take skip) = fun _ => none
  | 0, _ => rfl
  | s+1, select => by
    have prev := selections_named (J := J) (M := M) (skip := s) fun i hi => select i (by omega)
    rw [List.take_add_one,select s (by omega),Option.toList_some,Factors.named_append,prev]
    rfl

variable {E D X Y I J : Endpoint source}

/-- The paired prefixes remember the same monomials on the retained node map. -/
theorem Retention.StageReceipts.named_before_selected {p : Retention Y J} {q : Retention X I} {skip : ℕ}
    (receipt : p.StageReceipts skip) (old : X.Earlier Y) (new : I.Earlier J)
    (ins : p.sameInsertion q) (select : ∀ i < skip, J.instructions[i]? = some .select)
    (a l : ℕ) : Factors.named I.m (J.instructions.take (a+skip)) l =
      (Factors.named X.m (Y.instructions.take a) l).map (extendScaleCoefficient q.node) := by
  have exactTable : Factors.named I.m ((J.instructions.drop skip).take a) l =
      (Factors.named X.m (Y.instructions.take a) l).map (extendScaleCoefficient q.node) := by
    refine named_retained_prefix q.node (List.forall₂_take a ?_) l
    rw [Endpoint.instructions,Endpoint.instructions,← List.map_drop,
      List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    refine List.forall₂_iff_get.mpr ⟨receipt.length_eq,?_⟩
    intro a ha hb
    let u := Y.path[a]'ha
    let v := (J.path.drop skip)[a]'hb
    obtain ⟨g,s,stage,keep,step⟩ := (List.forall₂_iff_get.mp receipt).2 a ha hb
    have hu : u ∈ Y.path := List.getElem_mem _
    have hv : v ∈ J.path := List.mem_of_mem_drop (List.getElem_mem _)
    have oldArity := (Y.before_earlier hu).current.choose.symm.trans old.current.choose
    have newArity := (J.before_earlier hv).current.choose.symm.trans new.current.choose
    have getOld : Y.path[a]? = some u := List.getElem?_eq_getElem ha
    have getNew : J.path[a+skip]? = some v := by
      rw [Nat.add_comm a skip,← List.getElem?_drop,List.getElem?_eq_getElem hb]
    have first : Y.atStep a = u.before := by simp [Endpoint.atStep,getOld]
    have second : J.atStep (a+skip) = v.before := by simp [Endpoint.atStep,getNew]
    have count := receipt.count_after_front select a
    rw [first,second] at count
    exact fun _ _ aligned => step.remembered_cast count oldArity.symm newArity q.node
      (keep.1.trans ins.1.symm) aligned
  rw [Nat.add_comm a skip,List.take_add,Factors.named_append,selections_named select]
  exact exactTable

/-- The collected store at a paired position is the old one on the retained
node map. -/
theorem Retention.StageReceipts.collected_at_selected {p : Retention Y J} {q : Retention X I} {skip : ℕ}
    (receipt : p.StageReceipts skip) (old : X.Earlier Y) (new : I.Earlier J)
    (ins : p.sameInsertion q) (select : ∀ i < skip, J.instructions[i]? = some .select)
    {a : ℕ} (ha : a < Y.path.length) {j : Instruction} (get : J.instructions[a+skip]? = some j) :
    ∃ i : Instruction, Y.instructions[a]? = some i ∧
      Factors.collectedStore I.m (J.instructions.take (a+skip)) j =
        (Factors.collectedStore X.m (Y.instructions.take a) i).map (extendScaleCoefficient q.node) := by
  obtain ⟨g,s,i,j',_,keep,step,_,_,read,read'⟩ := receipt.adjacent_instructions ha
  have eq := Option.some.inj (read'.symm.trans get)
  subst j'
  have oldDim := (Y.atStep_earlier a).current.choose.symm.trans old.current.choose
  have newDim := (J.atStep_earlier (a+skip)).current.choose.symm.trans new.current.choose
  exact ⟨i,read,step.collected_cast oldDim newDim q.node (keep.1.trans ins.1.symm) _ _
    (receipt.count_after_front select a) (receipt.named_before_selected old new ins select a)⟩

#print axioms selections_named
#print axioms Retention.StageReceipts.named_before_selected
#print axioms Retention.StageReceipts.collected_at_selected

end Hilbert16.CleanRoom

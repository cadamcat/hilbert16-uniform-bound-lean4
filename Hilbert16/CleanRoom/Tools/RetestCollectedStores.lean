import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RetestChargedStore
import Hilbert16.CleanRoom.Tools.RetestCollectedExponents
import Hilbert16.CleanRoom.Tools.RetestNamedTable
import Hilbert16.FlagSequences.ExponentTransport
/-! # Collected store exponents at matched chronological positions

Each real store is collected using the named slots of its actual
preceding list. Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:264–289`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U V X Y I J : Endpoint source}

namespace Factors

/-- The arithmetic exponents of a store, after exposing the names of
its preceding monomials. Nonstores contribute an empty collection. -/
def collectedStore (m : ℕ) (ps : List Instruction) : Instruction → List (Space m)
  | .absorb (m := M) f => if h : M = m then (f.exposed ps).exponents.map (fun γ => γ ∘ Fin.cast h.symm) else []
  | _ => []

theorem charge_eq_collectedStore {m k : ℕ} (F : FlagSignature m k) (ps : List Instruction) (i : Instruction) :
    charge F ps i = (collectedStore m ps i).flatMap (costs F) := by
  cases i <;> try rfl
  case absorb f =>
    simp only [charge,collectedStore]
    split <;> simp [*,List.flatMap_map,Function.comp_apply]

private theorem collectedStore_cast {a b : ℕ} (h : a = b) (ps : List Instruction) (i : Instruction) :
    collectedStore b ps i = (collectedStore a ps i).map (fun c => c ∘ Fin.cast h.symm) := by
  subst b
  simp

private theorem named_cast {a b : ℕ} (h : a = b) (ps : List Instruction) (l : ℕ) :
    named b ps l = (named a ps l).map (fun c => c ∘ Fin.cast h.symm) := by
  subst b
  simp

end Factors

private theorem extension_cast {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    {f : Fin a ↪o Fin b} {g : Fin a' ↪o Fin b'} (same : HEq f g) (γ : Space a) :
    extendScaleCoefficient f γ ∘ Fin.cast hb.symm = extendScaleCoefficient g (γ ∘ Fin.cast ha.symm) := by
  subst a'
  subst b'
  rw [eq_of_heq same]
  rfl

/-- The collected exponents of a matched store are zero extensions
of those collected using the actual earlier names. -/
theorem Retention.step.collected {p : Retention U V} {i j : Instruction} (h : p.step i j) (count : U.d = V.d)
    (old new : List Instruction)
    (names : ∀ l, Factors.named V.m new l = (Factors.named U.m old l).map (extendScaleCoefficient p.node)) :
    Factors.collectedStore V.m new j = (Factors.collectedStore U.m old i).map (extendScaleCoefficient p.node) := by
  rcases h with ⟨f,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [Factors.collectedStore,dite_eq_left rfl,Fin.cast_refl,Function.comp_id,
      PacketFormula.exposed,Retention.raise]
    have aligned (l : Fin (U.d+1)) : Factors.named V.m new (p.slot l).val =
        (Factors.named U.m old l.val).map (extendScaleCoefficient p.node) := by
      rw [p.slot_eq_cast count,Fin.val_cast]
      exact names l.val
    rw [PacketFormula.expose_retest p.slot p.ordinary p.free p.node f aligned,PacketFormula.exponents_retest]
    simp
  all_goals rfl

/-- Read the same collected store in the coordinates of the two
initial flag signatures. -/
theorem Retention.step.collected_cast {p : Retention U V} {i j : Instruction} (step : p.step i j)
    {a b : ℕ} (oldDim : U.m = a) (newDim : V.m = b) (e : Fin a ↪o Fin b) (same : HEq p.node e)
    (old new : List Instruction)
    (count : U.d = V.d)
    (names : ∀ l, Factors.named b new l = (Factors.named a old l).map (extendScaleCoefficient e)) :
    Factors.collectedStore b new j = (Factors.collectedStore a old i).map (extendScaleCoefficient e) := by
  have stageNames l : Factors.named V.m new l = (Factors.named U.m old l).map (extendScaleCoefficient p.node) := by
    rw [Factors.named_cast newDim.symm,names,Factors.named_cast oldDim.symm,Option.map_map,Option.map_map]
    apply congrArg (fun f => (Factors.named a old l).map f)
    funext c
    exact extension_cast oldDim.symm newDim.symm same.symm c
  rw [Factors.collectedStore_cast newDim,step.collected count old new stageNames,
    Factors.collectedStore_cast oldDim,List.map_map,List.map_map]
  apply List.map_congr_left
  intro c _
  exact extension_cast oldDim newDim same c

/-- The first selection does not write a slot. The two actual
chronological prefixes therefore have the same raised named table. -/
theorem Retention.StageReceipts.named_before {p : Retention Y J} {q : Retention X I} {skip : ℕ}
    (receipt : p.StageReceipts skip) (old : X.Earlier Y) (new : I.Earlier J)
    (ins : p.sameInsertion q) (bound : skip ≤ 1) (select : skip = 1 → J.instructions[0]? = some .select)
    (a l : ℕ) : Factors.named I.m (J.instructions.take (a+skip)) l =
      (Factors.named X.m (Y.instructions.take a) l).map (extendScaleCoefficient q.node) := by
  have pairs := List.forall₂_take a (receipt.named_updates old new ins bound select)
  have exactTable := named_retained_prefix q.node pairs l
  have empty : Factors.named I.m (J.instructions.take skip) = fun _ => none := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with rfl | rfl
    · rfl
    · rw [show (1 : ℕ) = 0+1 by rfl,List.take_add_one,select rfl,Option.toList_some]
      rfl
  rw [Nat.add_comm a skip,List.take_add,Factors.named_append,empty]
  exact exactTable

/-- The arithmetic collection at one actual chronological store
uses its original matched prefix and the exact retained node map. -/
theorem Retention.StageReceipts.collected_at {p : Retention Y J} {q : Retention X I} {skip : ℕ}
    (receipt : p.StageReceipts skip) (old : X.Earlier Y) (new : I.Earlier J)
    (ins : p.sameInsertion q) (bound : skip ≤ 1) (select : skip = 1 → J.instructions[0]? = some .select)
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
    (receipt.count_at bound select a) (receipt.named_before old new ins bound select a)⟩

#print axioms Factors.charge_eq_collectedStore
#print axioms Retention.step.collected_cast
#print axioms Retention.StageReceipts.named_before
#print axioms Retention.StageReceipts.collected_at

end Hilbert16.CleanRoom

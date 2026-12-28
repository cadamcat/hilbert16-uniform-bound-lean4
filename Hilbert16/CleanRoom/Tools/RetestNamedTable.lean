import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RetestRememberedMonomials
import Hilbert16.FlagSequences.ExponentTransport
/-! # The named monomial table on a retained chronological prefix

The matched stores read the same old slots on the same retained
node map. Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:264–281`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U V X Y I J : Endpoint source}

private theorem Factors.remember_cast {a b : ℕ} (h : a = b) (i : Instruction)
    (known : ℕ → Option (Space a)) (j : ℕ) :
    Factors.remember (fun l => (known l).map (fun c => c ∘ Fin.cast h.symm)) i j =
      (Factors.remember known i j).map (fun c => c ∘ Fin.cast h.symm) := by
  subst b
  simp

private theorem extend_cast {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    {f : Fin a ↪o Fin b} {g : Fin a' ↪o Fin b'} (same : HEq f g) (γ : Space a) :
    extendScaleCoefficient f γ ∘ Fin.cast hb.symm = extendScaleCoefficient g (γ ∘ Fin.cast ha.symm) := by
  subst a'
  subst b'
  rw [eq_of_heq same]
  rfl

/-- The selected store has the same update in the coordinates at
an earlier start of each of the two histories. -/
theorem Retention.step.remembered_cast {p : Retention U V} {i j : Instruction} (h : p.step i j) (count : U.d = V.d)
    {a b : ℕ} (oldDim : a = U.m) (newDim : V.m = b) (e : Fin a ↪o Fin b) (same : HEq p.node e)
    {old : ℕ → Option (Space a)} {new : ℕ → Option (Space b)}
    (aligned : ∀ l, new l = (old l).map (extendScaleCoefficient e)) (l : ℕ) :
    Factors.remember new j l = (Factors.remember old i l).map (extendScaleCoefficient e) := by
  let old' (l : ℕ) := (old l).map (fun c => c ∘ Fin.cast oldDim.symm)
  let new' (l : ℕ) := (new l).map (fun c => c ∘ Fin.cast newDim)
  have align' (l : ℕ) : new' l = (old' l).map (extendScaleCoefficient p.node) := by
    simp only [new',old',aligned,Option.map_map]
    apply congrArg (fun f => (old l).map f)
    funext c
    exact extend_cast oldDim newDim.symm same.symm c
  have read := h.remembered count align' l
  change Factors.remember (fun l => (new l).map (fun c => c ∘ Fin.cast newDim)) j l =
    (Factors.remember (fun l => (old l).map (fun c => c ∘ Fin.cast oldDim.symm)) i l).map
    (extendScaleCoefficient p.node) at read
  rw [Factors.remember_cast newDim.symm,Factors.remember_cast oldDim] at read
  have inverse := congrArg (fun es : Option (Space V.m) => es.map (fun c => c ∘ Fin.cast newDim.symm)) read
  simp only [Option.map_map] at inverse
  have sameOld : (fun c : Space a => extendScaleCoefficient p.node (c ∘ Fin.cast oldDim.symm) ∘
      Fin.cast newDim.symm) = extendScaleCoefficient e := by
    funext c a
    have read := extend_cast oldDim newDim.symm same.symm c
    have both := congrFun read (Fin.cast newDim.symm a)
    simpa only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self] using both.symm
  have sameNew : (fun c : Space b => (c ∘ Fin.cast newDim) ∘ Fin.cast newDim.symm) = id := by
    funext c t
    simp only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self,id_eq]
  change (Factors.remember new j l).map (fun c => (c ∘ Fin.cast newDim) ∘ Fin.cast newDim.symm) =
    (Factors.remember old i l).map (fun c => extendScaleCoefficient p.node (c ∘ Fin.cast oldDim.symm) ∘ Fin.cast newDim.symm) at inverse
  simpa only [sameNew,sameOld,Option.map_id,id_eq] using inverse

private def MonomialUpdates {a b : ℕ} (e : Fin a ↪o Fin b) (i j : Instruction) : Prop :=
  ∀ (old : ℕ → Option (Space a)) (new : ℕ → Option (Space b)),
    (∀ l, new l = (old l).map (extendScaleCoefficient e)) →
    ∀ l, Factors.remember new j l = (Factors.remember old i l).map (extendScaleCoefficient e)

/-- Every matched chronological position remembers the same actual
monomial, in the coordinates of the original and retested starts. -/
theorem Retention.StageReceipts.named_updates {p : Retention Y J} {q : Retention X I} {skip : ℕ}
    (receipt : p.StageReceipts skip) (old : X.Earlier Y) (new : I.Earlier J)
    (ins : p.sameInsertion q) (allowed : skip ≤ 1)
    (select : skip = 1 → J.instructions[0]? = some .select) : List.Forall₂ (MonomialUpdates q.node) Y.instructions (J.instructions.drop skip) := by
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
  have count := receipt.count_at allowed select a
  rw [first,second] at count
  exact fun _ _ aligned => step.remembered_cast count oldArity.symm newArity q.node
    (keep.1.trans ins.1.symm) aligned

private theorem named_fold {a b : ℕ} (e : Fin a ↪o Fin b) {is js : List Instruction}
    (updates : List.Forall₂ (MonomialUpdates e) is js) (old : ℕ → Option (Space a)) (new : ℕ → Option (Space b))
    (same : ∀ l, new l = (old l).map (extendScaleCoefficient e)) (l : ℕ) :
    js.foldl Factors.remember new l = (is.foldl Factors.remember old l).map (extendScaleCoefficient e) := by
  induction updates generalizing old new with
  | nil => exact same l
  | cons pair tail ih =>
    rw [List.foldl_cons,List.foldl_cons]
    exact ih _ _ (pair _ _ same)

/-- The named table of the actual matched prefix agrees at every
slot. The possible initial selection does not write a slot. -/
theorem named_retained_prefix {a b : ℕ} (e : Fin a ↪o Fin b) {is js : List Instruction}
    (updates : List.Forall₂ (MonomialUpdates e) is js) (l : ℕ) :
    Factors.named b js l = (Factors.named a is l).map (extendScaleCoefficient e) :=
  named_fold e updates (fun _ => none) (fun _ => none) (fun _ => rfl) l

#print axioms Retention.step.remembered_cast
#print axioms Retention.StageReceipts.named_updates
#print axioms named_retained_prefix

end Hilbert16.CleanRoom

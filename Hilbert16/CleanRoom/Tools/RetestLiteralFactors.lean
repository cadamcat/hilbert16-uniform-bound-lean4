import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.RestrictionChangeList
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.FlagSequences.ExponentTransport
/-! # The literal monomials of a chronological retest

Every old formula store is raised using the same ordered node
embedding. Consequently its literal factors are extended by zero,
including those inside analytic arguments and jets. The calculation
introduces no additional literal divisor in a passive retest.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:264–281`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U V X J W K : Endpoint source}

private theorem literal_cast {a b : ℕ} (h : a = b) (i : Instruction) :
    i.literalExponents b = (i.literalExponents a).map (fun γ => γ ∘ Fin.cast h.symm) := by
  subst b
  simp

private theorem extension_cast {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    {f : Fin a ↪o Fin b} {g : Fin a' ↪o Fin b'} (same : HEq f g) (γ : Space a) :
    extendScaleCoefficient f γ ∘ Fin.cast hb.symm = extendScaleCoefficient g (γ ∘ Fin.cast ha.symm) := by
  subst a'
  subst b'
  rw [eq_of_heq same]
  rfl

namespace Retention

/-- The literal factors in a matched instruction are the exact zero
extensions of its original factors. -/
theorem step.literals {p : Retention U V} {i j : Instruction} (h : p.step i j) :
    j.literalExponents V.m = (i.literalExponents U.m).map (extendScaleCoefficient p.node) := by
  rcases h with ⟨f,rfl,rfl⟩ | ⟨c,L,c',L',rfl,rfl,_⟩ | ⟨q,r,rfl,rfl⟩ |
    ⟨l,l',_,_,rfl,rfl,_⟩ | ⟨l,l',q,c,c',r,idx,_,_,rfl,rfl,_⟩ |
    ⟨U,W,U',W',rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [Instruction.literalExponents,dif_pos rfl,Fin.cast_refl,Function.comp_id,List.map_id,Retention.raise]
    simp
    exact PacketFormula.literalExponents_map _ _ _ _ _
  all_goals rfl

/-- The same identity is read in the original and augmented starting
flag coordinates. -/
theorem step.literals_cast {p : Retention U V} {i j : Instruction} (h : p.step i j)
    {a b : ℕ} (old : U.m = a) (new : V.m = b) (e : Fin a ↪o Fin b) (same : HEq p.node e) :
    j.literalExponents b = (i.literalExponents a).map (extendScaleCoefficient e) := by
  rw [literal_cast new,h.literals,literal_cast old,List.map_map,List.map_map]
  apply List.map_congr_left
  intro γ _
  exact extension_cast old new same γ

/-- Actual paired positions give the literal-factor identity for
all matched instructions, in the coordinates of the two start charts. -/
theorem StageReceipts.literal_pairs {p : Retention W K} {q : Retention X J} {skip : ℕ}
    (receipt : p.StageReceipts skip) (old : X.Earlier W) (new : J.Earlier K)
    (ins : p.sameInsertion q) :
    List.Forall₂ (fun i j => j.literalExponents J.m = (i.literalExponents X.m).map (extendScaleCoefficient q.node))
      W.instructions (K.instructions.drop skip) := by
  rw [Endpoint.instructions,Endpoint.instructions,← List.map_drop,
    List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  refine List.forall₂_iff_get.mpr ⟨receipt.length_eq,?_⟩
  intro a ha hb
  let u := W.path[a]'ha
  let v := (K.path.drop skip)[a]'hb
  obtain ⟨g,s,stage,keep,step⟩ := (List.forall₂_iff_get.mp receipt).2 a ha hb
  have hu : u ∈ W.path := List.getElem_mem _
  have hv : v ∈ K.path := List.mem_of_mem_drop (List.getElem_mem _)
  have oldArity := (W.before_earlier hu).current.choose.symm.trans old.current.choose
  have newArity := (K.before_earlier hv).current.choose.symm.trans new.current.choose
  exact step.literals_cast oldArity newArity q.node (keep.1.trans ins.1.symm)

end Retention

/-- Flatten the exact per-instruction identity. -/
theorem literal_pairs_flatMap {a b : ℕ} (e : Fin a ↪o Fin b) {xs ys : List Instruction}
    (h : List.Forall₂ (fun i j => j.literalExponents b = (i.literalExponents a).map (extendScaleCoefficient e)) xs ys) :
    ys.flatMap (Instruction.literalExponents b) = (xs.flatMap (Instruction.literalExponents a)).map (extendScaleCoefficient e) := by
  induction h with
  | nil => rfl
  | cons pair _ ih => simp only [List.flatMap_cons,List.map_append,pair,ih]

#print axioms Retention.step.literals
#print axioms Retention.StageReceipts.literal_pairs
#print axioms literal_pairs_flatMap

end Hilbert16.CleanRoom

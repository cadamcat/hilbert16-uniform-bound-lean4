import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ComposedRetainedStages
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetainedRecipeSteps
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # The common instruction receipts of successive retests

Pair each recorded operation with its actual matched operation in
the next retest. Both initial selection lengths enter the pairing.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} {p : Retention E D} {q : Retention D J}

private theorem orderEmbedding_trans_heq {a a' b b' c c' : ℕ} (aEq : a=a') (bEq : b=b') (cEq : c=c')
    {f : Fin a ↪o Fin b} {g : Fin b ↪o Fin c} {f' : Fin a' ↪o Fin b'} {g' : Fin b' ↪o Fin c'}
    (fst : HEq f' f) (snd : HEq g' g) : HEq (f'.trans g') (f.trans g) := by
  subst a' b' c'
  rw [eq_of_heq fst,eq_of_heq snd]

/-- The composite retention uses the same insertions at each matched
position. The ordinary dimension increases add. -/
theorem sameInsertion.compose {E' D' J' : Endpoint source} {p' : Retention E' D'} {q' : Retention D' J'}
    (first : p.sameInsertion p') (second : q.sameInsertion q')
    (old : E'.Earlier E) (middle : D'.Earlier D) (last : J'.Earlier J) :
    (p.compose q).sameInsertion (p'.compose q') := by
  have em : E.m = E'.m := (congrArg Sigma.fst old.frame_eq).symm
  have dm : D.m = D'.m := (congrArg Sigma.fst middle.frame_eq).symm
  have jm : J.m = J'.m := (congrArg Sigma.fst last.frame_eq).symm
  have ek : E.k = E'.k := (congrArg (fun x : Σ a b : ℕ, FlagSignature a b => x.2.1) old.frame_eq).symm
  have dk : D.k = D'.k := (congrArg (fun x : Σ a b : ℕ, FlagSignature a b => x.2.1) middle.frame_eq).symm
  have jk : J.k = J'.k := (congrArg (fun x : Σ a b : ℕ, FlagSignature a b => x.2.1) last.frame_eq).symm
  have ed : E.n ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have dj : D.n ≤ J.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  have ed' : E'.n ≤ D'.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p'.ordinary
  have dj' : D'.n ≤ J'.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q'.ordinary
  have add := first.2.2.2
  have add' := second.2.2.2
  exact ⟨orderEmbedding_trans_heq em dm jm first.1 second.1,
    orderEmbedding_trans_heq ek dk jk first.2.1 second.2.1,
    p'.compose_passive q' first.2.2.1 second.2.2.1,by omega⟩

set_option backward.isDefEq.respectTransparency false in
/-- The instruction receipts compose after the sum of the initial
selection lengths. No initial selection is duplicated in the list
of paired instructions. -/
theorem StageReceipts.compose {a b : ℕ} (first : p.StageReceipts a) (second : q.StageReceipts b) :
    (p.compose q).StageReceipts (b+a) := by
  have tail := List.forall₂_drop a second
  rw [List.drop_drop] at tail
  have l := List.forall₂_iff_get.mp first
  have r := List.forall₂_iff_get.mp tail
  refine List.forall₂_iff_get.mpr ⟨l.1.trans r.1,?_⟩
  intro j hj hk
  have hm : j < (D.path.drop a).length := l.1 ▸ hj
  obtain ⟨u,s,stage,ins,step⟩ := l.2 j hj hm
  obtain ⟨v,t,stage',ins',step'⟩ := r.2 j hm hk
  have old := Endpoint.before_earlier (List.getElem_mem (l := E.path) hj)
  have middle := Endpoint.before_earlier (List.mem_of_mem_drop (List.getElem_mem (l := D.path.drop a) hm))
  have last := Endpoint.before_earlier (List.mem_of_mem_drop (List.getElem_mem (l := J.path.drop (b+a)) hk))
  exact ⟨u.compose v,s ∘ t,stage.compose stage',ins.compose ins' old middle last,step.compose step'⟩

/-- If the initial selections already fit the single-selection
convention, the common primitive test and composed instruction
receipts give the whole chronological comparison. -/
theorem StageReceipts.composed_chronological {a b : ℕ} {s t : ℕ → ℕ}
    (first : p.StageReceipts a) (second : q.StageReceipts b)
    (same : p.SameStage s) (same' : q.SameStage t) (pass : p.Passive) (pass' : q.Passive)
    (one : b+a ≤ 1) (selected : b+a = 1 → J.instructions[0]? = some .select)
    {g : Retention E.first J.first} {u : ℕ → ℕ} (primitive : g.Primitive u)
    (retained : (p.compose q).sameInsertion g) : (p.compose q).chronological (s ∘ t) :=
  (first.compose second).chronological_of_primitive (same.compose same') (p.compose_passive q pass pass')
    one selected primitive retained

#print axioms sameInsertion.compose
#print axioms StageReceipts.compose
#print axioms StageReceipts.composed_chronological

end Hilbert16.CleanRoom.Retention

import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedMoves
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CompletedPairedCorrection
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Transport
/-! # Matched actual ordinary moves after a reference correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D) {sub : ℕ → ℕ} {l l' : ℕ} {c : Space l} {c' : Space l'}
  {M : Move E.b c} {N : Move D.b c'} {old : (M.calculate E.slots).isSome}
  {new : (N.calculate D.slots).isSome}
  {oldSamples : RegimeAt (M.slots E.slots old 0).core (M.sample E.k E.anchors.point)}
  {newSamples : RegimeAt (N.slots D.slots new 0).core (N.sample D.k D.anchors.point)}
  {ordinary : Fin l ↪ Fin l'} {base : ∀ i, c' (ordinary i) = c i}

local notation "E'" => E.afterMove M old oldSamples
local notation "D'" => D.afterMove N new newSamples
local notation "out" => p.moved M N old new oldSamples newSamples ordinary base

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual paired moves can be incorporated in the matched
start, including a zero section of a nonzero transverse reference.
The real primitive and the matched list reconstruct the suffix
maps at the new references. -/
theorem chronological.paired_moved_start (chron : p.chronological sub)
    {g : Retention E.first D.first} {u : ℕ → ℕ} (prim : g.Primitive u) (ins : p.sameInsertion g)
    (now : (out).SameStage sub) (kept : p.sameInsertion out) (step : p.step M.instruction N.instruction) :
    (out).LiteralStart sub ∧ (out).chronological sub ∧
      ∃ (g' : Retention (E').first (D').first), g'.Primitive u ∧ (out).sameInsertion g' := by
  obtain ⟨skip,bound,selected,receipts⟩ := chron.stageReceipts
  have receipts' : (out).StageReceipts skip := by
    let f := M.input E.k
    let g₁ := N.input D.k
    let oldStep := fun x : Position source (E.n+E.k) =>
      (⟨x.before,x.instruction,x.input ∘ f,x.index ∘ id⟩ : Position source (l+E.k))
    let newStep := fun x : Position source (D.n+D.k) =>
      (⟨x.before,x.instruction,x.input ∘ g₁,x.index ∘ id⟩ : Position source (l'+D.k))
    change List.Forall₂ _ (E.path.map oldStep ++ [⟨E,M.instruction,f,id⟩])
      ((Position.append D D.path N.instruction g₁ id).drop skip)
    rw [Position.drop_leading_selection_append bound selected]
    apply List.rel_append
    · apply List.forall₂_map_left_iff.mpr
      apply List.forall₂_map_right_iff.mpr
      apply List.Forall₂.imp _ receipts
      intro beforeE beforeD h
      obtain ⟨q,t,stage,insert,instr⟩ := h
      exact ⟨q,t,stage,⟨insert.1,insert.2.1,insert.2.2.1,insert.2.2.2.trans kept.2.2.2.symm⟩,instr⟩
    · apply List.Forall₂.cons _ List.Forall₂.nil
      exact ⟨p,sub,chron.1,⟨HEq.rfl,HEq.rfl,chron.2.1,kept.2.2.2.symm⟩,step⟩
  have selected' : skip = 1 → (D').instructions[0]? = some .select := by
    intro h
    exact Position.append_preserves_leading_selection (selected h)
  have primitive : ∃ (g' : Retention (E').first (D').first), g'.Primitive u ∧ (out).sameInsertion g' := by
    rw [E.first_afterMove,D.first_afterMove]
    exact ⟨g,prim,⟨ins.1,ins.2.1,ins.2.2.1,ins.2.2.2.trans kept.2.2.2.symm⟩⟩
  obtain ⟨g',proof,ins'⟩ := primitive
  have next := receipts'.chronological_of_real_primitive now kept.2.2.1 bound selected' proof ins'
  exact ⟨Or.inr ⟨next,now.formulas,now.leading,g',u,proof,ins'⟩,next,g',proof,ins'⟩

#print axioms chronological.paired_moved_start

end Hilbert16.CleanRoom.Retention

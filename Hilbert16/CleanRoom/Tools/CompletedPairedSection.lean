import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedMoves
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CompletedPairedMove
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Tools.UnboundedSection
import Hilbert16.CleanRoom.Transport
/-! # The matched pair of actual zero sections -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T Tag Tag' : Type} {m n k M K M' K' a a' d d' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G : FlagSignature M K} {G' : FlagSignature M' K'}
  {Y : Fin (d+1) → RealPacketField Tag G (a+1) (0 : Space (a+1))}
  {Z : Fin (d'+1) → RealPacketField Tag' G' (a'+1) (0 : Space (a'+1))}
  {B : PacketRegimeWitness (Y 0).core} {D : PacketRegimeWitness (Z 0).core}
  (H : StageHistory source Y B) (H' : StageHistory source Z D)
  (p : Retention H.endpoint H'.endpoint) {sub : ℕ → ℕ}
  (old : ((Move.section a).calculate Y).isSome) (new : ((Move.section a').calculate Z).isSome)
  (oldSamples : RegimeAt ((Move.section a).slots Y old 0).core (Move.remove a K ∘ B.point))
  (newSamples : RegimeAt ((Move.section a').slots Z new 0).core (Move.remove a' K' ∘ D.point))

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual zero sections remove only the last retained ordinary
coordinate. Their revalidated histories still match on one clock,
even when both parent references have nonzero transverse input.
All earlier real suffix maps are reconstructed on the selected
section rather than transported through a false anchor identity. -/
theorem paired_section_start (chron : p.chronological sub)
    {g : Retention H.endpoint.first H'.endpoint.first} {u : ℕ → ℕ}
    (prim : g.Primitive u) (ins : p.sameInsertion g) :
    ∃ (q : Retention (H.move (Move.section a) old oldSamples).endpoint
        (H'.move (Move.section a') new newSamples).endpoint),
      q.LiteralStart sub ∧ q.chronological sub ∧ p.sameInsertion q ∧
      (∀ j : Fin a, (q.ordinary j).castSucc = p.ordinary j.castSucc) ∧
      p.ordinary (Fin.last a) = Fin.last a' ∧ q.free = p.free := by
  have le : a ≤ a' := by
    have read := Fintype.card_le_of_embedding p.ordinary
    simp only [Fintype.card_fin] at read
    change a+1 ≤ a'+1 at read
    omega
  let σ : Fin a ↪ Fin a' := ⟨fun j => ⟨a'-a+j.val,by have := j.isLt; omega⟩,fun i j h => by
    apply Fin.ext
    have val := congrArg (fun x : Fin a' => x.val) h
    dsimp at val
    omega⟩
  have low (j : Fin a) : (σ j).castSucc = p.ordinary j.castSucc := by
    apply Fin.ext
    have read := chron.2.1.1 j.castSucc
    change (p.ordinary j.castSucc).val = (a'+1-(a+1))+j.val at read
    change a'-a+j.val = (p.ordinary j.castSucc).val
    omega
  have last : p.ordinary (Fin.last a) = Fin.last a' := by
    apply Fin.ext
    have read := chron.2.1.1 (Fin.last a)
    change (p.ordinary (Fin.last a)).val = a'+1-(a+1)+a at read
    change (p.ordinary (Fin.last a)).val = a'
    omega
  let e := H.endpoint.afterMove (Move.section a) old oldSamples
  let f := H'.endpoint.afterMove (Move.section a') new newSamples
  let q := p.moved (Move.section a) (Move.section a') old new oldSamples newSamples σ (fun _ => rfl)
  have passive : q.Passive := ⟨fun _ => rfl,fun _ _ => rfl⟩
  have keep : p.sameInsertion q := ⟨HEq.rfl,HEq.rfl,passive,by change a'-a = a'+1-(a+1); omega⟩
  have step : p.step (Move.section a).instruction (Move.section a').instruction := by
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a,a',rfl,rfl,rfl,rfl,congrArg Fin.val last⟩)))
  have map := p.moved_map (Move.section a) (Move.section a') old new oldSamples newSamples σ (fun _ => rfl) chron.2.1 passive step
  have sample (x : Space ((a'+1)+K')) :
      q.project (Move.remove a' K' x) = Move.remove a K (p.project x) := by
    funext j
    induction j using Fin.addCases with
    | left j =>
      simp only [Retention.project,Fin.append_left]
      change (Move.remove a' K' x) (Fin.castAdd K' (σ j)) =
        Move.remove a K (p.project x) (Fin.castAdd K j)
      simp only [Move.remove,Fin.append_left,Retention.project]
      rw [low]
      change _ = Fin.append (fun i : Fin (a+1) => x (Fin.castAdd K' (p.ordinary i)))
        (fun i : Fin K => x (Fin.natAdd (a'+1) (p.free i))) (Fin.castAdd K j.castSucc)
      rw [Fin.append_left]
    | right j =>
      simp only [Retention.project,Fin.append_right]
      change (Move.remove a' K' x) (Fin.natAdd a' (p.free j)) =
        Move.remove a K (p.project x) (Fin.natAdd a j)
      simp only [Move.remove,Fin.append_right,Retention.project]
      change _ = Fin.append (fun i : Fin (a+1) => x (Fin.castAdd K' (p.ordinary i)))
        (fun i : Fin K => x (Fin.natAdd (a'+1) (p.free i))) (Fin.natAdd (a+1) j)
      rw [Fin.append_right]
  have hit : ∀ᶠ t in atTop, q.project (f.anchors.point t) = e.anchors.point (sub t) := by
    filter_upwards [chron.1.2.1] with t ht
    change q.project (newSamples.choose.point t) = oldSamples.choose.point (sub t)
    rw [newSamples.choose_spec,oldSamples.choose_spec]
    change q.project (Move.remove a' K' (D.point t)) = Move.remove a K (B.point (sub t))
    rw [sample]
    congr 1
  have continuous : Tendsto (Move.section a').ordinary (𝓝 (0 : Space a')) (𝓝 (0 : Space (a'+1))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    induction j using Fin.lastCases with
    | last => simpa [Move.ordinary] using (tendsto_const_nhds : Tendsto (fun _ : Space a' => (0 : ℝ)) (𝓝 0) (𝓝 0))
    | cast j => simpa [Move.ordinary] using (continuous_apply j).continuousAt.tendsto (x := (0 : Space a'))
  have ordMap (x : Space a') : coordinateSelector (𝕜 := ℝ) p.ordinary ((Move.section a').ordinary x) =
      (Move.section a).ordinary (coordinateSelector (𝕜 := ℝ) σ x) := by
    funext j
    induction j using Fin.lastCases with
    | last => simp only [coordinateSelector_apply,last,Move.ordinary,Fin.snoc_last]
    | cast j =>
      simp only [coordinateSelector_apply,Move.ordinary,Fin.snoc_castSucc]
      rw [← low,Fin.snoc_castSucc]
  have now := p.sameStage_moved (M := Move.section a) (N := Move.section a') (old := old) (new := new) (oldSamples := oldSamples) (newSamples := newSamples) (ordinary := σ) (base := fun _ => rfl) chron.1 hit continuous map ordMap
  obtain ⟨start,chron',_⟩ := chronological.paired_moved_start p chron prim ins now keep step
  exact ⟨q,start,chron',keep,low,last,rfl⟩

#print axioms paired_section_start

end Hilbert16.CleanRoom.Retention

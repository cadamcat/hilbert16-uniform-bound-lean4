import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegimeGraph
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.CompletedHistoryMove
import Hilbert16.CleanRoom.Transport
/-! # A freshly calculated ordinary move at prescribed reference points -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Tag : Type} {M N K d l : ℕ} {G : FlagSignature M K} {c : Space N} {c' : Space l}
  {Z : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Z 0).core}

private theorem sample_free (move : Move c c') (a : ℕ → Space (N+K)) (i : ℕ) (j : Fin K) :
    move.sample K a i (Fin.natAdd l j) = a i (Fin.natAdd N j) := by
  cases move with
  | affine => simp [Move.sample,affinePacketInput_free]
  | passive => simp [Move.sample,passiveInputInsert,packetFreeInput]
  | «section» => simp [Move.sample,Move.remove]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a newly computed field list an ordinary move can use the
prescribed output points on a further common selection. In a passive
move the extra ordinary samples are read directly from those points;
its calculated input map and instruction remain the same. -/
theorem move_on_completed_points (H : StageHistory source Z B)
    (calculus : Packages.FormulaPacketClosure source) (move : Move c c')
    (x : ℕ → Space (l+K)) (conv : Tendsto (fun a j => x a (Fin.castAdd K j)) atTop (𝓝 c'))
    (points : B.point = move.input K ∘ x) :
    ∃ (s : ℕ → ℕ) (hs : StrictMono s) (move' : Move c c') (ok' : (move'.calculate Z).isSome)
      (along : RegimeAt (move'.slots Z ok' 0).core (move'.sample K (reindex B s hs).point)),
      move'.instruction = move.instruction ∧ move'.input K = move.input K ∧ along.choose.point = x ∘ s := by
  obtain ⟨ok,u,hu,W,read⟩ := (calculus.1 H.endpoint).2.1 move
  let C := (move.slots Z ok 0).core
  let y := x ∘ u
  have free (a : ℕ) (j : Fin K) : y a (Fin.natAdd l j) = W.point a (Fin.natAdd l j) := by
    rw [read]
    change y a (Fin.natAdd l j) = move.sample K (B.point ∘ u) a (Fin.natAdd l j)
    rw [sample_free move (B.point ∘ u) a j,points]
    exact (move_free move (x (u a)) j).symm
  have ord : Tendsto (fun a j => y a (Fin.castAdd K j)) atTop (𝓝 c') := conv.comp hu.tendsto_atTop
  have inside : ∀ᶠ a in atTop, y a ∈ C.realDomain := by
    filter_upwards [ord.eventually (C.ordinaryDomain_open.mem_nhds C.ordinary_contains)] with a ha
    apply (C.real_domain_product _).mpr
    have eq : packetFreeInput (y a) = packetFreeInput (W.point a) := funext (free a)
    refine ⟨ha,?_⟩
    change packetFreeInput (y a) ∈ C.freeDomain
    rw [eq]
    exact ((C.real_domain_product _).mp (W.admissible a)).2
  obtain ⟨v,hv,V,hV⟩ := regimeAt_of_free_tail W C y inside ord free
  let s := u ∘ v
  have hs : StrictMono s := hu.comp hv
  have conv' : Tendsto (fun a j => (x ∘ s) a (Fin.castAdd K j)) atTop (𝓝 c') := conv.comp hs.tendsto_atTop
  let move' := move.atPoints (x ∘ s) conv'
  have ok' : (move'.calculate Z).isSome := (move.atPoints_calculate (x ∘ s) conv' Z).mpr ok
  have fields := move.atPoints_slots (x ∘ s) conv' Z ok ok'
  have sample : move'.sample K (reindex B s hs).point = x ∘ s := by
    have readB : (reindex B s hs).point = move.input K ∘ (x ∘ s) := by
      change B.point ∘ s = _
      rw [points]
      rfl
    rw [readB,move.atPoints_sample_input (x ∘ s) conv']
  let along : RegimeAt (move'.slots Z ok' 0).core (move'.sample K (reindex B s hs).point) := by
    rw [fields,sample]
    exact ⟨V,hV⟩
  refine ⟨s,hs,move',ok',along,move.atPoints_instruction _ _,move.atPoints_input _ _,?_⟩
  exact along.choose_spec.trans sample

#print axioms move_on_completed_points

end Hilbert16.CleanRoom.StageHistory

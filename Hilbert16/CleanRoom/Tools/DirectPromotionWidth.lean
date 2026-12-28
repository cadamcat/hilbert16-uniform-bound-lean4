import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Tools.SingleRecordLayout
import Hilbert16.CleanRoom.WidthScale
/-! # The single residual and its exact signed width

The extra degree is a bounded coordinate before the last physical
coordinate or a free coordinate. The strict monomial and its affine
reference multiplier define the actual promotion width, including
when that multiplier is one. Source: `05-elimination.tex:100–117,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m n k M K l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {W : Endpoint source} {G : FlagSignature M K} {c : Space l}
  {Y : Fin (d+1) → RealPacketField Tag G (l+1) (Fin.append c (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected one-degree insertion specifies the unique actual
residual to consume. Its promotion width reads the same formula as
the given reference width, with a regular log remainder. -/
theorem direct_promotion_width (H : StageHistory source Y B)
    (p : Retention W H.endpoint) (pass : p.Passive) (positive : 0 < W.n)
    (one : l+1+K = W.n+W.k+1) (w : StageWidth H.endpoint)
    (log : w.logRemainder H.endpoint) (sign : Bool) :
    ∃ q : Promotion l M K, q.sign = sign ∧ q.exponent = w.exponent ∧
      q.directSlot ∉ range p.position ∧
      q.width.current H.endpoint = w.current H.endpoint ∧ q.width.Regular H.endpoint := by
  have card := p.addedCount_card
  change W.n + p.addedCount + W.k = l+1+K at card
  have added : p.addedCount = 1 := by omega
  let j : Fin p.addedCount := ⟨0,by omega⟩
  let ξ := p.extra j
  have outside : ξ ∉ range p.position := (p.mem_extra ξ).mp ⟨j,rfl⟩
  have dim : W.n ≤ l+1 := by
    have bound := Fintype.card_le_of_injective p.ordinary p.ordinary.injective
    rw [Fintype.card_fin,Fintype.card_fin] at bound
    exact bound
  let last : Fin W.n := ⟨W.n-1,by omega⟩
  have lastEq : p.ordinary last = Fin.last l := by
    apply Fin.ext
    have shift := pass.1 last
    change (p.ordinary last).val = (l+1-W.n) + (W.n-1) at shift
    change (p.ordinary last).val = l
    omega
  have lastMem : Fin.castAdd K (Fin.last l) ∈ range p.position := by
    refine ⟨Fin.castAdd W.k last,?_⟩
    rw [Retention.position,Fin.addCases_left,lastEq]
    rfl
  have pickFor (x : Fin ((l+1)+K)) : x ∉ range p.position →
      ∃ t : Residual l K, (match t with
        | .bounded i => Fin.castAdd K i.castSucc
        | .free i => Fin.natAdd (l+1) i) = x := by
    induction x using Fin.addCases with
    | left i =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro out
        exact (out lastMem).elim
      · intro _
        exact ⟨.bounded j,rfl⟩
    | right i =>
      intro _
      exact ⟨.free i,rfl⟩
  obtain ⟨residual,place⟩ := pickFor ξ outside
  have form : ∃ (a : ℝ) (v : Space (l+1)),
      H.value (.logUnit a v) = H.value w.unit := by
    rcases log with eq | ⟨a,v,eq⟩
    · refine ⟨0,0,funext fun x => ?_⟩
      rw [eq]
      change (PacketFormula.logUnit 0 (0 : Space (l+1))).eval (fun i => (Y i).value) (Y 0).scale x = 1
      rw [FloorPlan.logUnit_value]
      simp
    · exact ⟨a,v,congrArg H.value eq.symm⟩
  obtain ⟨a,v,unit⟩ := form
  let q : Promotion l M K := ⟨w.exponent,w.strict,sign,v,a,residual⟩
  refine ⟨q,rfl,rfl,?_,?_,Width.regular_of_log H.endpoint _ (Or.inr ⟨a,v,rfl⟩)⟩
  · have actual : q.directSlot = ξ := by cases residual <;> exact place
    rw [actual]
    exact outside
  · funext x
    rw [Width.current_product,Width.current_product]
    change H.value (.logUnit a v) x * _ = H.value w.unit x * _
    rw [unit]
    rfl

#print axioms direct_promotion_width

end Hilbert16.CleanRoom.StageHistory

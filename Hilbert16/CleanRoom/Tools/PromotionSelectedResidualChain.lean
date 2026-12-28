import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionSelectedAdmission
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The single residual chain on a selected actual member

The replay keeps all flag embeddings, the independent residual
coordinate and the literal field list. The one-chain structural
conditions and logarithmic estimates survive its cofinal selection.
Source: `05-elimination.tex:100–155,295–314,836–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I U X' I' V : Endpoint source} {r : Retention X I} {r' : Retention X' I'}
  {l : ℕ} {p : Promotion l I.m I.k} {p' : Promotion l I'.m I'.k}
  {w : StageWidth U} {v : StageWidth V}
  {ξ : Fin (U.n+U.k)} {ξ' : Fin (V.n+V.k)} {atInsertion : Prop}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The selected chain has the same nodes, coefficients, chosen
residual and tail limit. The only contrapositive used is that an
old zero background partial stays zero on a selected room. -/
theorem ResidualChain.on_selected_fields (chain : ResidualChain p r U w ξ atInsertion)
    {s u t : ℕ → ℕ} (physical : X.SelectedFields X' s) (start : I.SelectedFields I' u)
    (stage : U.SelectedFields V t) (ht : StrictMono t)
    (node : HEq r'.node r.node) (free : HEq r'.free r.free)
    (promotion : HEq p' p) (width : HEq v w) (direct : HEq ξ' ξ) :
    ResidualChain p' r' V v ξ' atInsertion := by
  obtain ⟨_,_,rfl,_,_,_⟩ := physical
  obtain ⟨_,_,rfl,_,_,_⟩ := start
  obtain ⟨B,H,rfl,_,points,_⟩ := stage
  have ep : p' = p := eq_of_heq promotion
  have ew : v = w := eq_of_heq width
  have ex : ξ' = ξ := eq_of_heq direct
  subst p'
  subst v
  subst ξ'
  have node' := eq_of_heq node
  have free' := eq_of_heq free
  obtain ⟨same,length,nodes,chain,unused,first,next,bounded,fre,⟨K,hK,scales⟩,lim⟩ := chain
  obtain ⟨exponent,coeff,freeChain,boundedChain,background⟩ := chain
  refine ⟨same,length,nodes,?_,?_,first,next,bounded,?_,⟨K,hK,?_⟩,?_⟩
  · refine ⟨exponent,coeff,freeChain,boundedChain,?_⟩
    intro hi j hj i used edge
    apply background hi j hj i used
    intro zero
    apply edge
    change noBackgroundEdge B.point U.field.core.realDomain ξ
      (fun x => U.field.core.realBackgroundFunction x (Fin.cast same i))
    rw [points]
    exact noBackgroundEdge.selected zero ht
  · intro j
    rw [node']
    exact unused j
  · intro j hj
    rw [free']
    exact fre j hj
  · filter_upwards [ht.tendsto_atTop.eventually scales] with a ha i
    change U.field.scale (B.point a) (Fin.cast same (nodes i)) ≤
      K * (1 + |Real.log (w.current U (B.point a))|)
    rw [points]
    exact ha i
  · change Tendsto (fun a =>
      |fderiv ℝ (Real.log ∘ w.current U) (B.point a) (Pi.single ξ 1)| /
        ∏ i, U.field.scale (B.point a) (Fin.cast same (nodes i))) atTop (𝓝 1)
    rw [points]
    exact lim.comp ht.tendsto_atTop

#print axioms ResidualChain.on_selected_fields

end Hilbert16.CleanRoom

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
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestedChainSupport
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.FlagSequences.ExponentTransport
/-! # The initial promotion chain after a passive retest

Newness is relative to the composed retained chart. The
coefficients and ordinary remainder are read at their actual
retained positions, while the scale and derivative tests are
evaluated on the matched clock.
Source: `05-elimination.tex:103–175,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I J U V : Endpoint source} (g : Retention U V)

set_option backward.isDefEq.respectTransparency false in
/-- The selected chain stays fresh over the composed start
retention. The stage at which its logarithm is read may already
include ordinary stores. -/
theorem reindexed_residual_chain_on_frames {l L : ℕ}
    {v : Promotion l I.m I.k} {v' : Promotion L J.m J.k}
    (q : Retention I J) (oldFrame : I.frame = U.frame) (newFrame : J.frame = V.frame)
    (sameNode : HEq g.node q.node) (sameFree : HEq g.free q.free)
    (placed : v.retains v' q.free) (exponent : v'.exponent = extendScaleCoefficient q.node v.exponent)
    {s : ℕ → ℕ} (same : g.SameStage s) (r : Retention X I) (w : StageWidth U) (ξ : Fin (U.n+U.k))
    {atInsertion : Prop} (old : ResidualChain v r U w ξ atInsertion)
    (backgroundTransfer : atInsertion → ∀ j, v.residual = .bounded j →
      ∀ i, Factors.used I.F v.exponent i →
        let u := Fin.cast (congrArg (fun t : Σ m k : ℕ, FlagSignature m k => t.1) oldFrame) i
        noBackgroundEdge U.anchors.point U.field.core.realDomain ξ
          (fun x => U.field.core.realBackgroundFunction x u) →
        noBackgroundEdge V.anchors.point V.field.core.realDomain (g.position ξ)
          (fun x => V.field.core.realBackgroundFunction x (g.node u))) :
    ResidualChain v' (r.compose q) V (g.raiseWidth w) (g.position ξ) atInsertion := by
  rcases I with ⟨TI,MI,KI,NI,dI,FI,bI,YI,BI,HI⟩
  rcases J with ⟨TJ,MJ,KJ,NJ,dJ,FJ,bJ,YJ,BJ,HJ⟩
  rcases U with ⟨TU,MU,KU,NU,dU,FU,bU,YU,BU,HU⟩
  rcases V with ⟨TV,MV,KV,NV,dV,FV,bV,YV,BV,HV⟩
  change (⟨MI,KI,FI⟩ : Σ m k : ℕ, FlagSignature m k) = ⟨MU,KU,FU⟩ at oldFrame
  cases oldFrame
  change (⟨MJ,KJ,FJ⟩ : Σ m k : ℕ, FlagSignature m k) = ⟨MV,KV,FV⟩ at newFrame
  cases newFrame
  have eqNode : g.node = q.node := eq_of_heq sameNode
  have eqFree : g.free = q.free := eq_of_heq sameFree
  have placed' : v.retains v' g.free := by rw [eqFree]; exact placed
  have exponent' : v'.exponent = extendScaleCoefficient g.node v.exponent := by
    rw [eqNode]
    exact exponent
  obtain ⟨frame,length,nodes,one,fresh,start,link,bounded,free,scales,lim⟩ := old
  have frameEq : frame = rfl := Subsingleton.elim _ _
  rw [frameEq] at one scales lim
  have placedFree {i : Fin KI} (eq : v.residual = .free i) := Promotion.retains_free placed' eq
  have placedBounded {i : Fin l} (eq : v.residual = .bounded i) := Promotion.retains_bounded placed' eq
  have transported := g.reindexed_chain_estimates same w (fun j => nodes j) ξ
    (by simpa only [Fin.cast_refl, id_eq] using scales)
    (by simpa only [Fin.cast_refl, id_eq] using lim)
  refine ⟨rfl,length,nodes.trans g.node,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact g.reindexed_sole_chain placed' exponent' nodes one backgroundTransfer
  · intro j
    obtain ⟨initial,dependent⟩ := fresh j
    refine ⟨?_,g.dependent _ dependent⟩
    rintro ⟨i,hi⟩
    change q.node (r.node i) = g.node (nodes j) at hi
    rw [← eqNode] at hi
    exact initial ⟨i,g.node.injective hi⟩
  · intro i first
    change |v'.exponent (g.node (nodes i))| = 1
    rw [exponent',extendScaleCoefficient_old]
    exact start i first
  · intro i j next
    change |FJ.coefficient (g.node (nodes i)) (g.node (nodes j))| = 1
    rw [g.coefficients _ (fresh i).2]
    exact link i j next
  · intro j newResidual empty
    obtain ⟨_,_,u,_,coeff,_,read⟩ := placed'
    cases oldResidual : v.residual with
    | free i => simp only [oldResidual,newResidual] at read
    | bounded i =>
      simp only [oldResidual,newResidual] at read
      rw [← read,coeff]
      exact bounded i oldResidual empty
  · intro j newResidual
    cases oldResidual : v.residual with
    | bounded i =>
      obtain ⟨u,impossible,_⟩ := placedBounded oldResidual
      rw [newResidual] at impossible
      cases impossible
    | free i =>
      have eq := Residual.free.inj ((placedFree oldResidual).symm.trans newResidual)
      subst j
      obtain ⟨notKept,first,last⟩ := free i oldResidual
      refine ⟨?_,?_,?_⟩
      · rintro ⟨j,hj⟩
        change q.free (r.free j) = g.free i at hj
        rw [← eqFree] at hj
        exact notKept ⟨j,g.free.injective hj⟩
      · intro empty
        rw [← g.freeNode,exponent',extendScaleCoefficient_old]
        exact first empty
      · intro j terminal
        change |FJ.coefficient (g.node (nodes j)) (FJ.freeNode (g.free i))| = 1
        rw [← g.freeNode,g.coefficients _ (fresh j).2]
        exact last j terminal
  · simp only [Fin.cast_refl, id_eq]
    exact transported.1
  · simp only [Fin.cast_refl, id_eq]
    exact transported.2

/-- When the stage itself is the starting chart, the two frame
identities are reflexive. -/
theorem reindexed_residual_chain {l L : ℕ} {v : Promotion l U.m U.k} {v' : Promotion L V.m V.k}
    (placed : v.retains v' g.free) (exponent : v'.exponent = extendScaleCoefficient g.node v.exponent)
    {s : ℕ → ℕ} (same : g.SameStage s) (r : Retention X U) (w : StageWidth U) (ξ : Fin (U.n+U.k))
    {atInsertion : Prop} (old : ResidualChain v r U w ξ atInsertion)
    (backgroundTransfer : atInsertion → ∀ j, v.residual = .bounded j →
      ∀ i, Factors.used U.F v.exponent i →
        noBackgroundEdge U.anchors.point U.field.core.realDomain ξ
          (fun x => U.field.core.realBackgroundFunction x i) →
        noBackgroundEdge V.anchors.point V.field.core.realDomain (g.position ξ)
          (fun x => V.field.core.realBackgroundFunction x (g.node i))) :
    ResidualChain v' (r.compose g) V (g.raiseWidth w) (g.position ξ) atInsertion :=
  g.reindexed_residual_chain_on_frames g rfl rfl HEq.rfl HEq.rfl placed exponent same r w ξ old backgroundTransfer

#print axioms reindexed_residual_chain
#print axioms reindexed_residual_chain_on_frames

end Hilbert16.CleanRoom.Retention

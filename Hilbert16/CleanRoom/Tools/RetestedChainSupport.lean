import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
import Hilbert16.CleanRoom.Tools.RetainedFactorCosts
import Hilbert16.CleanRoom.Tools.RetestedLogSensitivity
import Hilbert16.FlagSequences.ExponentTransport
/-! # The single residual chain under a retained flag

Used dependent rows stay in the retained flag. The exponent and
boundaries of the chain therefore keep the same coefficient
links. Source: `02-flags.tex:159–188`, `05-elimination.tex:138–175`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J : Endpoint source} (g : Retention I J)

/-- A dependent row used by the retained exponent has an actual
original row and a retained dependency path. -/
theorem used_row_of_reindexed {γ : Space I.m} {j : Fin J.m}
    (used : Factors.used J.F (extendScaleCoefficient g.node γ) j) :
    ∃ i : Fin I.m, g.node i = j ∧ Factors.used I.F γ i := by
  obtain ⟨dep,i,active,path⟩ := used
  have keep : i ∈ range g.node := by
    by_contra absent
    exact active (extendScaleCoefficient_new _ _ _ absent)
  obtain ⟨i,rfl⟩ := keep
  obtain ⟨l,rfl,trace⟩ := g.retained_reachable_lift path
  have oldDep : l ∉ range I.F.freeNode := by
    rintro ⟨a,rfl⟩
    exact dep ⟨g.free a,(g.freeNode a).symm⟩
  exact ⟨l,rfl,oldDep,i,by simpa only [extendScaleCoefficient_old] using active,trace⟩

set_option backward.isDefEq.respectTransparency false in
/-- After a passive insertion the permitted coefficient links still
form the original chain. The bounded-background test uses the
actual common real neighborhood of the retained charts. -/
theorem reindexed_sole_chain {l L length N M : ℕ}
    {v : Promotion l I.m I.k} {v' : Promotion L J.m J.k} (placed : v.retains v' g.free)
    (exponent : v'.exponent = extendScaleCoefficient g.node v.exponent)
    (node : Fin length ↪o Fin I.m) {a : ℕ → Space N} {a' : ℕ → Space M}
    {room : Set (Space N)} {room' : Set (Space M)} {ξ : Fin N} {ξ' : Fin M}
    {background : Fin I.m → Space N → ℝ} {background' : Fin J.m → Space M → ℝ}
    {atInsertion : Prop}
    (old : soleChain I.F v node a room ξ background atInsertion)
    (backgroundTransfer : atInsertion → ∀ j, v.residual = .bounded j →
      ∀ i, Factors.used I.F v.exponent i →
        noBackgroundEdge a room ξ (background i) →
          noBackgroundEdge a' room' ξ' (background' (g.node i))) :
    soleChain J.F v' (node.trans g.node) a' room' ξ' background' atInsertion := by
  have keptFree {j : Fin I.k} (eq : v.residual = .free j) := Promotion.retains_free placed eq
  have keptBounded {j : Fin l} (eq : v.residual = .bounded j) := Promotion.retains_bounded placed eq
  obtain ⟨own,previous,independent,bounded,dependent⟩ := old
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j active
    apply own j
    change v'.exponent (g.node (node j)) ≠ 0 at active
    simpa only [exponent,extendScaleCoefficient_old] using active
  · intro j used i coefficient
    rw [exponent] at used
    obtain ⟨j,rfl,haveOld⟩ := g.used_row_of_reindexed used
    change J.F.coefficient (g.node j) (g.node (node i)) ≠ 0 at coefficient
    rw [g.coefficients j haveOld.1] at coefficient
    obtain ⟨prior,eq,next⟩ := previous j haveOld i coefficient
    exact ⟨prior,congrArg g.node eq,next⟩
  · intro j newResidual
    cases oldResidual : v.residual with
    | bounded k =>
      obtain ⟨u,impossible,_⟩ := keptBounded oldResidual
      rw [newResidual] at impossible
      cases impossible
    | free k =>
      have eq := Residual.free.inj ((keptFree oldResidual).symm.trans newResidual)
      subst j
      obtain ⟨head,last⟩ := independent k oldResidual
      refine ⟨fun active => head ?_,?_⟩
      · rw [← g.freeNode,exponent,extendScaleCoefficient_old] at active
        exact active
      · intro j used coefficient
        rw [exponent] at used
        obtain ⟨j,rfl,haveOld⟩ := g.used_row_of_reindexed used
        rw [← g.freeNode,g.coefficients j haveOld.1] at coefficient
        obtain ⟨last,eq,close⟩ := last j haveOld coefficient
        exact ⟨last,congrArg g.node eq,close⟩
  · intro j newResidual positive
    obtain ⟨_,_,u,_,coeff,_,read⟩ := placed
    cases oldResidual : v.residual with
    | free k => simp only [oldResidual,newResidual] at read
    | bounded k =>
      simp only [oldResidual,newResidual] at read
      rw [← read,coeff]
      exact bounded k oldResidual positive
  · intro initial j newResidual i used edge
    rw [exponent] at used
    obtain ⟨i,rfl,haveOld⟩ := g.used_row_of_reindexed used
    cases oldResidual : v.residual with
    | free k =>
      have impossible := (keptFree oldResidual).symm.trans newResidual
      cases impossible
    | bounded k =>
      have oldEdge : ¬ noBackgroundEdge a room ξ (background i) :=
        fun no => edge (backgroundTransfer initial k oldResidual i haveOld no)
      obtain ⟨last,eq,finish⟩ := dependent initial k oldResidual i haveOld oldEdge
      exact ⟨last,congrArg g.node eq,finish⟩

/-- The selected chain keeps the scale bounds and the normalized
residual derivative on the same cofinal clock. -/
theorem reindexed_chain_estimates {s : ℕ → ℕ} (same : g.SameStage s) (w : StageWidth I)
    {length : ℕ} (nodes : Fin length → Fin I.m) (ξ : Fin (I.n+I.k))
    (bounds : ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ i,
      I.field.scale (I.anchors.point a) (nodes i) ≤
        K * (1 + |Real.log (w.current I (I.anchors.point a))|))
    (ratio : Tendsto (fun a =>
      |fderiv ℝ (Real.log ∘ w.current I) (I.anchors.point a) (Pi.single ξ 1)| /
        ∏ i, I.field.scale (I.anchors.point a) (nodes i)) atTop (𝓝 1)) :
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ i,
      J.field.scale (J.anchors.point a) (g.node (nodes i)) ≤
        K * (1 + |Real.log ((g.raiseWidth w).current J (J.anchors.point a))|)) ∧
    Tendsto (fun a =>
      |fderiv ℝ (Real.log ∘ (g.raiseWidth w).current J) (J.anchors.point a) (Pi.single (g.position ξ) 1)| /
        ∏ i, J.field.scale (J.anchors.point a) (g.node (nodes i))) atTop (𝓝 1) := by
  have scales : ∀ᶠ a in atTop, ∀ i,
      J.field.scale (J.anchors.point a) (g.node (nodes i)) =
        I.field.scale (I.anchors.point (s a)) (nodes i) := by
    filter_upwards [same.germs,same.2.1] with a values hit i
    exact (values.self_of_nhds.1 (nodes i)).trans
      (congrArg (fun x => I.field.scale x (nodes i)) hit)
  obtain ⟨K,hK,oldBounds⟩ := bounds
  refine ⟨⟨K,hK,?_⟩,?_⟩
  · filter_upwards [scales,same.width_partials w,same.1.tendsto_atTop.eventually oldBounds]
      with a scaleRead widthRead paid i
    rw [scaleRead i,widthRead.1]
    exact paid i
  · apply (ratio.comp same.1.tendsto_atTop).congr'
    filter_upwards [scales,same.width_partials w] with a scaleRead widthRead
    simp only [Function.comp_apply,widthRead.2 ξ,scaleRead]

#print axioms reindexed_chain_estimates
#print axioms used_row_of_reindexed
#print axioms reindexed_sole_chain

end Hilbert16.CleanRoom.Retention

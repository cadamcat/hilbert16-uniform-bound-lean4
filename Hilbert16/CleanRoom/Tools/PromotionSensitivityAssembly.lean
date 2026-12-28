import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.AffineRowDerivative
import Hilbert16.CleanRoom.Tools.PromotionAnchorProduct
import Hilbert16.CleanRoom.Tools.PromotionChainSensitivity
import Hilbert16.CleanRoom.Tools.PromotionGraphReader
import Hilbert16.CleanRoom.Tools.ResidualGraphOrder
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
import Hilbert16.CleanRoom.Tools.RestrictionMatchesAlong
import Hilbert16.CleanRoom.Tools.RetainedBackgroundDerivative
/-! # The chain sensitivity from the actual inserted affine rows

The retained backgrounds have no derivative in the new residual.
The inserted rows have zero derivative except for the terminal
bounded row, whose derivative is one. The triangular graph then
has exactly the normalized logarithmic derivative on the actual
chart. Source: `05-elimination.tex:103–175,836–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I : Endpoint source} (ret : Retention X I) {l : ℕ}
  (p : Promotion l I.m I.k) (ξ : Fin (I.n+I.k))

/-- The selected chain's actual row functions on the ambient chart.
All fresh rows are zero except possibly the last bounded row,
which is the residual plus the centering constant. -/
def AddedRowModels : Prop :=
  ∀ i, i ∉ range ret.node → i ∉ range I.F.freeNode →
    (∀ j, p.residual = .free j → ∀ W : PacketRegimeWitness I.field.core,
      ∀ᶠ a in atTop, I.field.core.realBackgroundFunction (W.point a) i = 0) ∧
    (∀ j, p.residual = .bounded j →
      ((∃ t, t ∉ range ret.node ∧ i < t) → ∀ W : PacketRegimeWitness I.field.core,
        ∀ᶠ a in atTop, I.field.core.realBackgroundFunction (W.point a) i = 0) ∧
      ((∀ t, t ∉ range ret.node → t ≤ i) → ∃ c : ℝ, ∀ W : PacketRegimeWitness I.field.core,
        ∀ᶠ a in atTop, I.field.core.realBackgroundFunction (W.point a) i = c + W.point a ξ))

variable {last : Option (Fin I.k)} (graph : ResidualGraph I.F (range ret.node) last)

include graph

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The actual row models and retained common-regime identities
supply both parts of the sensitivity in a lift request. -/
theorem sensitivity_of_added_rows (calculus : Packages.FormulaPacketClosure source)
    (w : StageWidth I) (z : Fin (I.n+I.k)) (reg : w.Regular I)
    (dim : l+1 = I.n) (prescribed : HEq w (p.width (d := I.d+1))) (slot : HEq ξ p.directSlot)
    (freshInput : ξ ∉ range ret.position) (matched : ret.MatchesAlong)
    (models : AddedRowModels ret p ξ)
    (support : ∀ i, i ∉ range ret.node → p.exponent i ≠ 0 → ∀ j, j ∉ range ret.node → i ≤ j)
    (free : ∀ j, p.residual = .free j → last = some j)
    (bounded : ∀ j, p.residual = .bounded j → last = none)
    (freeFresh : ∀ j, p.residual = .free j → j ∉ range ret.free)
    (remainder : ∀ j, p.residual = .bounded j → 0 < (residualNodes I.F (range ret.node)).card → p.remainder j.castSucc = 0)
    (direct : ∀ j, p.residual = .bounded j → (residualNodes I.F (range ret.node)).card = 0 → |p.remainder j.castSucc| = 1)
    (firstUnit : ∀ i, i ∉ range ret.node → (∀ j, j ∉ range ret.node → i ≤ j) → |p.exponent i| = 1) :
    ResidualChain p ret I w ξ True ∧ LogSensitivity I w ξ z 1 := by
  let r := (residualNodes I.F (range ret.node)).card
  let node := residualOrder I.F (range ret.node)
  let row (i : Fin I.m) := fun x => I.field.core.realBackgroundFunction x i
  let noEdge (i : Fin I.m) := noBackgroundEdge I.anchors.point I.field.core.realDomain ξ (row i)
  have retained (i : Fin I.m) (dep : i ∉ range I.F.freeNode) (old : i ∈ range ret.node) : noEdge i := by
    obtain ⟨j,rfl⟩ := old
    have oldDep : j ∉ range X.F.freeNode := by
      rintro ⟨a,rfl⟩
      exact dep ⟨ret.free a,(ret.freeNode a).symm⟩
    exact ret.retained_noBackgroundEdge matched freshInput j oldDep
  have zeroEdge (i : Fin I.m) (test : ∀ W : PacketRegimeWitness I.field.core,
      ∀ᶠ a in atTop, row i (W.point a) = 0) : noEdge i := by
    apply noBackgroundEdge_of_affine_regimes I.anchors (row i) 0 (0 : Space (I.n+I.k) →L[ℝ] ℝ) ξ
    · rfl
    · intro W
      simpa using test W
  have background (j : Fin l) (hj : p.residual = .bounded j) (i : Fin I.m)
      (used : Factors.used I.F p.exponent i) (edge : ¬ noEdge i) :
      i ∉ range ret.node ∧ ∀ t, t ∉ range ret.node → t ≤ i := by
    have fresh : i ∉ range ret.node := fun h => edge (retained i used.1 h)
    refine ⟨fresh,fun t ht => ?_⟩
    by_contra! h
    exact edge (zeroEdge i (((models i fresh used.1).2 j hj).1 ⟨t,ht,h⟩))
  have freeZero (j : Fin I.k) (hj : p.residual = .free j) :
      ∀ᶠ a in atTop, ∀ i, i ∉ range I.F.freeNode →
        Target.backgroundPartial I.field.core (I.anchors.point a) (Pi.single ξ 1) i = 0 := by
    apply eventually_all.mpr
    intro i
    by_cases dep : i ∉ range I.F.freeNode
    · have h : noEdge i := by
        by_cases old : i ∈ range ret.node
        · exact retained i dep old
        · exact zeroEdge i ((models i old dep).1 j hj)
      obtain ⟨s,hs,eq⟩ := h
      filter_upwards [eq] with a ha _
      exact ha _ (I.anchors.admissible a) (by rwa [dist_self])
    · exact Eventually.of_forall fun _ h => (dep h).elim
  have boundedUnit (j : Fin l) (hj : p.residual = .bounded j) (i : Fin r) (hi : i.val+1 = r) :
      ∀ᶠ a in atTop, |Target.backgroundPartial I.field.core (I.anchors.point a) (Pi.single ξ 1) (node i)| = 1 := by
    have largest (t : Fin I.m) (ht : t ∉ range ret.node) : t ≤ node i := by
      have dep : t ∉ range I.F.freeNode := by
        rintro ⟨k,rfl⟩
        have hit := (graph.1 k).mp ht
        rw [bounded j hj] at hit
        cases hit
      have mem : t ∈ range node := by rw [show node = residualOrder I.F (range ret.node) from rfl,range_residualOrder]; exact ⟨ht,dep⟩
      obtain ⟨q,rfl⟩ := mem
      exact node.monotone (by change q.val ≤ i.val; have := q.isLt; omega)
    obtain ⟨c,model⟩ := ((models (node i) (residualOrder_mem i).1 (residualOrder_mem i).2).2 j hj).2 largest
    obtain ⟨d,hd,deriv⟩ := affine_derivative_of_regimes I.anchors (row (node i)) c
      (ContinuousLinearMap.proj ξ) model
    filter_upwards [deriv] with a ha
    change |fderiv ℝ (row (node i)) (I.anchors.point a) (Pi.single ξ 1)| = 1
    rw [ha _ (I.anchors.admissible a) (by rwa [dist_self])]
    simp
  obtain ⟨entry,adj,exit⟩ := residualGraph_unit_edges graph firstUnit free
  have sole := soleChain_of_residualGraph graph support free remainder background
  have exactDerivative := sole.exact_anchor_product (P := I.field) (B := I.anchors) dim prescribed slot
    (fun i => (residualOrder_mem i).2) entry adj direct exit (fun i => (I.slots i).value) freeZero boundedUnit
  have exponent : w.exponent = p.exponent := by
    rcases I with ⟨TI,MI,KI,NI,dI,GI,bI,YI,BI,HI⟩
    change l+1 = NI at dim
    subst NI
    obtain rfl := eq_of_heq prescribed
    rfl
  exact normalized_chain_sensitivity ret p w ξ z graph calculus reg exponent support free freeFresh remainder direct firstUnit background exactDerivative

#print axioms sensitivity_of_added_rows

end Hilbert16.CleanRoom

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
import Hilbert16.CleanRoom.MoveSamples
import Hilbert16.CleanRoom.ResidualTransfer
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PromotionGraphReader
import Hilbert16.CleanRoom.Tools.PromotionLogScale
import Hilbert16.CleanRoom.Tools.PromotionSensitivityNumerics
import Hilbert16.CleanRoom.Tools.PromotionWidthFeedback
import Hilbert16.CleanRoom.Tools.ResidualGraphOrder
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
/-! # The sensitivity certificate of a normalized insertion chain

The algebraic graph, the uniform absence of other background edges,
and the actual normalized derivative yield the whole residual and
logarithmic sensitivity assertions at the insertion. Source:
`05-elimination.tex:103–175,836–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I : Endpoint source} (ret : Retention X I) {l : ℕ}
  (p : Promotion l I.m I.k) (w : StageWidth I) (ξ z : Fin (I.n+I.k))
  {last : Option (Fin I.k)} (graph : ResidualGraph I.F (range ret.node) last)

include graph

/-- The normalized derivative on the actual flag has exactly the
product of the converted scales as its magnitude. Its logarithmic
size bound follows from the strict width and the first chain coefficient. -/
theorem normalized_chain_sensitivity (calculus : Packages.FormulaPacketClosure source)
    (reg : w.Regular I) (exponent : w.exponent = p.exponent)
    (support : ∀ i, i ∉ range ret.node → p.exponent i ≠ 0 → ∀ j, j ∉ range ret.node → i ≤ j)
    (free : ∀ j, p.residual = .free j → last = some j)
    (freeFresh : ∀ j, p.residual = .free j → j ∉ range ret.free)
    (remainder : ∀ j, p.residual = .bounded j → 0 < (residualNodes I.F (range ret.node)).card → p.remainder j.castSucc = 0)
    (direct : ∀ j, p.residual = .bounded j → (residualNodes I.F (range ret.node)).card = 0 → |p.remainder j.castSucc| = 1)
    (firstUnit : ∀ i, i ∉ range ret.node → (∀ j, j ∉ range ret.node → i ≤ j) → |p.exponent i| = 1)
    (background_edge : ∀ j, p.residual = .bounded j → ∀ i,
      Factors.used I.F p.exponent i → ¬ noBackgroundEdge I.anchors.point I.field.core.realDomain ξ
        (fun x => I.field.core.realBackgroundFunction x i) →
        i ∉ range ret.node ∧ ∀ l, l ∉ range ret.node → l ≤ i)
    (exactDerivative : ∀ᶠ a in atTop,
      |fderiv ℝ (Real.log ∘ w.current I) (I.anchors.point a) (Pi.single ξ 1)| =
        ∏ i, I.field.scale (I.anchors.point a) (residualOrder I.F (range ret.node) i)) :
    ResidualChain p ret I w ξ True ∧ LogSensitivity I w ξ z 1 := by
  let r := (residualNodes I.F (range ret.node)).card
  let node := residualOrder I.F (range ret.node)
  obtain ⟨entry,adj,exit⟩ := residualGraph_unit_edges graph firstUnit free
  have sole := soleChain_of_residualGraph graph support free remainder background_edge
  obtain ⟨head,K,positive,first,hK,scales⟩ := reg.logarithmic_scale_bound calculus
  have headLe (i : Fin r) : head ≤ node i := by
    by_contra! h
    let j : Fin r := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
    have order : node j ≤ node i := node.monotone (by change 0 ≤ i.val; omega)
    have zero := first (node j) (order.trans_lt h)
    rw [exponent] at zero
    have one := entry j rfl
    rw [zero,abs_zero] at one
    norm_num at one
  have scaleBound : ∀ᶠ a in atTop, ∀ i : Fin r,
      I.field.scale (I.anchors.point a) (node i) ≤ K * (1 + |Real.log (w.current I (I.anchors.point a))|) :=
    scales.mono fun a ha i => ha (node i) (headLe i)
  have diverges (i : Fin r) : Tendsto (fun a => I.field.scale (I.anchors.point a) (node i)) atTop atTop := by
    apply (I.anchors.flag.diverges (node i)).congr
    intro a
    have inside : I.anchors.point a ∈ I.field.core.realDomain := I.anchors.admissible a
    rw [RealPacketField.scale,dite_eq_left inside]
    exact I.anchors.flag_scale a _
  obtain ⟨ratio,size⟩ := residual_product_estimates (fun a i => I.field.scale (I.anchors.point a) (node i))
    (w.current I ∘ I.anchors.point)
    (fun a => fderiv ℝ (Real.log ∘ w.current I) (I.anchors.point a) (Pi.single ξ 1))
    diverges K hK scaleBound exactDerivative
  constructor
  · refine ⟨rfl,r,node,sole,fun i => residualOrder_mem i,entry,adj,direct,?_,⟨K,hK,scaleBound⟩,ratio⟩
    intro j hj
    exact ⟨freeFresh j hj,exit j hj⟩
  · exact ⟨reg.feedback_tends_zero calculus z,size⟩

#print axioms normalized_chain_sensitivity

end Hilbert16.CleanRoom

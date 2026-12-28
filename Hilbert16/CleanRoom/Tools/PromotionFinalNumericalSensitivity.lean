import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.CenteredChainPromotion
import Hilbert16.CleanRoom.Tools.PromotionFinalChainCoefficients
import Hilbert16.CleanRoom.Tools.PromotionFinalNumericalValue
import Hilbert16.CleanRoom.Tools.PromotionFinalRowRegimes
import Hilbert16.CleanRoom.Tools.PromotionPassiveFiberReanchor
import Hilbert16.CleanRoom.Tools.PromotionPassiveFibers
import Hilbert16.CleanRoom.Tools.PromotionPhysicalChainData
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFloor
import Hilbert16.CleanRoom.Tools.PromotionRetainedDerivativeTest
import Hilbert16.CleanRoom.Tools.PromotionSensitivityAssembly
import Hilbert16.CleanRoom.Tools.ResidualGraphOrder
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The prescribed numerical chain on the actual physical chart

The incremental retained comparison and the primitive row
receipt identify the derivative of the complete calibrated
numerical promotion. Only the new residual participates in its
explicit derivative. Source: `05-elimination.tex:103–175,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan.ChainShape
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G H : Endpoint source} {R : FloorPlan G} (h : ChainShape R)
  (positive : 0 < G.n) (dim : l+1 = R.extension.ordinaryCount) (sg : Bool)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- The selected numerical promotion on the actual physical
ambient satisfies the normalized chain and logarithmic sensitivity
from the local retained-coordinate fiber comparison. -/
theorem physical_sensitivity_of_retained (calculus : Packages.FormulaPacketClosure source)
    {G' : Endpoint source} (oldM : G'.m = G.m) (oldK : G'.k = G.k) (oldN : G'.n = G.n)
    (ret : Retention G' H) (node : HEq ret.node R.extension.oldNode)
    (free : HEq ret.free R.free) (ordinary : HEq ret.ordinary R.extension.retainedOrdinary)
    (pass : ret.Passive) (fibers : ret.LocalFibers)
    (hm : H.m = R.extension.scaleCount) (hk : H.k = R.extension.freeCount)
    (hn : H.n = R.extension.ordinaryCount) (hd : H.d = G.d) (sig : HEq H.F R.extension.signature)
    (center : H.b = 0) (rows : R.ReferenceRowModels H) (w : StageWidth H)
    (width : HEq w R.width) (regular : w.Regular H) :
    ∃ (p : Promotion l H.m H.k) (ξ z : Fin (H.n+H.k)),
      HEq p (h.physicalPromotion positive dim sg) ∧ HEq ξ p.directSlot ∧
      HEq z (Fin.castAdd H.k (Fin.last l)) ∧ HEq w (p.width (d := H.d+1)) ∧
      ξ ∉ range ret.position ∧ ResidualChain p ret H w ξ True ∧ LogSensitivity H w ξ z 1 := by
  rcases G' with ⟨U₀,M₀,K₀,N₀,d₀,F₀,c₀,Y₀,B₀,H₀⟩
  change M₀ = G.m at oldM
  change K₀ = G.k at oldK
  change N₀ = G.n at oldN
  subst M₀ K₀ N₀
  rcases H with ⟨U,M,K,N,d,F',c,Y,B,H⟩
  change M = R.extension.scaleCount at hm
  change K = R.extension.freeCount at hk
  change N = R.extension.ordinaryCount at hn
  change d = G.d at hd
  have dN : N = l+1 := hn.trans dim.symm
  clear hn
  subst M K N d
  have sameF : F' = R.extension.signature := eq_of_heq sig
  subst F'
  let p := h.physicalPromotion positive dim sg
  let ξ := p.directSlot
  let z := Fin.castAdd R.extension.freeCount (Fin.last l)
  have nodes : ret.node = R.extension.oldNode := eq_of_heq node
  have frees : ret.free = R.free := eq_of_heq free
  have prescription := width.trans (h.physicalPromotion_width positive dim sg).symm
  have graph : ResidualGraph R.extension.signature (range ret.node) h.last := by rw [nodes]; exact h.graph
  have indexFresh : ∀ j : Fin l, p.residual = .bounded j →
      Fin.castAdd R.extension.freeCount j.castSucc ∉ range ret.position := by
    intro j eq
    have terminal := h.physicalPromotion_bounded_terminal positive dim sg eq
    have fresh := h.ordinaryFresh _ terminal
    have ord : j.castSucc ∉ range ret.ordinary := by
      intro hit
      apply fresh
      obtain ⟨i,hi⟩ := hit
      have same : Fin.cast dim (ret.ordinary i) = R.extension.retainedOrdinary i := by
        have cast {N N' : ℕ} (e : N=N') {f : Fin G.n ↪ Fin N} {g : Fin G.n ↪ Fin N'}
            (same : HEq f g) : ∀ i, Fin.cast e (f i) = g i := by subst N'; rw [eq_of_heq same]; simp
        exact cast dim ordinary i
      exact ⟨i,same.symm.trans (congrArg (Fin.cast dim) hi)⟩
    exact (Retention.position_ordinary_not_range (p := ret) j.castSucc).mpr ord
  have freshInput : ξ ∉ range ret.position := by
    unfold ξ Promotion.directSlot
    cases eq : p.residual with
    | free j => exact (Retention.position_free_not_range (p := ret) j).mpr (by rw [frees]; exact h.physical_free_fresh positive dim sg eq)
    | bounded j => exact indexFresh j eq
  have models : AddedRowModels ret p ξ := by
    intro i fresh dep
    have freshR : i ∉ range R.extension.oldNode := by rwa [nodes] at fresh
    constructor
    · intro j eq
      have terminal := h.physicalPromotion_free_terminal positive dim sg eq
      have none : h.ordinary = none := by
        by_contra present
        have contradiction := h.terminal.mpr present
        rw [terminal] at contradiction
        cases contradiction
      exact rows.zero_regimes center i freshR dep i rfl dep ((h.row i freshR dep).2 (Or.inl none))
    · intro j eq
      constructor
      · intro before
        have beforeR : ∃ t, t ∉ range R.extension.oldNode ∧ i < t := by rwa [nodes] at before
        exact rows.zero_regimes center i freshR dep i rfl dep ((h.row i freshR dep).2 (Or.inr beforeR))
      · intro largest
        let j' := Fin.cast dim j.castSucc
        have term := h.physicalPromotion_bounded_terminal positive dim sg eq
        have freshOrd := h.ordinaryFresh j' term
        have small : j'.val < R.extension.ordinaryCount-G.n := by
          by_contra! hlarge
          let a : Fin G.n := ⟨j'.val-(R.extension.ordinaryCount-G.n),by have := j'.isLt; omega⟩
          exact freshOrd ⟨a,Fin.ext (by rw [R.retained]; dsimp only [a]; omega)⟩
        have endR : ∀ t, t ∉ range R.extension.oldNode → t ≤ i := by rwa [nodes] at largest
        obtain ⟨c,model⟩ := (h.row i freshR dep).1 j' term endR
        have pos : ξ.val = j'.val := by unfold ξ Promotion.directSlot; rw [eq]; rfl
        exact ⟨c,rows.affine_regimes center i freshR dep i rfl dep j' small ξ pos c model⟩
  have support : ∀ i, i ∉ range ret.node → p.exponent i ≠ 0 → ∀ j, j ∉ range ret.node → i ≤ j := by
    rw [nodes]
    exact h.first_support sg
  have freeTerminal : ∀ j, p.residual = .free j → h.last = some j :=
    fun j => h.physicalPromotion_free_terminal positive dim sg
  have boundedTerminal : ∀ j, p.residual = .bounded j → h.last = none := by
    intro j eq
    have terminal := h.physicalPromotion_bounded_terminal positive dim sg eq
    apply h.terminal.mpr
    rw [terminal]
    exact Option.some_ne_none _
  have freeFresh : ∀ j, p.residual = .free j → j ∉ range ret.free := by
    rw [frees]
    exact fun _ => h.physical_free_fresh positive dim sg
  have remainder : ∀ j, p.residual = .bounded j → 0 < (residualNodes R.extension.signature (range ret.node)).card → p.remainder j.castSucc = 0 := by
    rw [nodes]
    exact fun _ _ => h.physical_bounded_indirect positive dim sg
  have direct : ∀ j, p.residual = .bounded j → (residualNodes R.extension.signature (range ret.node)).card = 0 → |p.remainder j.castSucc| = 1 := by
    rw [nodes]
    exact fun _ => h.physical_bounded_direct positive dim sg
  have first : ∀ i, i ∉ range ret.node → (∀ j, j ∉ range ret.node → i ≤ j) → |p.exponent i| = 1 := by
    rw [nodes]
    exact h.first_coefficient sg
  obtain ⟨chain,sensitivity⟩ := sensitivity_of_added_rows_on_retained ret p ξ graph calculus w z regular rfl prescription HEq.rfl
    (fibers.derivative_test p ξ freshInput) models support freeTerminal boundedTerminal freeFresh remainder direct first
  exact ⟨p,ξ,z,HEq.rfl,HEq.rfl,HEq.rfl,prescription,freshInput,chain,sensitivity⟩

theorem physical_sensitivity (calculus : Packages.FormulaPacketClosure source)
    (ret : Retention G H) (node : HEq ret.node R.extension.oldNode)
    (free : HEq ret.free R.free) (ordinary : HEq ret.ordinary R.extension.retainedOrdinary)
    (pass : ret.Passive) (fibers : ret.LocalFibers)
    (hm : H.m = R.extension.scaleCount) (hk : H.k = R.extension.freeCount)
    (hn : H.n = R.extension.ordinaryCount) (hd : H.d = G.d) (sig : HEq H.F R.extension.signature)
    (center : H.b = 0) (rows : R.ReferenceRowModels H) (w : StageWidth H)
    (width : HEq w R.width) (regular : w.Regular H) :
    ∃ (p : Promotion l H.m H.k) (ξ z : Fin (H.n+H.k)),
      HEq p (h.physicalPromotion positive dim sg) ∧ HEq ξ p.directSlot ∧
      HEq z (Fin.castAdd H.k (Fin.last l)) ∧ HEq w (p.width (d := H.d+1)) ∧
      ResidualChain p ret H w ξ True ∧ LogSensitivity H w ξ z 1 := by
  obtain ⟨p,ξ,z,matchPromotion,slot,axis,read,_,chain,sensitivity⟩ :=
    h.physical_sensitivity_of_retained positive dim sg calculus rfl rfl rfl ret node free ordinary pass fibers
      hm hk hn hd sig center rows w width regular
  exact ⟨p,ξ,z,matchPromotion,slot,axis,read,chain,sensitivity⟩

#print axioms physical_sensitivity_of_retained
#print axioms physical_sensitivity

end Hilbert16.CleanRoom.FloorPlan.ChainShape

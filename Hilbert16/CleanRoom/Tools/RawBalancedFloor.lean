import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.InsertedFloor
import Hilbert16.CleanRoom.PromotedFloor
import Hilbert16.CleanRoom.Tools.AffineAddedRows
import Hilbert16.CleanRoom.Tools.AffineSaturation
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.FreeExtensionSaturation
import Hilbert16.FlagSequences.FreeNodeCounts
import Hilbert16.FlagSequences.InitialPromotion
import Hilbert16.FlagSequences.OrdinaryPromotion
import Hilbert16.FlagSequences.PromotionSelection
import Hilbert16.FlagSequences.ProtectedBlocks
import Hilbert16.FlagSequences.ProtectedSaturation
import Hilbert16.FlagSequences.SaturationProgress
import Hilbert16.Retest.PrefixSupport
/-! A numerical scalar insertion with its conserved independent
dimension and affine ordinary background rows still recorded.
Source: `02-flags.tex:159–188`, `05-elimination.tex:836–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPromotion

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

/-- The selected flag before separating its old ordinary slots
from the possibly new bounded residual. -/
structure RawBalancedFloor {m n k : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n) (δ : NumericalWidth) where
  extension : RetainingExtension A
  saturated : Saturated extension.flag.sequence
  free : Fin k ↪o Fin extension.freeCount
  preserves : ∀ i, extension.oldNode (F.freeNode i) = extension.signature.freeNode (free i)
  balance : extension.ordinaryCount + extension.freeCount = n + k + 1
  rows : extension.AddedAffineRows
  exponent : Space extension.scaleCount
  strict : 0 < exponentOfCoordinates extension.scaleCount exponent
  residual : Space extension.ordinaryCount →L[ℝ] ℝ
  constant : ℝ
  recovery : ∀ a, δ.value (extension.subsequence a) = Real.exp
    (-(∑ j, exponent j * extension.flag.sequence.scale a j) -
      (residual (extension.flag.ordinary a) + constant))

variable {m n k : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n) (δ : NumericalWidth)

/-- The actual scalar expansion and the subsequent protected
saturation choose the one degree and its affine row germs together. -/
theorem raw_balanced_floor (sat : Saturated A.sequence) : Nonempty (RawBalancedFloor A δ) := by
  classical
  let B := withFloor A δ
  have small : Tendsto (fun q => B.ordinary q (Fin.last n)) atTop (𝓝 0) := by
    simpa only [B,withFloor,addOrdinary,Fin.snoc_last] using δ.tends_zero
  have sign : ∀ q, 0 < lateralSign true * B.ordinary q (Fin.last n) := by
    intro q
    simpa [B,withFloor,addOrdinary,lateralSign] using δ.positive q
  obtain ⟨E,he⟩ := heightSelected_initial_ordinary_promotion B (Fin.last n) true small sign
  let kept := (Finset.univ.filter (fun i => i ∈ range F.freeNode)).map E.oldNode.toEmbedding
  have hkept : ProtectedFreeCut E.flag.sequence kept :=
    protected_cut_of_free_extension (A := B) sat E.toFlagExtension E.old_free E.dependent_origin
  obtain ⟨D,saturated,rows,balance,keep⟩ := protected_saturation_affine
    (unprocessedDependents E.flag.sequence none).card E.flag none kept he
    (processed_cut_initial E.flag.sequence) hkept rfl
  have hfree (j : Fin m) (hj : j ∈ range F.freeNode) :
      D.oldNode (E.oldNode j) ∈ range D.signature.freeNode :=
    keep (E.oldNode j) (Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩)
  have dim : D.ordinaryCount ≤ n + 1 := by
    have bound := dimension_bound_from_kept_free D kept balance keep
    have card : kept.card = k := by dsimp [kept]; rw [Finset.card_map,free_node_set_card]
    rw [card] at bound
    have initial := E.dimension_balance
    omega
  let Q : OrdinaryPromotion B (Fin.last n) true := ordinaryPromotionOfSaturatedExtension E D saturated hfree dim true sign
  let retained : Fin n ↪ Fin E.ordinaryCount := {
    toFun i := E.retainedOrdinary ⟨i.castSucc,by intro h; have := congrArg Fin.val h; simp at this; omega⟩
    inj' := by
      intro i j h
      have eq := congrArg Subtype.val (E.retainedOrdinary.injective h)
      exact Fin.ext (congrArg (fun z : Fin (n+1) => z.val) eq) }
  let first : RetainingExtension A := {
    toFlagExtension := {
      scaleCount := E.scaleCount
      freeCount := E.freeCount
      ordinaryCount := E.ordinaryCount
      signature := E.signature
      flag := E.flag
      subsequence := E.subsequence
      strictMono := E.strictMono
      oldNode := E.oldNode
      old_scale := E.old_scale
      old_dependent := E.old_dependent
      old_background := E.old_background
      old_coefficient := E.old_coefficient
      no_new_old_terms := E.no_new_old_terms }
    retainedOrdinary := retained
    retained_values := by
      intro q i
      refine (E.retained_values q ⟨i.castSucc,by intro h; have := congrArg Fin.val h; simp at this; omega⟩).trans ?_
      simp only [B,withFloor,addOrdinary,Fin.snoc_castSucc] }
  have firstRows : first.AddedAffineRows := by
    intro j dep fresh
    obtain ⟨i,hi,eq⟩ := E.dependent_origin j dep
    exact (fresh i hi eq).elim
  let S := first.trans D
  obtain ⟨free,preserve⟩ := preserved A δ Q
  have initial := E.dimension_balance
  refine ⟨⟨S,saturated,free,preserve,?_,firstRows.trans rows,Q.exponent,first_positive A δ Q,
    Q.residualLinear,Q.residualConstant,?_⟩⟩
  · change D.ordinaryCount + D.freeCount = n+k+1
    omega
  · intro a
    change δ.value (E.subsequence (D.subsequence a)) = Real.exp
      (-(∑ j, Q.exponent j * D.flag.sequence.scale a j) -
      (Q.residualLinear (D.flag.ordinary a) + Q.residualConstant))
    have recovered := Q.recovery a
    change B.ordinary (E.subsequence (D.subsequence a)) (Fin.last n) = lateralSign true * Real.exp
      (-(∑ j, Q.exponent j * D.flag.sequence.scale a j) -
      (Q.residualLinear (D.flag.ordinary a) + Q.residualConstant)) at recovered
    simpa [B,withFloor,addOrdinary,lateralSign] using recovered

#print axioms raw_balanced_floor

end Hilbert16.CleanRoom.FloorPromotion

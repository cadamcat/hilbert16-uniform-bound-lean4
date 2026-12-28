import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.InsertedFloor
import Hilbert16.CleanRoom.PromotedFloor
import Hilbert16.CleanRoom.Tools.AffineAddedRows
import Hilbert16.CleanRoom.Tools.InitialPromotionChain
import Hilbert16.CleanRoom.Tools.InitialResidualShape
import Hilbert16.CleanRoom.Tools.NormalizedSaturationTrace
import Hilbert16.CleanRoom.Tools.RawBalancedFloor
import Hilbert16.CleanRoom.Tools.ResidualBackgroundTrace
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.FlagSequences.ExtensionTransport
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.FreeExtensionSaturation
import Hilbert16.FlagSequences.FreeNodeCounts
import Hilbert16.FlagSequences.InitialPromotion
import Hilbert16.FlagSequences.OrdinaryPromotion
import Hilbert16.FlagSequences.ProtectedBlocks
import Hilbert16.FlagSequences.ProtectedSaturation
import Hilbert16.FlagSequences.SaturationProgress
/-! # The raw one-residual floor with its actual normalized chain

The numerical floor retains its exact single residual, the
coefficients of the logarithmic chain, and the precise ordinary
background of each added dependent row. Source:
`02-flags.tex:159–188`, `05-elimination.tex:103–117,138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPromotion

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

/-- The selected actual one-residual numerical floor and its
normalized chain. The old ordinary and scale positions are fixed. -/
structure RawChainFloor {m n k : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n) (δ : NumericalWidth) where
  raw : RawBalancedFloor A δ
  last : Option (Fin raw.extension.freeCount)
  ordinary : Option (Fin raw.extension.ordinaryCount)
  graph : ResidualGraph raw.extension.signature (range raw.extension.oldNode) last
  background : ResidualBackground raw.extension.flag (range raw.extension.oldNode)
    (range raw.extension.retainedOrdinary) last ordinary
  constant : raw.constant = 0
  scalar : (Function.Surjective raw.extension.oldNode ∧ ∃ j, ordinary = some j ∧
      raw.residual = ContinuousLinearMap.proj j) ∨
    ∃ first, first ∉ range raw.extension.oldNode ∧ |raw.exponent first| = 1 ∧
      (∀ j, j ∉ range raw.extension.oldNode → first ≤ j ∧ (j ≠ first → raw.exponent j = 0)) ∧
      raw.residual = 0

variable {m n k : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n) (δ : NumericalWidth)

/-- The actual numerical construction can choose all the normalized
chain receipts at the same time as the exact floor realization. -/
theorem raw_chain_floor (sat : Saturated A.sequence) : Nonempty (RawChainFloor A δ) := by
  classical
  let B := withFloor A δ
  have small : Tendsto (fun q => B.ordinary q (Fin.last n)) atTop (𝓝 0) := by
    simpa only [B,withFloor,addOrdinary,Fin.snoc_last] using δ.tends_zero
  have sign : ∀ q, 0 < lateralSign true * B.ordinary q (Fin.last n) := by
    intro q
    simpa [B,withFloor,addOrdinary,lateralSign] using δ.positive q
  obtain ⟨E,he,shape⟩ := heightSelected_initial_normalized_promotion B (Fin.last n) true small sign
  let kept := (Finset.univ.filter (fun i => i ∈ range F.freeNode)).map E.oldNode.toEmbedding
  have hkept : ProtectedFreeCut E.flag.sequence kept :=
    protected_cut_of_free_extension (A := B) sat E.toFlagExtension E.old_free E.dependent_origin
  obtain ⟨D,saturated,trace,balance,keep⟩ := protected_saturation_trace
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
  obtain ⟨chain⟩ := normalized_chain E D shape trace hfree
  have rows := trace.addedAffineRows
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
  have total : S.ordinaryCount + S.freeCount = n+k+1 := by
    change D.ordinaryCount + D.freeCount = n+k+1
    omega
  let raw : RawBalancedFloor A δ := ⟨S,saturated,free,preserve,total,firstRows.trans rows,Q.exponent,
    first_positive A δ Q,Q.residualLinear,Q.residualConstant,by
      intro a
      change δ.value (E.subsequence (D.subsequence a)) = Real.exp
        (-(∑ j, Q.exponent j * D.flag.sequence.scale a j) -
          (Q.residualLinear (D.flag.ordinary a) + Q.residualConstant))
      have recovered := Q.recovery a
      change B.ordinary (E.subsequence (D.subsequence a)) (Fin.last n) = lateralSign true * Real.exp
        (-(∑ j, Q.exponent j * D.flag.sequence.scale a j) -
          (Q.residualLinear (D.flag.ordinary a) + Q.residualConstant)) at recovered
      simpa [B,withFloor,addOrdinary,lateralSign] using recovered⟩
  have ordinary : range S.retainedOrdinary = range (E.retainedOrdinary.trans D.retainedOrdinary) := by
    ext j
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨⟨i.castSucc,by intro h; have := congrArg Fin.val h; simp at this; omega⟩,rfl⟩
    · rintro ⟨i,rfl⟩
      have h : i.val.val < n := by
        have less := i.val.isLt
        by_contra no
        have eq : i.val = Fin.last n := Fin.ext (by change i.val.val = n; omega)
        exact i.property eq
      refine ⟨⟨i.val.val,h⟩,?_⟩
      change D.retainedOrdinary (E.retainedOrdinary _) = D.retainedOrdinary (E.retainedOrdinary i)
      congr 2
  refine ⟨⟨raw,chain.last,chain.ordinary,chain.graph,?_,chain.constant,?_⟩⟩
  · change ResidualBackground S.flag (range S.oldNode) (range S.retainedOrdinary) chain.last chain.ordinary
    rw [ordinary]
    exact chain.background
  · rcases chain.scalar with ⟨all,j,eq,linear⟩ | ⟨first,fresh,unit,order,linear⟩
    · exact Or.inl ⟨all,j,eq,linear⟩
    · refine Or.inr ⟨first,fresh,unit,order,?_⟩
      change E.residualLinear.comp (ordinaryCoordinateProjection D.retainedOrdinary) = 0
      rw [linear,ContinuousLinearMap.zero_comp]
#print axioms raw_chain_floor

end Hilbert16.CleanRoom.FloorPromotion

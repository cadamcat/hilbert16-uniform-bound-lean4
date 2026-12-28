import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.FreeNodeCounts
import Hilbert16.FlagSequences.FreeScaleInsertion
import Hilbert16.FlagSequences.LogRelations
import Hilbert16.FlagSequences.RelationReplacement
import Hilbert16.FlagSequences.ScalarElimination
import Hilbert16.PackageProofs.FiniteSaturation.ExactTransport
import Hilbert16.Separation.Flags
/-!
# Inserting a logarithm without changing old scales

Elimination of a selected free logarithm produces either one convergent
ordinary residual or one positive free scale of size bounded by the logarithm.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A logarithm insertion whose additional nodes are all free residuals. -/
structure FreeResidualInsertion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k) extends LogarithmInsertion A selected where
  new_free : ∀ j, j ∉ Set.range oldNode → j ∈ Set.range signature.freeNode
  dimension_balance : ordinaryCount + freeCount = n + k

/-- A convergent logarithmic residual becomes one additional ordinary
coordinate and converts the selected node into a dependent node. -/
theorem logarithmInsertion_bounded {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k)
    (E : ScalarExpansion A.sequence.scale (fun q => Real.log (A.sequence.scale q (F.freeNode selected))))
    (L : ℝ) (hL : Tendsto E.residual atTop (𝓝 L)) :
    Nonempty (FreeResidualInsertion A selected) := by
  classical
  let anchor := F.freeNode selected
  have hfree : anchor ∈ Set.range F.freeNode := ⟨selected, rfl⟩
  let A0 := restrictFlag A E.subsequence E.strictMono
  let B := addOrdinary A0 (fun q => E.multiplier * E.residual q) (E.multiplier * L)
    (hL.const_mul E.multiplier)
  let b : Space ((n + 1) + m) → ℝ := fun x => x (Fin.castAdd m (Fin.last n))
  have hb : AnalyticOnNhd ℝ b B.chart := fun x _ =>
    (ContinuousLinearMap.proj (Fin.castAdd m (Fin.last n)) : Space ((n + 1) + m) →L[ℝ] ℝ).analyticAt x
  have hbeval : ∀ q, b (Fin.append (B.ordinary q) (B.sequence.scale q)) =
      E.multiplier * E.residual q := by
    intro q
    simp only [b, B, addOrdinary, Fin.append_left, Fin.snoc_last]
  have hconv : Tendsto (fun q => b (Fin.append (B.ordinary q) (B.sequence.scale q)))
      atTop (𝓝 (E.multiplier * L)) := by
    simpa only [hbeval] using hL.const_mul E.multiplier
  have heq : ∀ q, Real.log (B.sequence.scale q anchor) =
      (∑ i, E.coefficient i * B.sequence.scale q i) +
        b (Fin.append (B.ordinary q) (B.sequence.scale q)) := by
    intro q
    rw [hbeval]
    exact E.exact_value q
  have hlead := log_relation_leading (orderedOfFlag B.sequence) anchor E.coefficient
    (fun q => b (Fin.append (B.ordinary q) (B.sequence.scale q))) (E.multiplier * L) hconv heq
  let G := convertedSignature F anchor hfree E.coefficient hlead
  let C := convertFreeFlag B anchor hfree E.coefficient hlead b (E.multiplier * L) hb hconv heq
  refine ⟨{
    scaleCount := m
    freeCount := (convertedFreeSet F anchor).card
    ordinaryCount := n + 1
    signature := G
    flag := C
    subsequence := E.subsequence
    strictMono := E.strictMono
    oldNode := (OrderIso.refl _).toOrderEmbedding
    old_scale := by intros; rfl
    old_dependent := ?_
    old_background := ?_
    old_coefficient := ?_
    no_new_old_terms := ?_
    scale_count := Nat.le_succ m
    ordinary_count := le_rfl
    free_preservation := ?_
    retainedOrdinary := ⟨Fin.castSucc, fun _ _ h =>
      Fin.ext (congrArg (fun j : Fin (n + 1) => j.val) h)⟩
    retained_values := ?_
    residual_bound := ?_
    new_free := ?_
    dimension_balance := by
      have hcount := converted_free_card F anchor hfree
      omega }⟩
  · intro i hi hnew
    exact hi ((convertedSignature_free F anchor hfree E.coefficient hlead i).mp hnew).1
  · intro q i hi
    have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
    change C.sequence.background q i = _
    simp only [C, convertFreeFlag, Function.update_of_ne hia, B, addOrdinary,
      A0, restrictFlag, Function.comp_def]
  · intro i hi j
    have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
    change G.coefficient i j = _
    simp only [G, convertedSignature_coefficient, Function.update_of_ne hia]
  · intro i hi j hj
    exact (hj ⟨j, rfl⟩).elim
  · intro i hi
    change (i ∈ Set.range G.freeNode ↔ i ≠ anchor)
    simpa only [G, convertedSignature_free, hi, true_and]
  · intro q i
    change C.ordinary q i.castSucc = _
    simp only [C, convertFreeFlag, B, addOrdinary, Fin.snoc_castSucc, A0, restrictFlag,
      Function.comp_def]
  · exact ⟨1, by norm_num, Eventually.of_forall fun q j hj => (hj ⟨j, rfl⟩).elim⟩
  · intro j hj
    exact (hj ⟨j, rfl⟩).elim

/-- A divergent logarithmic residual becomes one additional free scale.
Its coefficient in the exact relation bounds it by the selected logarithm. -/
theorem logarithmInsertion_unbounded {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k)
    (E : ScalarExpansion A.sequence.scale (fun q => Real.log (A.sequence.scale q (F.freeNode selected))))
    (hp : ∀ q, 0 < E.residual q) (hd : Tendsto E.residual atTop atTop)
    (cut : ℕ) (hcut : cut ≤ m)
    (hbefore : ∀ i : Fin m, i.val < cut → Tendsto
      (fun q => E.residual q / A.sequence.scale (E.subsequence q) i) atTop (𝓝 0))
    (hafter : ∀ i : Fin m, cut ≤ i.val → Tendsto
      (fun q => A.sequence.scale (E.subsequence q) i / E.residual q) atTop (𝓝 0)) :
    Nonempty (FreeResidualInsertion A selected) := by
  classical
  let anchor := F.freeNode selected
  have hfree : anchor ∈ Set.range F.freeNode := ⟨selected, rfl⟩
  let p : Fin (m + 1) := ⟨cut, Nat.lt_succ_of_le hcut⟩
  let A0 := restrictFlag A E.subsequence E.strictMono
  let B := insertFreeFlag A0 E.residual p hp hd hbefore hafter
  let anchor' := p.succAbove anchor
  have hfree' : anchor' ∈ Set.range (insertedSignature F p).freeNode :=
    (insertedSignature_free_old F p anchor).mpr hfree
  let c : Space (m + 1) := p.insertNth E.multiplier E.coefficient
  have hsum : ∀ q, (∑ i, c i * B.sequence.scale q i) =
      E.multiplier * E.residual q +
        ∑ i, E.coefficient i * A.sequence.scale (E.subsequence q) i := by
    intro q
    rw [Fin.sum_univ_succAbove _ p]
    simp only [c, B, insertFreeFlag, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      A0, restrictFlag, Function.comp_def]
  have heq : ∀ q, Real.log (B.sequence.scale q anchor') =
      (∑ i, c i * B.sequence.scale q i) + 0 := by
    intro q
    rw [hsum]
    simpa only [B, insertFreeFlag, anchor', Fin.insertNth_apply_succAbove,
      A0, restrictFlag, Function.comp_def, anchor, add_zero, zero_add, add_comm] using E.exact_value q
  have hlead := log_relation_leading (orderedOfFlag B.sequence) anchor' c (fun _ => 0)
    0 tendsto_const_nhds heq
  let G := convertedSignature (insertedSignature F p) anchor' hfree' c hlead
  let C := convertFreeFlag B anchor' hfree' c hlead (fun _ => 0) 0 analyticOnNhd_const
    tendsto_const_nhds heq
  obtain ⟨C0, hC0, hbound⟩ := log_relation_scale_bound (orderedOfFlag B.sequence) anchor'
    c (fun _ => 0) 0 tendsto_const_nhds heq p
      (by simpa only [c, Fin.insertNth_apply_same] using E.multiplier_ne_zero)
  refine ⟨{
    scaleCount := m + 1
    freeCount := (convertedFreeSet (insertedSignature F p) anchor').card
    ordinaryCount := n
    signature := G
    flag := C
    subsequence := E.subsequence
    strictMono := E.strictMono
    oldNode := Fin.succAboveOrderEmb p
    old_scale := ?_
    old_dependent := ?_
    old_background := ?_
    old_coefficient := ?_
    no_new_old_terms := ?_
    scale_count := le_rfl
    ordinary_count := Nat.le_succ n
    free_preservation := ?_
    retainedOrdinary := Function.Embedding.refl _
    retained_values := by intros; rfl
    residual_bound := ?_
    new_free := ?_
    dimension_balance := by
      have hconverted := converted_free_card (insertedSignature F p) anchor' hfree'
      have hinserted := inserted_free_card F p
      omega }⟩
  · intro q i
    change C.sequence.scale q (p.succAbove i) = _
    simp only [C, convertFreeFlag, B, insertFreeFlag, Fin.insertNth_apply_succAbove,
      A0, restrictFlag, Function.comp_def]
  · intro i hi hnew
    have h := (convertedSignature_free (insertedSignature F p) anchor' hfree' c hlead
      (p.succAbove i)).mp hnew
    exact hi ((insertedSignature_free_old F p i).mp h.1)
  · intro q i hi
    have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
    have hia' : p.succAbove i ≠ anchor' := fun h => hia ((Fin.succAboveOrderEmb p).injective h)
    change C.sequence.background q (p.succAbove i) = _
    simp only [C, convertFreeFlag, Function.update_of_ne hia', B, insertFreeFlag,
      Fin.insertNth_apply_succAbove, A0, restrictFlag, Function.comp_def]
  · intro i hi j
    have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
    have hia' : p.succAbove i ≠ anchor' := fun h => hia ((Fin.succAboveOrderEmb p).injective h)
    change G.coefficient (p.succAbove i) (p.succAbove j) = _
    simp only [G, convertedSignature_coefficient, Function.update_of_ne hia',
      insertedSignature_coefficient, insertedCoefficient, Fin.insertNth_apply_succAbove]
  · intro i hi j hj
    have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
    have hia' : p.succAbove i ≠ anchor' := fun h => hia ((Fin.succAboveOrderEmb p).injective h)
    change G.coefficient (p.succAbove i) j = 0
    cases j using Fin.succAboveCases p with
    | x =>
      simp only [G, convertedSignature_coefficient, Function.update_of_ne hia',
        insertedSignature_coefficient, insertedCoefficient, Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_same]
    | p j => exact (hj ⟨j, rfl⟩).elim
  · intro i hi
    change (p.succAbove i ∈ Set.range G.freeNode ↔ i ≠ anchor)
    simpa only [G, convertedSignature_free, insertedSignature_free_old, hi, true_and,
      anchor', ne_eq, Fin.succAbove_right_inj]
  · refine ⟨C0, hC0, ?_⟩
    filter_upwards [hbound] with q hq
    intro j hj
    cases j using Fin.succAboveCases p with
    | x =>
      simpa only [C, convertFreeFlag, orderedOfFlag, B, insertFreeFlag, anchor',
        Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, A0, restrictFlag,
        Function.comp_def] using hq
    | p j => exact (hj ⟨j, rfl⟩).elim

  · intro j hj
    cases j using Fin.succAboveCases p with
    | x =>
      exact (convertedSignature_free (insertedSignature F p) anchor' hfree' c hlead p).mpr
        ⟨insertedSignature_free_new F p, fun h => (Fin.succAbove_ne p anchor) h.symm⟩
    | p j => exact (hj ⟨j, rfl⟩).elim

/-- Inserting one free logarithm preserves every old scale and introduces
at most one positive large residual or one convergent ordinary residual. -/
theorem logarithmInsertionFree {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k) : Nonempty (FreeResidualInsertion A selected) := by
  obtain ⟨E⟩ := scalar_elimination A.sequence.scale
    (fun q => Real.log (A.sequence.scale q (F.freeNode selected)))
    A.sequence.positive A.sequence.diverges A.sequence.hierarchy
  rcases E.residual_kind with ⟨L, hL⟩ | ⟨hp, hd, cut, hcut, hbefore, hafter⟩
  · exact logarithmInsertion_bounded A selected E L hL
  · exact logarithmInsertion_unbounded A selected E hp hd cut hcut hbefore hafter

/-- Forget the additional free-residual certificate of logarithm insertion. -/
theorem logarithmInsertion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k) : Nonempty (LogarithmInsertion A selected) := by
  obtain ⟨I⟩ := logarithmInsertionFree A selected
  exact ⟨I.toLogarithmInsertion⟩

end Hilbert16.FlagSequences

namespace Hilbert16.Blueprint.Packages

/-- A single exact logarithm insertion with one residual at most.
Source: 02-flags.tex:94–99,120–130. -/
theorem flag_insert_logarithm_proof {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k) :
    Nonempty (LogarithmInsertion A selected) :=
  Hilbert16.FlagSequences.logarithmInsertion A selected

#print axioms flag_insert_logarithm_proof

end Hilbert16.Blueprint.Packages

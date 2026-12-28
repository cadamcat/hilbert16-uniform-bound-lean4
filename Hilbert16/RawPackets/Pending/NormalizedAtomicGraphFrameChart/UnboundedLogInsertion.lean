import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.FreeNodeCounts
import Hilbert16.FlagSequences.FreeScaleInsertion
import Hilbert16.FlagSequences.LogRelations
import Hilbert16.FlagSequences.LogarithmInsertion
import Hilbert16.FlagSequences.RelationReplacement
import Hilbert16.FlagSequences.ScalarElimination
import Hilbert16.PackageProofs.FiniteSaturation.ExactTransport
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
import Hilbert16.Separation.Flags
/-! # Independent logarithmic residual scales with linear backgrounds -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- The actual divergent logarithmic residual is inserted at its ordered
cut before converting the old free row. Source: 02-flags.tex:120–133. -/
abbrev unboundedLogInsertion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k)
    (E : ScalarExpansion A.sequence.scale (fun q => Real.log (A.sequence.scale q (F.freeNode selected))))
    (hp : ∀ q, 0 < E.residual q) (hd : Tendsto E.residual atTop atTop)
    (cut : ℕ) (hcut : cut ≤ m)
    (hbefore : ∀ i : Fin m, i.val < cut → Tendsto
      (fun q => E.residual q / A.sequence.scale (E.subsequence q) i) atTop (𝓝 0))
    (hafter : ∀ i : Fin m, cut ≤ i.val → Tendsto
      (fun q => A.sequence.scale (E.subsequence q) i / E.residual q) atTop (𝓝 0)) :
    FreeResidualInsertion A selected := by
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
  refine {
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
      omega }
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
  · obtain ⟨C0, hC0, hbound⟩ := log_relation_scale_bound (orderedOfFlag B.sequence) anchor'
      c (fun _ => 0) 0 tendsto_const_nhds heq p
        (by simpa only [c, Fin.insertNth_apply_same] using E.multiplier_ne_zero)
    refine ⟨C0, hC0, ?_⟩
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

/-- Inserting a scale inserts a zero background row at that same node.
Source: 02-flags.tex:120–133. -/
def insertedLogBackground {m n : ℕ} (B : Space n →L[ℝ] Space m) (p : Fin (m + 1)) :
    Space n →L[ℝ] Space (m + 1) :=
  ContinuousLinearMap.pi (p.insertNth 0 (fun i => (ContinuousLinearMap.proj i).comp B))

@[simp] theorem insertedLogBackground_new {m n : ℕ} (B : Space n →L[ℝ] Space m)
    (p : Fin (m + 1)) (t : Space n) : insertedLogBackground B p t p = 0 := by
  simp [insertedLogBackground]

@[simp] theorem insertedLogBackground_old {m n : ℕ} (B : Space n →L[ℝ] Space m)
    (p : Fin (m + 1)) (t : Space n) (i : Fin m) :
    insertedLogBackground B p t (p.succAbove i) = B t i := by
  simp [insertedLogBackground]

/-- The concrete unbounded insertion retains linear ordinary backgrounds
on the same selected ordinary sequence. Source: 02-flags.tex:120–133. -/
theorem unboundedLogInsertion_background {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k)
    (E : ScalarExpansion A.sequence.scale (fun q => Real.log (A.sequence.scale q (F.freeNode selected))))
    (hp : ∀ q, 0 < E.residual q) (hd : Tendsto E.residual atTop atTop)
    (cut : ℕ) (hcut : cut ≤ m)
    (hbefore : ∀ i : Fin m, i.val < cut → Tendsto
      (fun q => E.residual q / A.sequence.scale (E.subsequence q) i) atTop (𝓝 0))
    (hafter : ∀ i : Fin m, cut ≤ i.val → Tendsto
      (fun q => A.sequence.scale (E.subsequence q) i / E.residual q) atTop (𝓝 0))
    (B : Space n →L[ℝ] Space m) (hB : LinearFlagBackground A B) :
    LinearFlagBackground (unboundedLogInsertion A selected E hp hd cut hcut hbefore hafter).flag
      (insertedLogBackground B ⟨cut, Nat.lt_succ_of_le hcut⟩) := by
  classical
  let p : Fin (m + 1) := ⟨cut, Nat.lt_succ_of_le hcut⟩
  constructor
  · intro q
    ext i
    cases i using Fin.succAboveCases p with
    | x =>
      simp [unboundedLogInsertion, convertFreeFlag, insertFreeFlag,
        Function.update_of_ne (Fin.succAbove_ne p (F.freeNode selected)).symm,
        insertedLogBackground, p]
    | p i =>
      by_cases hi : i = F.freeNode selected
      · subst i
        simp [unboundedLogInsertion, convertFreeFlag, insertFreeFlag, insertedLogBackground,
          hB.2, p]
      · have hne : p.succAbove i ≠ p.succAbove (F.freeNode selected) :=
          fun h => hi ((Fin.succAboveOrderEmb p).injective h)
        simp [unboundedLogInsertion, convertFreeFlag, insertFreeFlag, restrictFlag,
          Function.update_of_ne hne, insertedLogBackground, hB.1, p, hi]
  · intro t j
    let I := unboundedLogInsertion A selected E hp hd cut hcut hbefore hafter
    cases hnode : I.signature.freeNode j using Fin.succAboveCases p with
    | x => exact insertedLogBackground_new B p t
    | p i =>
      have hf : p.succAbove i ∈ range I.signature.freeNode := ⟨j, hnode⟩
      have holdfree : i ∈ range F.freeNode := by
        by_contra h
        exact I.old_dependent i h hf
      obtain ⟨old, hold⟩ := holdfree
      rw [insertedLogBackground_old, ← hold]
      exact hB.2 _ old

end Hilbert16.RawPackets

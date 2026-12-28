import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.ExtensionTransport
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.FreeNodeCounts
import Hilbert16.FlagSequences.LogRelations
import Hilbert16.FlagSequences.LogarithmInsertion
import Hilbert16.FlagSequences.RelationReplacement
import Hilbert16.FlagSequences.ScalarElimination
import Hilbert16.PackageProofs.FiniteSaturation.ExactTransport
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
/-! # Ordinary logarithmic residuals with their coordinate projection -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- The bounded logarithmic residual is retained as its actual additional
ordinary coordinate. Source: 02-flags.tex:120–133. -/
abbrev boundedLogInsertion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k)
    (E : ScalarExpansion A.sequence.scale (fun q => Real.log (A.sequence.scale q (F.freeNode selected))))
    (L : ℝ) (hL : Tendsto E.residual atTop (𝓝 L)) :
    FreeResidualInsertion A selected := by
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
  refine {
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
      omega }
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

/-- The converted row is the new ordinary coordinate; all other background
rows retain the old ordinary arguments. Source: 02-flags.tex:120–133. -/
def boundedLogBackground {m n : ℕ} (B : Space n →L[ℝ] Space m) (anchor : Fin m) :
    Space (n + 1) →L[ℝ] Space m := by
  classical
  let drop : Space (n + 1) →L[ℝ] Space n := ordinaryCoordinateProjection Fin.castSucc
  exact ContinuousLinearMap.pi (fun i => if i = anchor then
    ContinuousLinearMap.proj (Fin.last n) else (ContinuousLinearMap.proj i).comp (B.comp drop))

@[simp] theorem boundedLogBackground_apply {m n : ℕ} (B : Space n →L[ℝ] Space m)
    (anchor : Fin m) (t : Space (n + 1)) (i : Fin m) :
    boundedLogBackground B anchor t i =
      if i = anchor then t (Fin.last n) else B (fun j => t j.castSucc) i := by
  classical
  by_cases hi : i = anchor <;>
    simp [boundedLogBackground, hi, ordinaryCoordinateProjection_apply] <;> rfl

/-- The concrete bounded insertion keeps linear ordinary backgrounds and
zero free rows. Source: 02-flags.tex:120–133. -/
theorem boundedLogInsertion_background {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k)
    (E : ScalarExpansion A.sequence.scale (fun q => Real.log (A.sequence.scale q (F.freeNode selected))))
    (L : ℝ) (hL : Tendsto E.residual atTop (𝓝 L))
    (B : Space n →L[ℝ] Space m) (hB : LinearFlagBackground A B) :
    LinearFlagBackground (boundedLogInsertion A selected E L hL).flag
      (boundedLogBackground B (F.freeNode selected)) := by
  classical
  constructor
  · intro q
    ext i
    by_cases hi : i = F.freeNode selected
    · subst i
      simp [boundedLogInsertion, convertFreeFlag, addOrdinary, boundedLogBackground_apply]
    · simp [boundedLogInsertion, convertFreeFlag, addOrdinary, restrictFlag,
        Function.update_of_ne hi, boundedLogBackground_apply, hi, hB.1]
  · intro t j
    let I := boundedLogInsertion A selected E L hL
    have hf : I.signature.freeNode j ∈ range I.signature.freeNode := ⟨j, rfl⟩
    have holdfree : I.signature.freeNode j ∈ range F.freeNode := by
      by_contra h
      exact I.old_dependent _ h hf
    have hf' : I.signature.freeNode j ∈ range F.freeNode ∧
        I.signature.freeNode j ≠ F.freeNode selected :=
      ⟨holdfree, (I.free_preservation _ holdfree).mp hf⟩
    rw [boundedLogBackground_apply, if_neg hf'.2]
    obtain ⟨old, hold⟩ := hf'.1
    rw [← hold]
    exact hB.2 _ old

end Hilbert16.RawPackets

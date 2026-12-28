import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.LogRelations
import Hilbert16.FlagSequences.LogarithmInsertion
import Hilbert16.FlagSequences.RelationReplacement
import Hilbert16.FlagSequences.ScalarElimination
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.BoundedLogInsertion
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
/-! # Projection across an ordinary logarithmic residual -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Deleting the new ordinary residual from the converted logarithmic
graph preserves the old relations and determines the deleted coordinate.
Source: 02-flags.tex:120–133. -/
theorem boundedLogProjection_graph {m k n : ℕ} (F : FlagSignature m k)
    (B : Space n →L[ℝ] Space m) (anchor : Fin m) (hfree : anchor ∈ range F.freeNode)
    (c : Space m) (hlead : ∃ j, anchor < j ∧ 0 < c j ∧ ∀ l, l < j → c l = 0) :
    let G := convertedSignature F anchor hfree c hlead
    let projection : Space ((n + 1) + m) → Space (n + m) := fun x =>
      Fin.append (fun i => x (Fin.castAdd m i.castSucc))
        (fun i => x (Fin.natAdd (n + 1) i))
    MapsTo projection (LinearFlagGraph G (boundedLogBackground B anchor)) (LinearFlagGraph F B) ∧
      InjOn projection (LinearFlagGraph G (boundedLogBackground B anchor)) := by
  classical
  dsimp only
  let G := convertedSignature F anchor hfree c hlead
  have hanchor : anchor ∉ range G.freeNode := by
    intro h
    exact ((convertedSignature_free F anchor hfree c hlead anchor).mp h).2 rfl
  constructor
  · intro x hx
    rw [linearFlagGraph_append]
    intro i hi
    have hne : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
    have hnew : i ∉ range G.freeNode := by
      intro h
      exact hi ((convertedSignature_free F anchor hfree c hlead i).mp h).1
    have h := hx i hnew
    simpa only [G, convertedSignature_coefficient, Function.update_of_ne hne,
      boundedLogBackground_apply, if_neg hne] using h
  · intro x hx y hy hxy
    have hz : ∀ i : Fin m, x (Fin.natAdd (n + 1) i) = y (Fin.natAdd (n + 1) i) := by
      intro i
      simpa only [Fin.append_right] using congrFun hxy (Fin.natAdd n i)
    have ht : ∀ i : Fin n, x (Fin.castAdd m i.castSucc) = y (Fin.castAdd m i.castSucc) := by
      intro i
      simpa only [Fin.append_left] using congrFun hxy (Fin.castAdd m i)
    have hxrow := hx anchor hanchor
    have hyrow := hy anchor hanchor
    simp only [G, convertedSignature_coefficient, Function.update_self,
      boundedLogBackground_apply, if_pos rfl, ite_true] at hxrow hyrow
    simp_rw [hz] at hxrow
    have hlast : x (Fin.castAdd m (Fin.last n)) = y (Fin.castAdd m (Fin.last n)) := by
      linarith
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => hz i) i
    exact Fin.lastCases hlast (fun j => ht j) i

/-- The actual bounded insertion has the faithful projection of its
converted logarithmic graph. Source: 02-flags.tex:120–133. -/
theorem boundedLogInsertion_faithful {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k)
    (E : ScalarExpansion A.sequence.scale (fun q => Real.log (A.sequence.scale q (F.freeNode selected))))
    (L : ℝ) (hL : Tendsto E.residual atTop (𝓝 L)) (B : Space n →L[ℝ] Space m) :
    FaithfulLinearLogExtension (boundedLogInsertion A selected E L hL).retaining B
      (boundedLogBackground B (F.freeNode selected)) := by
  classical
  let I := boundedLogInsertion A selected E L hL
  let anchor := F.freeNode selected
  have hfree : anchor ∈ range F.freeNode := ⟨selected, rfl⟩
  have hlead := log_relation_leading
    (orderedOfFlag (restrictFlag A E.subsequence E.strictMono).sequence)
    anchor E.coefficient (fun q => E.multiplier * E.residual q) (E.multiplier * L)
    (hL.const_mul E.multiplier) E.exact_value
  let projection : Space ((n + 1) + m) → Space (n + m) := fun x =>
    Fin.append (fun i => x (Fin.castAdd m i.castSucc))
      (fun i => x (Fin.natAdd (n + 1) i))
  have hp : ∀ x : Space ((n + 1) + m), retainedCoordinateProjection I.retaining x = projection x :=
    fun x => retainedCoordinateProjection_apply I.retaining x
  have hg : MapsTo projection (LinearFlagGraph I.signature (boundedLogBackground B anchor))
      (LinearFlagGraph F B) ∧ InjOn projection (LinearFlagGraph I.signature (boundedLogBackground B anchor)) :=
    boundedLogProjection_graph F B anchor hfree E.coefficient hlead
  constructor
  · intro x hx
    exact (hp x).symm ▸ hg.1 hx
  · intro x hx y hy hxy
    exact hg.2 hx hy ((hp x).symm.trans (hxy.trans (hp y)))

end Hilbert16.RawPackets

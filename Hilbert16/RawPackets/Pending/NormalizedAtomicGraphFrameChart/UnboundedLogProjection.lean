import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.FreeScaleInsertion
import Hilbert16.FlagSequences.LogRelations
import Hilbert16.FlagSequences.LogarithmInsertion
import Hilbert16.FlagSequences.RelationReplacement
import Hilbert16.FlagSequences.ScalarElimination
import Hilbert16.PackageProofs.FiniteSaturation.ExactTransport
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.UnboundedLogInsertion
/-! # Projection determines an inserted logarithmic residual scale -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- The converted row recovers the inserted scale from its nonzero
coefficient and the retained tuple. Source: 02-flags.tex:120–133. -/
theorem unboundedLogProjection_graph {m k n : ℕ} (F : FlagSignature m k)
    (B : Space n →L[ℝ] Space m) (p : Fin (m + 1))
    (anchor : Fin m) (hfree : anchor ∈ range F.freeNode)
    (μ : ℝ) (hμ : μ ≠ 0) (c : Space m)
    (hlead : ∃ j, p.succAbove anchor < j ∧ 0 < p.insertNth (α := fun _ => ℝ) μ c j ∧
      ∀ l, l < j → p.insertNth (α := fun _ => ℝ) μ c l = 0) :
    let G := convertedSignature (insertedSignature F p) (p.succAbove anchor)
      ((insertedSignature_free_old F p anchor).mpr hfree) (p.insertNth (α := fun _ => ℝ) μ c) hlead
    let projection : Space (n + (m + 1)) → Space (n + m) := fun x =>
      Fin.append (fun i => x (Fin.castAdd (m + 1) i))
        (fun i => x (Fin.natAdd n (p.succAbove i)))
    MapsTo projection (LinearFlagGraph G (insertedLogBackground B p)) (LinearFlagGraph F B) ∧
      InjOn projection (LinearFlagGraph G (insertedLogBackground B p)) := by
  classical
  dsimp only
  let hf := (insertedSignature_free_old F p anchor).mpr hfree
  let G := convertedSignature (insertedSignature F p) (p.succAbove anchor) hf (p.insertNth (α := fun _ => ℝ) μ c) hlead
  have hanchor : p.succAbove anchor ∉ range G.freeNode := by
    intro h
    exact ((convertedSignature_free _ _ hf _ hlead _).mp h).2 rfl
  constructor
  · intro x hx
    rw [linearFlagGraph_append]
    intro i hi
    have hne : p.succAbove i ≠ p.succAbove anchor :=
      fun h => hi ((Fin.succAboveOrderEmb p).injective h ▸ hfree)
    have hnew : p.succAbove i ∉ range G.freeNode := by
      intro h
      have hold := ((convertedSignature_free _ _ hf _ hlead _).mp h).1
      exact hi ((insertedSignature_free_old F p i).mp hold)
    have h := hx (p.succAbove i) hnew
    have hsum : (∑ j, G.coefficient (p.succAbove i) j * x (Fin.natAdd n j)) =
        ∑ j, F.coefficient i j * x (Fin.natAdd n (p.succAbove j)) := by
      rw [Fin.sum_univ_succAbove _ p]
      simp only [G, convertedSignature_coefficient, Function.update_of_ne hne,
        insertedSignature_coefficient, insertedCoefficient, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, zero_mul, zero_add]
    change Real.log (x (Fin.natAdd n (p.succAbove i))) =
      (∑ j, G.coefficient (p.succAbove i) j * x (Fin.natAdd n j)) +
        insertedLogBackground B p (fun j => x (Fin.castAdd (m + 1) j)) (p.succAbove i) at h
    rw [hsum, insertedLogBackground_old] at h
    exact h
  · intro x hx y hy hxy
    have ht : ∀ i : Fin n, x (Fin.castAdd (m + 1) i) = y (Fin.castAdd (m + 1) i) := by
      intro i
      simpa only [Fin.append_left] using congrFun hxy (Fin.castAdd m i)
    have hz : ∀ i : Fin m, x (Fin.natAdd n (p.succAbove i)) =
        y (Fin.natAdd n (p.succAbove i)) := by
      intro i
      simpa only [Fin.append_right] using congrFun hxy (Fin.natAdd n i)
    have htvec : (fun i => x (Fin.castAdd (m + 1) i)) =
        (fun i => y (Fin.castAdd (m + 1) i)) := funext ht
    have hxrow := hx (p.succAbove anchor) hanchor
    have hyrow := hy (p.succAbove anchor) hanchor
    simp only [G, convertedSignature_coefficient, Function.update_self,
      insertedLogBackground_old] at hxrow hyrow
    rw [Fin.sum_univ_succAbove _ p] at hxrow hyrow
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxrow hyrow
    simp_rw [hz] at hxrow
    rw [htvec] at hxrow
    have hnew : x (Fin.natAdd n p) = y (Fin.natAdd n p) := by
      apply mul_left_cancel₀ hμ
      linarith
    ext i
    refine Fin.addCases (fun j => ht j) (fun j => ?_) i
    cases j using Fin.succAboveCases p with
    | x => exact hnew
    | p j => exact hz j

/-- The actual unbounded insertion has the faithful projection of its
converted logarithmic graph. Source: 02-flags.tex:120–133. -/
theorem unboundedLogInsertion_faithful {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k)
    (E : ScalarExpansion A.sequence.scale (fun q => Real.log (A.sequence.scale q (F.freeNode selected))))
    (hp : ∀ q, 0 < E.residual q) (hd : Tendsto E.residual atTop atTop)
    (cut : ℕ) (hcut : cut ≤ m)
    (hbefore : ∀ i : Fin m, i.val < cut → Tendsto
      (fun q => E.residual q / A.sequence.scale (E.subsequence q) i) atTop (𝓝 0))
    (hafter : ∀ i : Fin m, cut ≤ i.val → Tendsto
      (fun q => A.sequence.scale (E.subsequence q) i / E.residual q) atTop (𝓝 0))
    (B : Space n →L[ℝ] Space m) :
    FaithfulLinearLogExtension
      (unboundedLogInsertion A selected E hp hd cut hcut hbefore hafter).retaining B
      (insertedLogBackground B ⟨cut, Nat.lt_succ_of_le hcut⟩) := by
  classical
  let I := unboundedLogInsertion A selected E hp hd cut hcut hbefore hafter
  let p : Fin (m + 1) := ⟨cut, Nat.lt_succ_of_le hcut⟩
  let anchor := F.freeNode selected
  have hfree : anchor ∈ range F.freeNode := ⟨selected, rfl⟩
  let A0 := restrictFlag A E.subsequence E.strictMono
  let A1 := insertFreeFlag A0 E.residual p hp hd hbefore hafter
  let c : Space (m + 1) := p.insertNth E.multiplier E.coefficient
  have hsum : ∀ q, (∑ i, c i * A1.sequence.scale q i) =
      E.multiplier * E.residual q + ∑ i, E.coefficient i * A.sequence.scale (E.subsequence q) i := by
    intro q
    rw [Fin.sum_univ_succAbove _ p]
    simp only [c, A1, insertFreeFlag, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      A0, restrictFlag, Function.comp_def]
  have heq : ∀ q, Real.log (A1.sequence.scale q (p.succAbove anchor)) =
      (∑ i, c i * A1.sequence.scale q i) + 0 := by
    intro q
    rw [hsum]
    simpa only [A1, insertFreeFlag, Fin.insertNth_apply_succAbove, A0, restrictFlag,
      Function.comp_def, anchor, add_zero, zero_add, add_comm] using E.exact_value q
  have hlead := log_relation_leading (orderedOfFlag A1.sequence) (p.succAbove anchor)
    c (fun _ => 0) 0 tendsto_const_nhds heq
  let projection : Space (n + (m + 1)) → Space (n + m) := fun x =>
    Fin.append (fun i => x (Fin.castAdd (m + 1) i))
      (fun i => x (Fin.natAdd n (p.succAbove i)))
  have hprojection : ∀ x : Space (n + (m + 1)), retainedCoordinateProjection I.retaining x = projection x :=
    fun x => retainedCoordinateProjection_apply I.retaining x
  have hg : MapsTo projection (LinearFlagGraph I.signature (insertedLogBackground B p))
      (LinearFlagGraph F B) ∧ InjOn projection (LinearFlagGraph I.signature (insertedLogBackground B p)) :=
    unboundedLogProjection_graph F B p anchor hfree E.multiplier E.multiplier_ne_zero E.coefficient hlead
  constructor
  · intro x hx
    exact (hprojection x).symm ▸ hg.1 hx
  · intro x hx y hy hxy
    exact hg.2 hx hy ((hprojection x).symm.trans (hxy.trans (hprojection y)))

end Hilbert16.RawPackets

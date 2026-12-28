import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.LogRelations
import Hilbert16.Separation.Flags
/-!
# Inserting one free scale

A new free residual may be inserted at any ordered cut. Old dependent
coefficient rows acquire a zero column, and old analytic backgrounds are
pulled back through the projection forgetting the new scale.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The new node and all embedded old free nodes. -/
def insertedFreeSet {m k : ℕ} (F : FlagSignature m k) (p : Fin (m + 1)) :
    Finset (Fin (m + 1)) := by
  classical
  exact insert p ((Finset.univ.filter (fun i => i ∈ Set.range F.freeNode)).image p.succAbove)

@[simp] theorem insertedFreeSet_new {m k : ℕ} (F : FlagSignature m k) (p : Fin (m + 1)) :
    p ∈ insertedFreeSet F p := by
  classical
  simp [insertedFreeSet]

@[simp] theorem insertedFreeSet_old {m k : ℕ} (F : FlagSignature m k) (p : Fin (m + 1))
    (i : Fin m) : p.succAbove i ∈ insertedFreeSet F p ↔ i ∈ Set.range F.freeNode := by
  classical
  simp [insertedFreeSet, Fin.succAbove_ne, Fin.succAbove_right_inj]

/-- Lift the old matrix, adjoining a zero row and a zero column. -/
def insertedCoefficient {m k : ℕ} (F : FlagSignature m k) (p : Fin (m + 1)) :
    Fin (m + 1) → Fin (m + 1) → ℝ :=
  Fin.insertNth (α := fun _ => Space (m + 1)) p 0
    (fun i => Fin.insertNth (α := fun _ => ℝ) p 0 (F.coefficient i))

/-- The old flag signature with one additional independent free node. -/
def insertedSignature {m k : ℕ} (F : FlagSignature m k) (p : Fin (m + 1)) :
    FlagSignature (m + 1) (insertedFreeSet F p).card := by
  classical
  apply signatureOfFreeSet (insertedFreeSet F p) (insertedCoefficient F p)
  · intro i j hij
    cases i using Fin.succAboveCases p with
    | x => simp [insertedCoefficient]
    | p i =>
      cases j using Fin.succAboveCases p with
      | x => simp [insertedCoefficient]
      | p j =>
        simpa only [insertedCoefficient, Fin.insertNth_apply_succAbove] using
          F.triangular i j ((Fin.succAboveOrderEmb p).le_iff_le.mp hij)
  · intro i hi
    cases i using Fin.succAboveCases p with
    | x => exact (hi (insertedFreeSet_new F p)).elim
    | p i =>
      have hnot : i ∉ Set.range F.freeNode := fun h => hi ((insertedFreeSet_old F p i).mpr h)
      obtain ⟨j, hij, hj, hbefore⟩ := F.leading i hnot
      refine ⟨p.succAbove j, (Fin.strictMono_succAbove p) hij, ?_, ?_⟩
      · simpa only [insertedCoefficient, Fin.insertNth_apply_succAbove] using hj
      · intro l hl
        cases l using Fin.succAboveCases p with
        | x => simp [insertedCoefficient]
        | p l =>
          simpa only [insertedCoefficient, Fin.insertNth_apply_succAbove] using
            hbefore l ((Fin.succAboveOrderEmb p).lt_iff_lt.mp hl)

@[simp] theorem insertedSignature_coefficient {m k : ℕ} (F : FlagSignature m k)
    (p : Fin (m + 1)) : (insertedSignature F p).coefficient = insertedCoefficient F p := rfl

@[simp] theorem insertedSignature_free_new {m k : ℕ} (F : FlagSignature m k)
    (p : Fin (m + 1)) : p ∈ Set.range (insertedSignature F p).freeNode := by
  change p ∈ Set.range ((insertedFreeSet F p).orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  exact insertedFreeSet_new F p

@[simp] theorem insertedSignature_free_old {m k : ℕ} (F : FlagSignature m k)
    (p : Fin (m + 1)) (i : Fin m) :
    p.succAbove i ∈ Set.range (insertedSignature F p).freeNode ↔ i ∈ Set.range F.freeNode := by
  change p.succAbove i ∈ Set.range ((insertedFreeSet F p).orderEmbOfFin rfl) ↔ _
  rw [Finset.range_orderEmbOfFin]
  exact insertedFreeSet_old F p i

/-- Insert an independent residual while retaining all old dependent
relations and their exact analytic expressions. -/
def insertFreeFlag {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
    (R : ℕ → ℝ) (p : Fin (m + 1))
    (hp : ∀ q, 0 < R q) (hd : Tendsto R atTop atTop)
    (hbefore : ∀ i : Fin m, i.val < p.val →
      Tendsto (fun q => R q / A.sequence.scale q i) atTop (𝓝 0))
    (hafter : ∀ i : Fin m, p.val ≤ i.val →
      Tendsto (fun q => A.sequence.scale q i / R q) atTop (𝓝 0)) :
    OrdinaryFlag (insertedSignature F p) n := by
  let S := insertOrderedScale (orderedOfFlag A.sequence) R p hp hd hbefore hafter
  let P := coordinatePullback (id : Fin n → Fin n) p.succAbove
  refine {
    sequence := {
      scale := fun q => p.insertNth (R q) (A.sequence.scale q)
      positive := fun q i => S.positive i q
      diverges := S.divergent
      hierarchy := S.separated
      background := fun q => p.insertNth 0 (A.sequence.background q)
      backgroundLimit := p.insertNth 0 A.sequence.backgroundLimit
      background_converges := ?_
      exact_dependency := ?_ }
    ordinary := A.ordinary
    ordinaryLimit := A.ordinaryLimit
    ordinary_converges := A.ordinary_converges
    chart := P ⁻¹' A.chart
    chart_open := A.chart_open.preimage P.continuous
    selected_inside := ?_
    backgroundValue := p.insertNth (fun _ => 0) (fun i => A.backgroundValue i ∘ P)
    background_analytic := ?_
    background_identity := ?_ }
  · apply tendsto_pi_nhds.mpr
    intro i
    refine Fin.succAboveCases p ?_ (fun j => ?_) i
    · simpa only [Fin.insertNth_apply_same] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · simpa only [Fin.insertNth_apply_succAbove] using
        (tendsto_pi_nhds.mp A.sequence.background_converges) j
  · intro q i hi
    cases i using Fin.succAboveCases p with
    | x => exact (hi (insertedSignature_free_new F p)).elim
    | p i =>
      have hold : i ∉ Set.range F.freeNode := fun h => hi ((insertedSignature_free_old F p i).mpr h)
      rw [Fin.sum_univ_succAbove _ p]
      simpa only [insertedSignature_coefficient, insertedCoefficient, Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_same, zero_mul, zero_add] using A.sequence.exact_dependency q i hold
  · intro q
    change P (Fin.append (A.ordinary q) (p.insertNth (R q) (A.sequence.scale q))) ∈ A.chart
    simpa only [P, coordinatePullback_append, Function.comp_def, id_eq,
      Fin.insertNth_apply_succAbove] using A.selected_inside q
  · intro i
    refine Fin.succAboveCases p ?_ (fun j => ?_) i
    · simpa only [Fin.insertNth_apply_same] using
        (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : Space (n + (m + 1)) => (0 : ℝ)) _)
    · intro x hx
      simpa only [Fin.insertNth_apply_succAbove] using
        (A.background_analytic j (P x) hx).comp (P.analyticAt x)
  · intro q i hi
    cases i using Fin.succAboveCases p with
    | x => exact (hi (insertedSignature_free_new F p)).elim
    | p i =>
      have hold : i ∉ Set.range F.freeNode := fun h => hi ((insertedSignature_free_old F p i).mpr h)
      simpa only [Fin.insertNth_apply_succAbove, Function.comp_def, P,
        coordinatePullback_append, Fin.insertNth_apply_succAbove, id_eq] using
          A.background_identity q i hold

end Hilbert16.FlagSequences

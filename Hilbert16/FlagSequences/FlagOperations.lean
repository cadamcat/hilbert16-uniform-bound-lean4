import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.LogRelations
import Hilbert16.Separation.Flags
/-!
# Exact coordinate operations on ordinary flags

Subsequence selection, bounded coordinate insertion, and insertion of a free
scale preserve all retained scale values and analytic background expressions.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Retain an exact subsequence of an ordinary flag. -/
def restrictFlag {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : OrdinaryFlag F n where
  sequence := {
    scale := A.sequence.scale ∘ φ
    positive := fun q i => A.sequence.positive (φ q) i
    diverges := fun i => (A.sequence.diverges i).comp hφ.tendsto_atTop
    hierarchy := fun i j hij => (A.sequence.hierarchy i j hij).comp hφ.tendsto_atTop
    background := A.sequence.background ∘ φ
    backgroundLimit := A.sequence.backgroundLimit
    background_converges := A.sequence.background_converges.comp hφ.tendsto_atTop
    exact_dependency := fun q i hi => A.sequence.exact_dependency (φ q) i hi }
  ordinary := A.ordinary ∘ φ
  ordinaryLimit := A.ordinaryLimit
  ordinary_converges := A.ordinary_converges.comp hφ.tendsto_atTop
  chart := A.chart
  chart_open := A.chart_open
  selected_inside := fun q => A.selected_inside (φ q)
  backgroundValue := A.backgroundValue
  background_analytic := A.background_analytic
  background_identity := fun q i hi => A.background_identity (φ q) i hi

/-- The ordered-family view of a selected flag. -/
def orderedOfFlag {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F) :
    Hilbert16.Separation.OrderedScaleFamily (atTop : Filter ℕ) m where
  value := fun i q => A.scale q i
  positive := fun i q => A.positive q i
  divergent := A.diverges
  separated := A.hierarchy

/-- Pull back retained coordinates through fixed finite coordinate maps. -/
def coordinatePullback {n m N M : ℕ} (ordinary : Fin n → Fin N) (scale : Fin m → Fin M) :
    Space (N + M) →L[ℝ] Space (n + m) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => Fin.append (fun i => x (Fin.castAdd M (ordinary i)))
      (fun i => x (Fin.natAdd N (scale i)))
    map_add' := by
      intro x y
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    map_smul' := by
      intro c x
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp }

@[simp] theorem coordinatePullback_append {n m N M : ℕ}
    (ordinary : Fin n → Fin N) (scale : Fin m → Fin M)
    (t : Space N) (z : Space M) :
    coordinatePullback ordinary scale (Fin.append t z) =
      Fin.append (t ∘ ordinary) (z ∘ scale) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [coordinatePullback]

/-- Insert one convergent ordinary coordinate and pull back every old
analytic background along the projection forgetting it. -/
def addOrdinary {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
    (b : ℕ → ℝ) (L : ℝ) (hb : Tendsto b atTop (𝓝 L)) : OrdinaryFlag F (n + 1) := by
  let P := coordinatePullback (fun i : Fin n => i.castSucc) (id : Fin m → Fin m)
  refine {
    sequence := A.sequence
    ordinary := fun q => Fin.snoc (A.ordinary q) (b q)
    ordinaryLimit := Fin.snoc A.ordinaryLimit L
    ordinary_converges := ?_
    chart := P ⁻¹' A.chart
    chart_open := A.chart_open.preimage P.continuous
    selected_inside := ?_
    backgroundValue := fun i => A.backgroundValue i ∘ P
    background_analytic := ?_
    background_identity := ?_ }
  · apply tendsto_pi_nhds.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hb
    · simpa only [Fin.snoc_castSucc] using (tendsto_pi_nhds.mp A.ordinary_converges) j
  · intro q
    change P (Fin.append (Fin.snoc (A.ordinary q) (b q)) (A.sequence.scale q)) ∈ A.chart
    simpa only [P, coordinatePullback_append, Function.comp_def, Fin.snoc_castSucc, id_eq] using
      A.selected_inside q
  · intro i x hx
    exact (A.background_analytic i (P x) hx).comp (P.analyticAt x)
  · intro q i hi
    simpa only [Function.comp_def, P, coordinatePullback_append, Fin.snoc_castSucc, id_eq] using
      A.background_identity q i hi

/-- Insert a positive divergent residual at a cut in the ordered scale family. -/
def insertOrderedScale {m : ℕ}
    (S : Hilbert16.Separation.OrderedScaleFamily (atTop : Filter ℕ) m)
    (R : ℕ → ℝ) (p : Fin (m + 1))
    (hp : ∀ q, 0 < R q) (hd : Tendsto R atTop atTop)
    (hbefore : ∀ i : Fin m, i.val < p.val →
      Tendsto (fun q => R q / S.value i q) atTop (𝓝 0))
    (hafter : ∀ i : Fin m, p.val ≤ i.val →
      Tendsto (fun q => S.value i q / R q) atTop (𝓝 0)) :
    Hilbert16.Separation.OrderedScaleFamily (atTop : Filter ℕ) (m + 1) where
  value := fun i q => Fin.insertNth (α := fun _ => ℝ) p (R q) (fun j => S.value j q) i
  positive := by
    intro i q
    refine Fin.succAboveCases p ?_ (fun j => ?_) i
    · simpa using hp q
    · simpa using S.positive j q
  divergent := by
    intro i
    refine Fin.succAboveCases p ?_ (fun j => ?_) i
    · simpa using hd
    · simpa using S.divergent j
  separated := by
    intro i j hij
    cases i using Fin.succAboveCases p with
    | x =>
      cases j using Fin.succAboveCases p with
      | x => exact (lt_irrefl _ hij).elim
      | p j =>
        simpa using hafter j ((Fin.lt_succAbove_iff_le_castSucc p j).mp hij)
    | p i =>
      cases j using Fin.succAboveCases p with
      | x =>
        simpa using hbefore i ((Fin.succAbove_lt_iff_castSucc_lt p i).mp hij)
      | p j =>
        simpa using S.separated i j ((Fin.succAboveOrderEmb p).lt_iff_lt.mp hij)

end Hilbert16.FlagSequences

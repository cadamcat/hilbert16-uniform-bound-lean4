import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.LogRelations
/-!
# Converting a free scale into a dependent scale

An exact triangular logarithmic relation replaces one free node while
preserving every other free node and every old dependent relation.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The old free nodes other than the node being converted. -/
def convertedFreeSet {m k : ℕ} (F : FlagSignature m k) (anchor : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => i ∈ Set.range F.freeNode ∧ i ≠ anchor)

/-- Replace precisely one free row by its new triangular relation. -/
def convertedSignature {m k : ℕ} (F : FlagSignature m k) (anchor : Fin m)
    (hfree : anchor ∈ Set.range F.freeNode) (c : Space m)
    (hlead : ∃ j, anchor < j ∧ 0 < c j ∧ ∀ l, l < j → c l = 0) :
    FlagSignature m (convertedFreeSet F anchor).card := by
  classical
  apply signatureOfFreeSet (convertedFreeSet F anchor) (Function.update F.coefficient anchor c)
  · intro i j hji
    by_cases hi : i = anchor
    · subst i
      obtain ⟨first, hfirst, _, hbefore⟩ := hlead
      simpa only [Function.update_self] using hbefore j (hji.trans_lt hfirst)
    · simpa only [Function.update_of_ne hi] using F.triangular i j hji
  · intro i hi
    by_cases hia : i = anchor
    · subst i
      simpa only [Function.update_self] using hlead
    · have hnotfree : i ∉ Set.range F.freeNode := by
        intro hf
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hf, hia⟩)
      simpa only [Function.update_of_ne hia] using F.leading i hnotfree

@[simp] theorem convertedSignature_coefficient {m k : ℕ} (F : FlagSignature m k)
    (anchor : Fin m) (hfree : anchor ∈ Set.range F.freeNode) (c : Space m) (hlead) :
    (convertedSignature F anchor hfree c hlead).coefficient = Function.update F.coefficient anchor c := rfl

@[simp] theorem convertedSignature_free {m k : ℕ} (F : FlagSignature m k)
    (anchor : Fin m) (hfree : anchor ∈ Set.range F.freeNode) (c : Space m) (hlead)
    (i : Fin m) : i ∈ Set.range (convertedSignature F anchor hfree c hlead).freeNode ↔
      i ∈ Set.range F.freeNode ∧ i ≠ anchor := by
  classical
  change i ∈ Set.range ((convertedFreeSet F anchor).orderEmbOfFin rfl) ↔ _
  rw [Finset.range_orderEmbOfFin]
  simp only [Finset.mem_coe, convertedFreeSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Install the exact relation and its analytic background in an ordinary
flag. All scale values and ordinary coordinates stay fixed. -/
def convertFreeFlag {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
    (anchor : Fin m) (hfree : anchor ∈ Set.range F.freeNode) (c : Space m)
    (hlead : ∃ j, anchor < j ∧ 0 < c j ∧ ∀ l, l < j → c l = 0)
    (b : Space (n + m) → ℝ) (L : ℝ) (hb : AnalyticOnNhd ℝ b A.chart)
    (hconv : Tendsto (fun q => b (Fin.append (A.ordinary q) (A.sequence.scale q))) atTop (𝓝 L))
    (heq : ∀ q, Real.log (A.sequence.scale q anchor) =
      (∑ i, c i * A.sequence.scale q i) + b (Fin.append (A.ordinary q) (A.sequence.scale q))) :
    OrdinaryFlag (convertedSignature F anchor hfree c hlead) n := by
  classical
  refine {
    sequence := {
      scale := A.sequence.scale
      positive := A.sequence.positive
      diverges := A.sequence.diverges
      hierarchy := A.sequence.hierarchy
      background := fun q => Function.update (A.sequence.background q) anchor
        (b (Fin.append (A.ordinary q) (A.sequence.scale q)))
      backgroundLimit := Function.update A.sequence.backgroundLimit anchor L
      background_converges := ?_
      exact_dependency := ?_ }
    ordinary := A.ordinary
    ordinaryLimit := A.ordinaryLimit
    ordinary_converges := A.ordinary_converges
    chart := A.chart
    chart_open := A.chart_open
    selected_inside := A.selected_inside
    backgroundValue := Function.update A.backgroundValue anchor b
    background_analytic := ?_
    background_identity := ?_ }
  · apply tendsto_pi_nhds.mpr
    intro i
    by_cases hi : i = anchor
    · subst i
      simpa only [Function.update_self] using hconv
    · simpa only [Function.update_of_ne hi] using
        (tendsto_pi_nhds.mp A.sequence.background_converges) i
  · intro q i hi
    by_cases hia : i = anchor
    · subst i
      simpa only [convertedSignature_coefficient, Function.update_self] using heq q
    · have hnotfree : i ∉ Set.range F.freeNode := by
        intro hf
        exact hi ((convertedSignature_free F anchor hfree c hlead i).mpr ⟨hf, hia⟩)
      simpa only [convertedSignature_coefficient, Function.update_of_ne hia] using
        A.sequence.exact_dependency q i hnotfree
  · intro i
    by_cases hi : i = anchor
    · subst i; simpa only [Function.update_self] using hb
    · simpa only [Function.update_of_ne hi] using A.background_analytic i
  · intro q i hi
    by_cases hia : i = anchor
    · subst i; simp
    · have hnotfree : i ∉ Set.range F.freeNode := by
        intro hf
        exact hi ((convertedSignature_free F anchor hfree c hlead i).mpr ⟨hf, hia⟩)
      simpa only [Function.update_of_ne hia] using A.background_identity q i hnotfree

end Hilbert16.FlagSequences

import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.FreeScaleInsertion
/-!
# Removing an analytically recoverable ordinary coordinate

Substitution of an analytic recovery formula retains the actual scales and
pulls every old background expression back to the smaller ordinary chart.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Reconstruct one ordinary coordinate without changing any scale variable.
Source: 02-flags.tex:101–105,159–188. -/
def ordinaryReconstruction {n m : ℕ} (coordinate : Fin (n + 1))
    (recovery : Space (n + m) → ℝ) (x : Space (n + m)) : Space ((n + 1) + m) :=
  Fin.append (coordinate.insertNth (recovery x) (fun i => x (Fin.castAdd m i)))
    (fun i => x (Fin.natAdd n i))

/-- Analytic recovery gives an analytic reconstruction of the full chart. -/
theorem ordinaryReconstruction_analytic {n m : ℕ} (coordinate : Fin (n + 1))
    (recovery : Space (n + m) → ℝ)
    (h : ∀ x, AnalyticAt ℝ recovery x) (x : Space (n + m)) :
    AnalyticAt ℝ (ordinaryReconstruction coordinate recovery) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · cases j using Fin.succAboveCases coordinate with
    | x => simpa only [ordinaryReconstruction, Fin.append_left, Fin.insertNth_apply_same] using h x
    | p j =>
      simp only [ordinaryReconstruction, Fin.append_left, Fin.insertNth_apply_succAbove]
      exact (ContinuousLinearMap.proj (Fin.castAdd m j) : Space (n + m) →L[ℝ] ℝ).analyticAt x
  · simp only [ordinaryReconstruction, Fin.append_right]
    exact (ContinuousLinearMap.proj (Fin.natAdd n j) : Space (n + m) →L[ℝ] ℝ).analyticAt x

/-- Reconstruction recovers the original tuple when the missing coordinate
satisfies its actual recovery identity. -/
theorem ordinaryReconstruction_exact {n m : ℕ} (coordinate : Fin (n + 1))
    (recovery : Space (n + m) → ℝ) (t : Space (n + 1)) (z : Space m)
    (h : recovery (Fin.append (t ∘ coordinate.succAbove) z) = t coordinate) :
    ordinaryReconstruction coordinate recovery (Fin.append (t ∘ coordinate.succAbove) z) =
      Fin.append t z := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · cases j using Fin.succAboveCases coordinate with
    | x => simpa only [ordinaryReconstruction, Fin.append_left, Fin.insertNth_apply_same] using h
    | p j => simp only [ordinaryReconstruction, Fin.append_left, Fin.insertNth_apply_succAbove,
        Function.comp_apply]
  · simp only [ordinaryReconstruction, Fin.append_right]

/-- Delete a recovered ordinary coordinate and analytically substitute its
formula into all old background expressions. Source: 02-flags.tex:159–188. -/
def removeOrdinary {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F (n + 1))
    (coordinate : Fin (n + 1)) (recovery : Space (n + m) → ℝ)
    (hanalytic : ∀ x, AnalyticAt ℝ recovery x)
    (hexact : ∀ q, recovery
      (Fin.append (A.ordinary q ∘ coordinate.succAbove) (A.sequence.scale q)) =
        A.ordinary q coordinate) : OrdinaryFlag F n := by
  let P := ordinaryReconstruction coordinate recovery
  have hP : ∀ x, AnalyticAt ℝ P x := ordinaryReconstruction_analytic coordinate recovery hanalytic
  have heq : ∀ q, P (Fin.append (A.ordinary q ∘ coordinate.succAbove) (A.sequence.scale q)) =
      Fin.append (A.ordinary q) (A.sequence.scale q) := fun q =>
        ordinaryReconstruction_exact coordinate recovery _ _ (hexact q)
  refine {
    sequence := A.sequence
    ordinary := fun q => A.ordinary q ∘ coordinate.succAbove
    ordinaryLimit := A.ordinaryLimit ∘ coordinate.succAbove
    ordinary_converges := ?_
    chart := P ⁻¹' A.chart
    chart_open := A.chart_open.preimage (continuous_iff_continuousAt.mpr fun x => (hP x).continuousAt)
    selected_inside := ?_
    backgroundValue := fun i => A.backgroundValue i ∘ P
    background_analytic := fun i x hx => (A.background_analytic i (P x) hx).comp (hP x)
    background_identity := ?_ }
  · exact tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp A.ordinary_converges) _
  · intro q
    change P _ ∈ A.chart
    rw [heq]
    exact A.selected_inside q
  · intro q i hi
    change A.sequence.background q i = A.backgroundValue i (P _)
    rw [heq]
    exact A.background_identity q i hi

@[simp] theorem removeOrdinary_scale {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F (n + 1)) (coordinate : Fin (n + 1))
    (recovery : Space (n + m) → ℝ) (hanalytic : ∀ x, AnalyticAt ℝ recovery x)
    (hexact : ∀ q, recovery
      (Fin.append (A.ordinary q ∘ coordinate.succAbove) (A.sequence.scale q)) =
        A.ordinary q coordinate) :
    (removeOrdinary A coordinate recovery hanalytic hexact).sequence = A.sequence := rfl

@[simp] theorem removeOrdinary_values {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F (n + 1)) (coordinate : Fin (n + 1))
    (recovery : Space (n + m) → ℝ) (hanalytic : ∀ x, AnalyticAt ℝ recovery x)
    (hexact : ∀ q, recovery
      (Fin.append (A.ordinary q ∘ coordinate.succAbove) (A.sequence.scale q)) =
        A.ordinary q coordinate) (q : ℕ) (i : Fin n) :
    (removeOrdinary A coordinate recovery hanalytic hexact).ordinary q i =
      A.ordinary q (coordinate.succAbove i) := rfl

/-- The remaining slots enumerate exactly the old slots other than the
consumed coordinate. -/
def otherOrdinaryEquiv {n : ℕ} (coordinate : Fin (n + 1)) :
    {i : Fin (n + 1) // i ≠ coordinate} ≃ Fin n :=
  (Equiv.ofBijective
    (fun a : Fin n => (⟨coordinate.succAbove a, Fin.succAbove_ne _ _⟩ :
      {i : Fin (n + 1) // i ≠ coordinate})) (by
      constructor
      · intro a b h
        exact Fin.succAbove_right_injective (congrArg Subtype.val h)
      · rintro ⟨i, hi⟩
        cases i using Fin.succAboveCases coordinate with
        | x => exact (hi rfl).elim
        | p j => exact ⟨j, rfl⟩)).symm

@[simp] theorem otherOrdinaryEquiv_values {n : ℕ} (coordinate : Fin (n + 1))
    (i : {i : Fin (n + 1) // i ≠ coordinate}) :
    coordinate.succAbove (otherOrdinaryEquiv coordinate i) = i.val :=
  congrArg Subtype.val ((otherOrdinaryEquiv coordinate).symm_apply_apply i)

#print axioms ordinaryReconstruction_analytic
#print axioms ordinaryReconstruction_exact
#print axioms removeOrdinary
#print axioms otherOrdinaryEquiv

end Hilbert16.FlagSequences

import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-!
# Removing an analytically recoverable ordinary coordinate

Substitution of an analytic recovery formula retains the actual scales and
pulls every old background expression back to the smaller ordinary chart.
-/

noncomputable section

namespace Hilbert16.PackageProofs.OrdinaryPromotion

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


end Hilbert16.PackageProofs.OrdinaryPromotion

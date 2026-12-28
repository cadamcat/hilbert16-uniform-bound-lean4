import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.FlagInsertion
/-!
# Sums over inserted coefficient vectors
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

/- Proof sketch. Let `c' = exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c))`. By `R.exponent_coordinates`, `c' (R.oldNode j) = c j`, and by `R.exponent_zero_elsewhere`, `c' j' = 0` off `range R.oldNode`. Split `Finset.univ` into `Finset.univ.map R.oldNode.toEmbedding` and its complement (`Finset.sum_subset` with `hφ`), then `Finset.sum_map`. -/
/-- A sum over the new nodes weighted by an inserted coefficient vector is the sum over the old nodes at their new positions. -/
theorem sum_retest_reindex (R : RetestCoordinates D D') {X : Type*} [AddCommMonoid X]
    (φ : ℝ → X → X) (hφ : ∀ x, φ 0 x = 0) (c : Space m) (G : Fin m' → X) :
    ∑ j', φ (exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c)) j') (G j') =
      ∑ j, φ (c j) (G (R.oldNode j)) := by
  classical
  let c' : Space m' := exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c))
  let image : Finset (Fin m') := Finset.univ.image (R.oldNode : Fin m → Fin m')
  have hzero : ∀ j' ∈ Finset.univ, j' ∉ image → φ (c' j') (G j') = 0 := by
    intro j' _ hj'
    have hout : j' ∉ Set.range R.oldNode := by
      intro hj
      rcases hj with ⟨j, rfl⟩
      exact hj' (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    change φ (exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c)) j')
      (G j') = 0
    rw [R.exponent_zero_elsewhere c j' hout]
    exact hφ (G j')
  have hsum :
      (∑ j' : Fin m', φ (c' j') (G j')) =
        ∑ j' ∈ image, φ (c' j') (G j') := by
    symm
    exact Finset.sum_subset (Finset.subset_univ image) hzero
  rw [hsum]
  have hinj : Set.InjOn (R.oldNode : Fin m → Fin m')
      (↑(Finset.univ : Finset (Fin m))) :=
    fun a _ b _ h => R.oldNode.injective h
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl ?_
  intro j _
  change φ (exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c))
    (R.oldNode j)) (G (R.oldNode j)) = φ (c j) (G (R.oldNode j))
  rw [R.exponent_coordinates c j]

end Hilbert16.OneRateLayers

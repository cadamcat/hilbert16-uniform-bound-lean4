import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PhysicalNumeratorCuts
/-! # Finite subdivision by a fixed leading numerator index -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}

def PhysicalNumeratorFamily.restrict {P : ScalarIdentityPiece A}
    (c : PhysicalNumeratorFamily P N) (Q : ScalarIdentityPiece A) (hsub : Q.region ⊆ P.region) :
    PhysicalNumeratorFamily Q N where
  coefficient := c.coefficient
  definable l := globallySubanalyticOn_mono (c.definable l) Q.region_definable hsub
  continuous l p := (c.continuous l p).mono (fun _ hx => hsub hx)

/-- Strict dominance gives a full finite cover, so every old frontier is
retained by the physical subdivision. Source: 09-subdivision.tex:213–254. -/
@[irreducible] def dominantNumeratorSubdivision (P : ScalarIdentityPiece A)
    (c : PhysicalNumeratorFamily P N) (δ : ℝ)
    (hcover : ∀ x ∈ P.region, ∃ r, 0 < c.weight r x ∧
      ∀ l, l ≠ r → c.weight l x / c.weight r x < δ) : ScalarPieceSubdivision P where
  count := N + 1
  piece := dominantNumeratorPiece P c δ
  subset _ _ hx := hx.1
  dense p z hz := by
    obtain ⟨r, hr, hl⟩ := hcover (Fin.append p (planeCoordinates z)) hz
    apply mem_iUnion.mpr
    refine ⟨r, subset_closure ?_⟩
    exact ⟨hz, hr, fun l h => (div_lt_iff₀ hr).mp (hl l h)⟩

theorem dominantNumeratorSubdivision_count (P : ScalarIdentityPiece A)
    (c : PhysicalNumeratorFamily P N) (δ : ℝ)
    (hcover : ∀ x ∈ P.region, ∃ r, 0 < c.weight r x ∧
      ∀ l, l ≠ r → c.weight l x / c.weight r x < δ) :
    (dominantNumeratorSubdivision P c δ hcover).count = N + 1 := by
  unfold dominantNumeratorSubdivision
  rfl

theorem dominantNumeratorSubdivision_piece_cast (P : ScalarIdentityPiece A)
    (c : PhysicalNumeratorFamily P N) (δ : ℝ)
    (hcover : ∀ x ∈ P.region, ∃ r, 0 < c.weight r x ∧
      ∀ l, l ≠ r → c.weight l x / c.weight r x < δ) (r : Fin (N + 1)) :
    (dominantNumeratorSubdivision P c δ hcover).piece
      (Fin.cast (dominantNumeratorSubdivision_count P c δ hcover).symm r) =
        dominantNumeratorPiece P c δ r := by
  unfold dominantNumeratorSubdivision
  rfl

theorem dominantNumeratorSubdivision_piece (P : ScalarIdentityPiece A)
    (c : PhysicalNumeratorFamily P N) (δ : ℝ)
    (hcover : ∀ x ∈ P.region, ∃ r, 0 < c.weight r x ∧
      ∀ l, l ≠ r → c.weight l x / c.weight r x < δ)
    (k : Fin (dominantNumeratorSubdivision P c δ hcover).count) :
    ∃ r, (dominantNumeratorSubdivision P c δ hcover).piece k =
      dominantNumeratorPiece P c δ r := by
  let r := Fin.cast (dominantNumeratorSubdivision_count P c δ hcover) k
  exact ⟨r, by simpa only [r, Fin.cast_cast, Fin.cast_refl, id_eq] using
    dominantNumeratorSubdivision_piece_cast P c δ hcover r⟩

#print axioms dominantNumeratorSubdivision
#print axioms dominantNumeratorSubdivision_piece

end Hilbert16.ScalarSubdivision

import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.Init.PoleInitialForms
import Hilbert16.RegularSubdivision.Init.Tags
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.GlobalPoleCover
import Hilbert16.ScalarSubdivision.GlobalPoleData
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PhysicalCharts
import Hilbert16.ScalarSubdivision.PhysicalPoleRational
import Hilbert16.ScalarSubdivision.PhysicalScalarData
import Hilbert16.ScalarSubdivision.PolePrefactorData
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialFamily
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RationalJetFormulaGoal
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ShiftedDenominators
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
/-! # Global physical covers by initial scalar normal forms -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (DefAnn)

open Set Hilbert16.Blueprint

/-- A prepared clock piece of a signed nearest-pole chart of a piece whose
scalar is an exact quotient of polynomial fibers.
Source: 09-subdivision.tex:148–232. -/
def PreparedBandPiece {d a : ℕ} {A : PolynomialFieldFamily d a} (Q : ScalarIdentityPiece A) :
    Prop :=
  ∃ (P : ScalarIdentityPiece A) (f g : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) (m : ℕ) (earlier : Fin m → Space (a + 1) → ℝ)
    (E : PreparedPoleBand f F j i earlier) (_G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val)),
    (∀ p τ u, P.scalar p (τ, u) =
      (fiberPolynomial f (Fin.snoc p τ)).eval u / (fiberPolynomial g (Fin.snoc p τ)).eval u) ∧
    (∀ x ∈ P.region, (fiberPolynomial g (clockBasePoint P x)).eval (P.coordinate x).2 ≠ 0) ∧
    Q ∈ E.cellPieces (nearestCenterPiece P (regularPoleBandCenters F j) i)

/-- The initial cover with tags fixed before the tolerance: every linear
zero-time annulus has profile exponents in one finite list and lies, in the
same chart, in one of finitely many prepared pole-band pieces.
Source: 09-subdivision.tex:148–340. -/
theorem exists_initial_scalar_cover_tagged
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    {d a : ℕ} (A : PolynomialFieldFamily d a) :
    ∃ (W : Set (ScalarIdentityPiece A)) (L : Set (ℚ × ℚ)), W.Finite ∧ L.Finite ∧
      (∀ Q ∈ W, PreparedBandPiece Q) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ S : ScalarCover A, ∀ j,
        (∀ x ∈ (S.piece j).region,
            (S.piece j).scalar (fun i => x (Fin.castAdd 2 i)) ((S.piece j).coordinate x) = 0) ∨
          (∃ B : UniformBoxForm (S.piece j), B.Certified) ∨
          Hilbert16.RegularSubdivision.TagAnn (S.piece j) ε W L := by
  classical
  let H := (signedPolynomialFactorizations (horizontalClockPolynomial A.first)).some
  let V := (signedPolynomialFactorizations (verticalClockPolynomial A.second)).some
  let fH := clockWeightedPolynomial (horizontalClockPolynomial A.second)
  let fV := clockWeightedPolynomial (verticalClockPolynomial A.first)
  let WH : Set (ScalarIdentityPiece A) := ⋃ (j : OpenPoleBand H.regular)
    (i : Fin (poleBandCenterCount H.regular j) × Bool),
    (nearestCenterBand fH H.regular j i).cellPieces
      (nearestCenterPiece (horizontalPiece A) (regularPoleBandCenters H.regular j) i)
  let WV : Set (ScalarIdentityPiece A) := ⋃ (j : OpenPoleBand V.regular)
    (i : Fin (poleBandCenterCount V.regular j) × Bool),
    (nearestCenterBand fV V.regular j i).cellPieces
      (nearestCenterPiece (verticalPiece A) (regularPoleBandCenters V.regular j) i)
  let LH : Set (ℚ × ℚ) := ⋃ (j : OpenPoleBand H.regular)
    (i : Fin (poleBandCenterCount H.regular j) × Bool),
    (nearestCenterBand fH H.regular j i).linearExponents
  let LV : Set (ℚ × ℚ) := ⋃ (j : OpenPoleBand V.regular)
    (i : Fin (poleBandCenterCount V.regular j) × Bool),
    (nearestCenterBand fV V.regular j i).linearExponents
  refine ⟨WH ∪ WV, LH ∪ LV, ?_, ?_, ?_, fun {ε} hε => ?_⟩
  · exact (Set.finite_iUnion fun j => Set.finite_iUnion fun i =>
      PreparedPoleBand.cellPieces_finite _ _).union
      (Set.finite_iUnion fun j => Set.finite_iUnion fun i => PreparedPoleBand.cellPieces_finite _ _)
  · exact (Set.finite_iUnion fun j => Set.finite_iUnion fun i =>
      PreparedPoleBand.linearExponents_finite _).union
      (Set.finite_iUnion fun j => Set.finite_iUnion fun i => PreparedPoleBand.linearExponents_finite _)
  · intro Q hQ
    rcases hQ with hQ | hQ
    · obtain ⟨j, i, hQ⟩ := Set.mem_iUnion₂.mp hQ
      exact ⟨horizontalPiece A, fH, _, H.regular, j, i, _, _, nearestCenterBand fH H.regular j i,
        H.halfplanes j.val, horizontalPiece_scalar_fibers A, horizontalClock_denominator_at A, hQ⟩
    · obtain ⟨j, i, hQ⟩ := Set.mem_iUnion₂.mp hQ
      exact ⟨verticalPiece A, fV, _, V.regular, j, i, _, _, nearestCenterBand fV V.regular j i,
        V.halfplanes j.val, verticalPiece_scalar_fibers A, verticalClock_denominator_at A, hQ⟩
  let S := physicalPoleCover A H.regular V.regular
  have hchildren (k : Fin S.count) : ∃ D : ScalarPieceSubdivision (S.piece k),
      ∀ l, (∀ x ∈ (D.piece l).region,
        (D.piece l).scalar (fun j => x (Fin.castAdd 2 j)) ((D.piece l).coordinate x) = 0) ∨
        (∃ B : UniformBoxForm (D.piece l), B.Certified) ∨
        Hilbert16.RegularSubdivision.TagAnn (D.piece l) ε (WH ∪ WV) (LH ∪ LV) := by
    rcases physicalPoleCover_piece A H.regular V.regular k with ⟨j, i, heq⟩ | ⟨j, i, heq⟩
    · change ∃ D : ScalarPieceSubdivision ((physicalPoleCover A H.regular V.regular).piece k), _
      rw [heq]
      obtain ⟨D, hD⟩ := nearestCenterPiece_initialForms_init hformula hupper (horizontalPiece A)
        fH (horizontalPiece_scalar_fibers A) (horizontalClock_denominator_at A)
        H.regular j i (H.halfplanes j.val) hε
      refine ⟨D, fun l => ?_⟩
      rcases hD l with hz | hb | ht
      · exact Or.inl hz
      · exact Or.inr (Or.inl hb)
      · refine Or.inr (Or.inr (ht.mono ?_ ?_))
        · exact (Set.subset_iUnion₂ (s := fun (j : OpenPoleBand H.regular)
            (i : Fin (poleBandCenterCount H.regular j) × Bool) =>
            (nearestCenterBand fH H.regular j i).cellPieces
              (nearestCenterPiece (horizontalPiece A) (regularPoleBandCenters H.regular j) i))
            j i).trans Set.subset_union_left
        · exact (Set.subset_iUnion₂ (s := fun (j : OpenPoleBand H.regular)
            (i : Fin (poleBandCenterCount H.regular j) × Bool) =>
            (nearestCenterBand fH H.regular j i).linearExponents) j i).trans Set.subset_union_left
    · change ∃ D : ScalarPieceSubdivision ((physicalPoleCover A H.regular V.regular).piece k), _
      rw [heq]
      obtain ⟨D, hD⟩ := nearestCenterPiece_initialForms_init hformula hupper (verticalPiece A)
        fV (verticalPiece_scalar_fibers A) (verticalClock_denominator_at A)
        V.regular j i (V.halfplanes j.val) hε
      refine ⟨D, fun l => ?_⟩
      rcases hD l with hz | hb | ht
      · exact Or.inl hz
      · exact Or.inr (Or.inl hb)
      · refine Or.inr (Or.inr (ht.mono ?_ ?_))
        · exact (Set.subset_iUnion₂ (s := fun (j : OpenPoleBand V.regular)
            (i : Fin (poleBandCenterCount V.regular j) × Bool) =>
            (nearestCenterBand fV V.regular j i).cellPieces
              (nearestCenterPiece (verticalPiece A) (regularPoleBandCenters V.regular j) i))
            j i).trans Set.subset_union_right
        · exact (Set.subset_iUnion₂ (s := fun (j : OpenPoleBand V.regular)
            (i : Fin (poleBandCenterCount V.regular j) × Bool) =>
            (nearestCenterBand fV V.regular j i).linearExponents) j i).trans Set.subset_union_right
  choose D hD using hchildren
  refine ⟨assembledCover S D, fun k => ?_⟩
  obtain ⟨j, l, heq⟩ := assembledCover_piece S D k
  rw [heq]
  exact hD j l

/-- Global physical covers by initial scalar normal forms whose annuli have
definable data. Source: 09-subdivision.tex:148–340. -/
theorem exists_initial_scalar_cover_init
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    {d a : ℕ} (A : PolynomialFieldFamily d a) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ScalarCover A, ∀ j,
      (∀ x ∈ (S.piece j).region,
          (S.piece j).scalar (fun i => x (Fin.castAdd 2 i)) ((S.piece j).coordinate x) = 0) ∨
        (∃ B : UniformBoxForm (S.piece j), B.Certified) ∨ DefAnn (S.piece j) ε := by
  obtain ⟨W, L, -, -, -, h⟩ := exists_initial_scalar_cover_tagged hformula hupper A
  obtain ⟨S, hS⟩ := h hε
  refine ⟨S, fun j => ?_⟩
  rcases hS j with hz | hb | ht
  · exact Or.inl hz
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr ht.defAnn)

#print axioms exists_initial_scalar_cover_init
#print axioms exists_initial_scalar_cover_tagged

end Hilbert16.ScalarSubdivision

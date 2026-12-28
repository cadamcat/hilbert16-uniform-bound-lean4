import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Atlas.BandCells
import Hilbert16.RegularSubdivision.Atlas.BoxStep
import Hilbert16.RegularSubdivision.Atlas.PoleSplit
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.RegularSubdivision.Init.FarContactSubdivision
import Hilbert16.RegularSubdivision.Init.InitialScalarCover
import Hilbert16.RegularSubdivision.Init.PoleInitialForms
import Hilbert16.RegularSubdivision.Init.Tags
import Hilbert16.RegularSubdivision.TaggedCover
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.GlobalPoleCover
import Hilbert16.ScalarSubdivision.GlobalPoleData
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestCharts
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedRationalBounds
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.PhysicalCharts
import Hilbert16.ScalarSubdivision.PhysicalPoleRational
import Hilbert16.ScalarSubdivision.PhysicalScalarData
import Hilbert16.ScalarSubdivision.PoleBandData
import Hilbert16.ScalarSubdivision.PolePrefactorData
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.PoleSubdivision
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.RationalJetFormula
import Hilbert16.ScalarSubdivision.RationalJetFormulaGoal
import Hilbert16.ScalarSubdivision.RegularClockBands
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.ShiftedDenominators
import Hilbert16.ScalarSubdivision.SignedPoles
import Hilbert16.ScalarSubdivision.StratifiedClockSubdivision
import Hilbert16.ScalarSubdivision.StratifiedPoleBands
import Hilbert16.ScalarSubdivision.StratifiedPreparation
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Tagged regular covers with literal chart atlases

The physical charts have one-chart literal atlases. The prepared pole-band
cells, the initial pieces inside each cell and every step of the box induction
keep literal atlases, so every piece of the tagged regular covers, and every
tagged pole-band piece, has a literal chart atlas.
Source: 09-subdivision.tex:148–595,662–666,746–764.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem horizontalPiece_atlas (A : PolynomialFieldFamily d a) :
    (horizontalPiece A).HasLiteralChartAtlas :=
  ScalarIdentityPiece.HasLiteralChartAtlas.of_physical_linear _ 1 0 2 0 1 0 fun x _ => by
    change horizontalCoordinate x = _
    simp only [horizontalCoordinate, one_mul, zero_mul, add_zero, zero_add]

theorem verticalPiece_atlas (A : PolynomialFieldFamily d a) :
    (verticalPiece A).HasLiteralChartAtlas :=
  ScalarIdentityPiece.HasLiteralChartAtlas.of_physical_linear _ 0 1 2 1 0 0 fun x _ => by
    change verticalCoordinate x = _
    simp only [verticalCoordinate, one_mul, zero_mul, add_zero, zero_add]

variable {g : MvPolynomial (Fin (a + 1 + 1)) ℝ}

/-- Every prepared cell piece of a nearest-pole chart with an atlas has one. -/
theorem nearestCenterBand_cellPieces_atlas (P : ScalarIdentityPiece A)
    (hP : P.HasLiteralChartAtlas) (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool) :
    ∀ Q ∈ (nearestCenterBand f F j i).cellPieces
      (nearestCenterPiece P (regularPoleBandCenters F j) i), Q.HasLiteralChartAtlas := by
  rintro Q ⟨c, rfl⟩
  exact nearestCenterBand_cellPiece_atlas P hP c

/-- `nearestCenterPiece_initialForms_init` with literal chart atlases.
Source: 09-subdivision.tex:148–340,746–764. -/
theorem nearestCenterPiece_initialForms_init_atlas
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    (P : ScalarIdentityPiece A) (hP : P.HasLiteralChartAtlas)
    (f : MvPolynomial (Fin (a + 1 + 1)) ℝ)
    (hR : ∀ p τ u, P.scalar p (τ, u) =
      (fiberPolynomial f (Fin.snoc p τ)).eval u /
        (fiberPolynomial g (Fin.snoc p τ)).eval u)
    (hD : ∀ x ∈ P.region, (fiberPolynomial g (clockBasePoint P x)).eval (P.coordinate x).2 ≠ 0)
    (F : RegularPolynomialFactorizations g) (j : OpenPoleBand F)
    (i : Fin (poleBandCenterCount F j) × Bool)
    (G : FixedPoleHalfplanes (F.base j.val) (F.pole j.val)) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ScalarPieceSubdivision (nearestCenterPiece P (regularPoleBandCenters F j) i),
      ∀ k, (D.piece k).HasLiteralChartAtlas ∧
        ((∀ x ∈ (D.piece k).region,
          (D.piece k).scalar (fun l => x (Fin.castAdd 2 l)) ((D.piece k).coordinate x) = 0) ∨
        (∃ B : UniformBoxForm (D.piece k), B.Certified) ∨
        Hilbert16.RegularSubdivision.TagAnn (D.piece k) ε
          ((nearestCenterBand f F j i).cellPieces (nearestCenterPiece P (regularPoleBandCenters F j) i))
          (nearestCenterBand f F j i).linearExponents) := by
  let E := nearestCenterBand f F j i
  let Q := nearestCenterPiece P (regularPoleBandCenters F j) i
  obtain ⟨hpos, hscalar⟩ := nearestCenterPiece_rational_scalar_data P f g hR hD F j i
  have hden : ∀ x ∈ Q.region,
      (translatedPolynomial (fiberPolynomial g (clockBasePoint Q x))
        ((regularPoleBandCenters F j).center i.1 (clockBasePoint Q x)) (stateSign i.2)).eval
          (Q.coordinate x).2 ≠ 0 := by
    intro x hx
    exact poleBand_translated_denominator_ne P F j i x
      (hD x ((nearestCenterDomain P (regularPoleBandCenters F j) i).subset hx))
  apply (E.subdivision P).exists_refine_property_init (fun Q => Q.HasLiteralChartAtlas ∧
    ((∀ x ∈ Q.region, Q.scalar (fun l => x (Fin.castAdd 2 l)) (Q.coordinate x) = 0) ∨
      (∃ B : UniformBoxForm Q, B.Certified) ∨
        Hilbert16.RegularSubdivision.TagAnn Q ε
          (E.cellPieces (nearestCenterPiece P (regularPoleBandCenters F j) i)) E.linearExponents))
  intro k
  obtain ⟨c, hc⟩ := E.subdivision_piece P k
  rw [hc]
  exact E.prepared_initialForms_init_atlas hformula hupper G Q hpos hscalar hden
    (nearestCenterPiece_displaced_pole_distance_init P F j i) hε c
    (nearestCenterBand_cellPiece_atlas P hP c)

/-- The initial tagged cover with literal chart atlases on every piece and on
every tagged pole-band piece. Source: 09-subdivision.tex:148–340,746–764. -/
theorem exists_initial_scalar_cover_tagged_atlas
    (hformula : RationalJetFormulaStatement) (hupper : NormalizedRationalUpperBoundStatement)
    (A : PolynomialFieldFamily d a) :
    ∃ (W : Set (ScalarIdentityPiece A)) (L : Set (ℚ × ℚ)), W.Finite ∧ L.Finite ∧
      (∀ Q ∈ W, PreparedBandPiece Q ∧ Q.HasLiteralChartAtlas) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ S : ScalarCover A, ∀ j, (S.piece j).HasLiteralChartAtlas ∧
        ((∀ x ∈ (S.piece j).region,
            (S.piece j).scalar (fun i => x (Fin.castAdd 2 i)) ((S.piece j).coordinate x) = 0) ∨
          (∃ B : UniformBoxForm (S.piece j), B.Certified) ∨
          Hilbert16.RegularSubdivision.TagAnn (S.piece j) ε W L) := by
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
      exact ⟨⟨horizontalPiece A, fH, _, H.regular, j, i, _, _, nearestCenterBand fH H.regular j i,
        H.halfplanes j.val, horizontalPiece_scalar_fibers A, horizontalClock_denominator_at A, hQ⟩,
        nearestCenterBand_cellPieces_atlas _ (horizontalPiece_atlas A) fH H.regular j i Q hQ⟩
    · obtain ⟨j, i, hQ⟩ := Set.mem_iUnion₂.mp hQ
      exact ⟨⟨verticalPiece A, fV, _, V.regular, j, i, _, _, nearestCenterBand fV V.regular j i,
        V.halfplanes j.val, verticalPiece_scalar_fibers A, verticalClock_denominator_at A, hQ⟩,
        nearestCenterBand_cellPieces_atlas _ (verticalPiece_atlas A) fV V.regular j i Q hQ⟩
  let S := physicalPoleCover A H.regular V.regular
  have hchildren (k : Fin S.count) : ∃ D : ScalarPieceSubdivision (S.piece k),
      ∀ l, (D.piece l).HasLiteralChartAtlas ∧ ((∀ x ∈ (D.piece l).region,
        (D.piece l).scalar (fun j => x (Fin.castAdd 2 j)) ((D.piece l).coordinate x) = 0) ∨
        (∃ B : UniformBoxForm (D.piece l), B.Certified) ∨
        Hilbert16.RegularSubdivision.TagAnn (D.piece l) ε (WH ∪ WV) (LH ∪ LV)) := by
    rcases physicalPoleCover_piece A H.regular V.regular k with ⟨j, i, heq⟩ | ⟨j, i, heq⟩
    · change ∃ D : ScalarPieceSubdivision ((physicalPoleCover A H.regular V.regular).piece k), _
      rw [heq]
      obtain ⟨D, hD⟩ := nearestCenterPiece_initialForms_init_atlas hformula hupper
        (horizontalPiece A) (horizontalPiece_atlas A)
        fH (horizontalPiece_scalar_fibers A) (horizontalClock_denominator_at A)
        H.regular j i (H.halfplanes j.val) hε
      refine ⟨D, fun l => ?_⟩
      obtain ⟨hat, hDl⟩ := hD l
      refine ⟨hat, ?_⟩
      rcases hDl with hz | hb | ht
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
      obtain ⟨D, hD⟩ := nearestCenterPiece_initialForms_init_atlas hformula hupper
        (verticalPiece A) (verticalPiece_atlas A)
        fV (verticalPiece_scalar_fibers A) (verticalClock_denominator_at A)
        V.regular j i (V.halfplanes j.val) hε
      refine ⟨D, fun l => ?_⟩
      obtain ⟨hat, hDl⟩ := hD l
      refine ⟨hat, ?_⟩
      rcases hDl with hz | hb | ht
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

end Hilbert16.ScalarSubdivision

namespace Hilbert16.RegularSubdivision

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Tagged regular covers at every tolerance whose pieces and tagged pole-band
pieces all carry literal chart atlases. Source: 09-subdivision.tex:148–595,746–764. -/
theorem exists_tagged_chart_atlas_cover (A : PolynomialFieldFamily d a) :
    ∃ (W : Set (ScalarIdentityPiece A)) (L : Set (ℚ × ℚ)), W.Finite ∧ L.Finite ∧
      (∀ Q ∈ W, PreparedBandPiece Q ∧ Q.HasLiteralChartAtlas) ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ T : ScalarCover A, ∀ k,
        (T.piece k).HasLiteralChartAtlas ∧ TaggedPiece (T.piece k) ε W L := by
  classical
  obtain ⟨W, L, hW, hL, hband, hcover⟩ := exists_initial_scalar_cover_tagged_atlas
    rational_jet_formula normalized_rational_upper_bound A
  refine ⟨W, L, hW, hL, hband, fun {ε} hε => ?_⟩
  obtain ⟨S, hS⟩ := hcover hε
  have hpieces (j : Fin S.count) : ∃ D : ScalarPieceSubdivision (S.piece j),
      ∀ k, (D.piece k).HasLiteralChartAtlas ∧ TaggedPiece (D.piece k) ε W L := by
    obtain ⟨hat, hSj⟩ := hS j
    rcases hSj with hz | ⟨B, hB⟩ | ha
    · exact ⟨identityPieceSubdivision_reg _, fun _ => ⟨hat, Or.inl hz⟩⟩
    · obtain ⟨s, hs⟩ := exists_initial_scalarBoxState_reg _ B hB
      rw [← hs]
      obtain ⟨D, hD⟩ := exists_terminalSubdivision_reg_atlas s ε hε (hs ▸ hat)
      refine ⟨D, fun k => ?_⟩
      obtain ⟨hk, hz | hb | hr⟩ := hD k
      · exact ⟨hk, Or.inl hz⟩
      · exact ⟨hk, Or.inr (Or.inl hb)⟩
      · exact ⟨hk, Or.inr (Or.inr (hr.tagAnn W L))⟩
    · exact ⟨identityPieceSubdivision_reg _, fun _ => ⟨hat, Or.inr (Or.inr ha)⟩⟩
  choose D hD using hpieces
  refine ⟨assembledCover S D, fun k => ?_⟩
  let e := Fintype.equivFin ((j : Fin S.count) × Fin (D j).count)
  exact hD (e.symm k).1 (e.symm k).2

end Hilbert16.RegularSubdivision

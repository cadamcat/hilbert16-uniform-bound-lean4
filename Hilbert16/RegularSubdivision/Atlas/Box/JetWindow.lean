import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Atlas.Box.CriticalCells
import Hilbert16.RegularSubdivision.Atlas.Box.FirstOrder
import Hilbert16.RegularSubdivision.Atlas.Box.SmallScaleLeaf
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.BoxStateRestriction
import Hilbert16.RegularSubdivision.Box.CellTerminalMembership
import Hilbert16.RegularSubdivision.Box.CriticalLowerCoefficientThresholds
import Hilbert16.RegularSubdivision.Box.PositiveCriticalTerminalFamilies
import Hilbert16.RegularSubdivision.Box.PrecutOuterGeometry
import Hilbert16.RegularSubdivision.Box.TerminalPieceRestriction
import Hilbert16.RegularSubdivision.BoxRegularity
import Hilbert16.ScalarSubdivision.ActualNormalizedCriticalPreparation
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientScaleRadius
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchConstantFields
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.CriticalNumeratorNonvanishing
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.JointSignedCriticalPreparation
import Hilbert16.ScalarSubdivision.LargeRadiusNozeroBoxes
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.NormalizedSignedPreparationData
import Hilbert16.ScalarSubdivision.PositiveCenterCellSplit
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockContinuity
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
import Hilbert16.ScalarSubdivision.PreparedLargeRadiusDomains
import Hilbert16.ScalarSubdivision.PreparedOuterDomains
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
import Hilbert16.ScalarSubdivision.SignedNearRationalDisks
import Hilbert16.ScalarSubdivision.SlopeRegimeSubdivision
import Hilbert16.ScalarSubdivision.SmallScaleInnerOuter
import Hilbert16.ScalarSubdivision.UniformBoxRestriction
/-! # Literal chart atlases through the positive jet window

Every piece of the positive jet window is a restriction of a small-scale piece
or of a large-radius terminal piece of one prepared cell of the critical branch.
The large-radius pieces are prepared clock charts of subpieces of the
positive-center chart on that cell, which has a literal chart atlas.
Source: 09-subdivision.tex:433–583,746–764.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular)
open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily)

section Over

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Subpieces of the positive-center chart over one prepared cell keep a
literal chart atlas. Source: 09-subdivision.tex:148–206,433–470. -/
theorem chartAtlasOver_positiveCenterCell {n m : ℕ} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} (C : RegularCriticalBranch P B n θ)
    {earlier : Fin m → Space (a + 1) → ℝ} (F : FullCriticalPreparation C earlier)
    (c : OpenClockCell F.partition) (hPat : P.HasLiteralChartAtlas)
    (L : ScalarIdentityPiece A) (hL : L.region ⊆ C.positiveCenterPiece.region)
    (hLcoord : L.coordinate = C.positiveCenterPiece.coordinate) :
    L.ChartAtlasOver {x | clockBasePoint L x ∈ F.partition.cell c.val} := by
  intro X h1 h2 h3
  refine (positiveCenterCellPiece_atlas C F c hPat).mono (fun x hx => ?_) (fun x hx => ?_)
  · refine ⟨hL (h1 hx), ?_⟩
    have hb : clockBasePoint L x ∈ F.partition.cell c.val := h2 hx
    rwa [clockBasePoint_eq_of_coordinate_eq hLcoord] at hb
  · rw [h3 x hx, hLcoord]
    rfl

end Over

section TPR

variable {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P Q : ScalarIdentityPiece A} {ε : ℝ}

/-- Restrict a mixed terminal-or-rank_reg subdivision to an open physical
subpiece, retaining every rank_reg drop and terminal form.
Source: 09-subdivision.tex:543–555. -/
theorem ScalarPieceSubdivision.exists_restrict_terminal_or_rank_reg_atlas
    (s : ScalarBoxState_reg A) (D : ScalarPieceSubdivision P)
    (hD : ∀ l, (D.piece l).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (D.piece l) ε ∨
      ∃ t : ScalarBoxState_reg A, t.piece = D.piece l ∧ t.rank_reg < s.rank_reg))
    (Q : ScalarIdentityPiece A) (hsub : Q.region ⊆ P.region) :
    ∃ E : ScalarPieceSubdivision Q,
      ∀ k, (E.piece k).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (E.piece k) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = E.piece k ∧ t.rank_reg < s.rank_reg) := by
  obtain ⟨E, hE⟩ := D.exists_restrict Q hsub
  refine ⟨E, fun k => ?_⟩
  obtain ⟨l, hl⟩ := hE k
  have hsub' : (E.piece k).region ⊆ (D.piece l).region := by
    intro x hx
    rw [hl] at hx
    exact hx.2
  have hcoord : (E.piece k).coordinate = (D.piece l).coordinate := by
    rw [hl]
    rfl
  have hscalar : (E.piece k).scalar = (D.piece l).scalar := by
    rw [hl]
    rfl
  refine ⟨(hD l).1.mono hsub' (fun x _ => congrFun hcoord x), ?_⟩
  rcases (hD l).2 with hterminal | ⟨t, ht, hr⟩
  · left
    exact terminalScalarPiece_restrictTo_reg hsub' hcoord hscalar hterminal
  · right
    let t' := ScalarBoxState_reg.restrictTo t (E.piece k)
      (fun _ hx => by rw [hl] at hx; rw [ht]; exact hx.2)
      (by rw [hl, ht]; rfl) (by rw [hl, ht]; rfl)
    refine ⟨t', ?_, ?_⟩
    · rfl
    · change (ScalarBoxState_reg.restrictTo t (E.piece k)
        (fun _ hx => by rw [hl] at hx; rw [ht]; exact hx.2)
        (by rw [hl, ht]; rfl) (by rw [hl, ht]; rfl)).rank_reg < s.rank_reg
      exact (ScalarBoxState_reg.restrictTo_rank_reg t _ _ _ _).trans_lt hr


end TPR

section DA

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A child that already splits into terminal pieces and lower-rank_reg boxes
composes to one terminal-or-lower-rank_reg subdivision of the parent.
Source: 09-subdivision.tex:540–583. -/
theorem exists_terminal_or_rank_of_mixed_children_reg_atlas
    (s : ScalarBoxState_reg A) (ε : ℝ) {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P)
    (h : ∀ k, ∃ E : ScalarPieceSubdivision (D.piece k), ∀ l,
      (E.piece l).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (E.piece l) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = E.piece l ∧ t.rank_reg < s.rank_reg)) :
    ∃ R : ScalarPieceSubdivision P, ∀ j,
      (R.piece j).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (R.piece j) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = R.piece j ∧ t.rank_reg < s.rank_reg) := by
  classical
  choose E hE using h
  obtain ⟨R, hR⟩ := D.exists_compose_reg E
  refine ⟨R, fun j => ?_⟩
  obtain ⟨k, l, hj⟩ := hR j
  rw [hj]
  exact hE k l


/-- Cutting a terminal subdivision to an open subpiece leaves every child
terminal. The subpiece keeps no new coordinate: `exists_restrict_terminal_reg`
retains the original terminal charts.
Source: 09-subdivision.tex:384–401,540–583. -/
theorem exists_terminal_of_terminal_subdivision_reg_atlas
    {T : ScalarIdentityPiece A} (ε : ℝ) (D : ScalarPieceSubdivision T)
    (hD : ∀ k, (D.piece k).HasLiteralChartAtlas ∧ RegBox (D.piece k) ε)
    (Q : ScalarIdentityPiece A) (hsub : Q.region ⊆ T.region) :
    ∃ E : ScalarPieceSubdivision Q, ∀ l, (E.piece l).HasLiteralChartAtlas ∧
      terminalScalarPiece_reg (E.piece l) ε := by
  obtain ⟨E, hE⟩ := D.exists_restrict Q hsub
  refine ⟨E, fun l => ?_⟩
  obtain ⟨k, hk⟩ := hE l
  rw [hk]
  exact ⟨ScalarIdentityPiece.HasLiteralChartAtlas.mono (P := D.piece k)
    (Q := intersectScalarPiece (D.piece k) Q) (fun _ hx => hx.2) (fun _ _ => rfl) (hD k).1,
    Or.inr (Or.inl ((hD k).2.restrictTo (fun _ hx => hx.2) rfl rfl))⟩


/-- The intersection of a terminal piece with any chart, taken in the
terminal coordinate, still subdivides into terminal children.
Source: 09-subdivision.tex:384–401,540–583. -/
theorem exists_terminal_on_intersection_reg_atlas
    {T Q : ScalarIdentityPiece A} (ε : ℝ) (D : ScalarPieceSubdivision T)
    (hD : ∀ k, (D.piece k).HasLiteralChartAtlas ∧ RegBox (D.piece k) ε) :
    ∃ E : ScalarPieceSubdivision (intersectScalarPiece T Q),
      ∀ l, (E.piece l).HasLiteralChartAtlas ∧ terminalScalarPiece_reg (E.piece l) ε :=
  exists_terminal_of_terminal_subdivision_reg_atlas ε D hD (intersectScalarPiece T Q)
    (fun _ hx => hx.2)


end DA

section NTR

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P S : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

/-- A later actual first-order region uses the original normalized
preparation and its original unit family. The terminal subdivision covers
its entire prepared region, including contacts.
Source: 09-subdivision.tex:355–401,566–573. -/
theorem RationalDiskData.normalized_first_order_terminal_restriction_reg_atlas
    (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    (hsub : S.region ⊆ P.region) (hcoord : S.coordinate = P.coordinate)
    (hscalar : S.scalar = P.scalar)
    (B : UniformBoxForm S) (horder : B.order ≤ 1)
    {r : ℝ} (hr : 0 < r) (hroom : r ≤ ρ / 2)
    (hstate : ∀ x ∈ S.region, |(S.coordinate x).2| < r)
    {V : Set (Space (a + 1))} (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (hVD : V ⊆ D.base) (hR : R.DefinableOn V)
    (Q : PreparedFamily V (D.normalizedData hN).preparationData)
    (E : RealComplexStrongUnits Q.unit) {ε : ℝ} (hε : 0 < ε) (hSat : S.HasLiteralChartAtlas) :
    ∃ F : ScalarPieceSubdivision (preparedClockPiece S hV hopen Q),
      ∀ k, (F.piece k).HasLiteralChartAtlas ∧ RegBox (F.piece k) ε := by
  let DS := D.restrictTo hsub hcoord hscalar
  have hNS : ∀ x ∈ S.region,
      (R.restrictTo hsub hcoord hscalar).numerator (clockBasePoint S x) ≠ 0 :=
    fun _ hx => R.restrictTo_numerator_ne hsub hcoord hscalar hN hx
  exact DS.normalized_first_order_terminal_subdivision_reg_atlas B horder hNS hNbase hr hroom hstate
    hV hopen hVD (R.restrictTo_definable hsub hcoord hscalar hR) Q E hε hSat


end NTR

section LR

variable {d a m M q n : ℕ} {A : PolynomialFieldFamily d a}
    {P L : ScalarIdentityPiece A} {B : UniformBoxForm P} {θ : ℝ}

namespace RegularCriticalBranch

/-- Large-radius critical regions have actual terminal subdivisions in
the same fixed normalized preparation. The physical state cutoff is
chosen before the cells and fits both the Taylor disk and rational disk.
Source: 09-subdivision.tex:454–465,566–573. -/
theorem exists_largeRadiusTerminalResponse_reg_atlas (C : RegularCriticalBranch P B n θ)
    (hL : L.region ⊆ C.positiveCenterPiece.region)
    (hcoord : L.coordinate = C.positiveCenterPiece.coordinate)
    (hscalar : L.scalar = C.positiveCenterPiece.scalar)
    (R : RationalScalarData L M q) {ρ : ℝ} (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ L.region, R.numerator (clockBasePoint L x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ / 2 ∧
      ∀ (earlier : Fin m → Space (a + 1) → ℝ) (V : Set (Space (a + 1)))
        (hV : V ⊆ C.center.base) (hVD : V ⊆ D.base) (hdef : GloballySubanalytic V)
        (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
        (Q : PreparedFamily V (C.preparationData earlier)) (hR : R.DefinableOn V)
        (N : PreparedFamily V (D.normalizedData hN).preparationData)
        (E : RealComplexStrongUnits N.unit) (ε : ℝ), 0 < ε → (hVat : ScalarIdentityPiece.ChartAtlasOver L {x | clockBasePoint L x ∈ V}) →
        ∃ T : ScalarIdentityPiece A,
          T.region = L.region ∩ C.preparedLargeRadiusRegion V δ r ∧
          T.coordinate = (preparedClockPiece L hdef hopen N).coordinate ∧
          T.scalar = (preparedClockPiece L hdef hopen N).scalar ∧
          ∃ F : ScalarPieceSubdivision T, ∀ k, (F.piece k).HasLiteralChartAtlas ∧
            RegBox (F.piece k) ε := by
  obtain ⟨r₀, hr₀, hroom₀, hboxes⟩ := C.exists_largeRadiusNozeroBox hδ
  let r := min (r₀ / 2) (ρ / 4)
  have hr : 0 < r := lt_min (half_pos hr₀) (by linarith [D.radius_positive])
  have hrr₀ : r ≤ r₀ := (min_le_left _ _).trans (by linarith)
  have hrρ : r ≤ ρ / 2 := (min_le_right _ _).trans (by linarith [D.radius_positive])
  refine ⟨r, hr, hrρ, ?_⟩
  intro earlier V hV hVD hdef hopen Q hR N E ε hε hVat
  let U := L.region ∩ C.preparedLargeRadiusRegion V δ r
  have hUdef : GloballySubanalytic U :=
    L.region_definable.inter (C.preparedLargeRadiusRegion_definable hV hdef hopen δ r)
  have hUopen (p : Space a) : IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U} :=
    (L.region_fiber_open p).inter
      (C.preparedLargeRadiusRegion_fiber_open earlier hV hdef hopen Q δ r p)
  have hUC : U ⊆ C.positiveCenterPiece.region := fun _ hx => hL hx.1
  obtain ⟨F₀, horder, _, _, _⟩ := hboxes U hUC hUopen hUdef (by
    intro x hx
    rw [← C.positiveCenterPiece_clockBasePoint x]
    refine ⟨⟨hV hx.2.1.2, hx.2.2.1.le, fun j hj => ?_⟩,
      hx.2.2.2.2.trans_le hrr₀⟩
    exact (hx.2.2.2.1 j hj).trans (by linarith))
  let S := restrictScalarPiece L U (fun _ hx => hx.1) hUopen hUdef
  let F : UniformBoxForm S := UniformBoxForm.restrictTo F₀ (fun _ hx => hx) hcoord hscalar
  have hstate (x : Space (a + 2)) (hx : x ∈ S.region) : |(S.coordinate x).2| < r := by
    change |(L.coordinate x).2| < r
    rw [hcoord]
    exact hx.2.2.2.2
  have hSat : S.HasLiteralChartAtlas := hVat S (fun _ hx => hx.1) (fun x hx => by
    change clockBasePoint L x ∈ V
    rw [clockBasePoint_eq_of_coordinate_eq hcoord]
    exact hx.2.1.2) (fun _ _ => rfl)
  obtain ⟨G, hG⟩ := D.normalized_first_order_terminal_restriction_reg_atlas hN hNbase
    (S := S) (fun _ hx => hx.1) rfl rfl F (by change F₀.order ≤ 1; omega)
    hr hrρ hstate hdef hopen hVD hR N E hε hSat
  let T := preparedClockPiece S hdef hopen N
  refine ⟨T, ?_, rfl, rfl, G, hG⟩
  ext x
  change (x ∈ U ∧ clockBasePoint S x ∈ V) ↔ x ∈ U
  constructor
  · exact fun hx => hx.1
  · intro hx
    refine ⟨hx, ?_⟩
    rw [clockBasePoint_eq_of_coordinate_eq (show S.coordinate = C.positiveCenterPiece.coordinate from hcoord)]
    exact hx.2.1.2


/-- Uniform lower-jet and tracking cutoffs put every selected large-radius
point in an actual terminal subdivision using the previously fixed
preparations. No bound on the constant coefficient is supplied.
Source: 09-subdivision.tex:420–431,454–465,566–573. -/
theorem selected_largeRadius_terminal_response_reg_atlas (C : RegularCriticalBranch P B n θ)
    (hL : L.region ⊆ C.positiveCenterPiece.region)
    (hcoord : L.coordinate = C.positiveCenterPiece.coordinate)
    (hscalar : L.scalar = C.positiveCenterPiece.scalar)
    (R : RationalScalarData L M q) {ρ : ℝ} (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ L.region, R.numerator (clockBasePoint L x) ≠ 0)
    (hNbase : ∀ v ∈ D.base, R.numerator v ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r η κ : ℝ, 0 < r ∧ r ≤ ρ / 2 ∧ 0 < η ∧ η ≤ r ∧ 0 < κ ∧
      ∀ (earlier : Fin m → Space (a + 1) → ℝ) (V : Set (Space (a + 1)))
        (hV : V ⊆ C.center.base) (hVD : V ⊆ D.base) (hdef : GloballySubanalytic V)
        (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
        (Q : PreparedFamily V (C.preparationData earlier)) (hR : R.DefinableOn V)
        (N : PreparedFamily V (D.normalizedData hN).preparationData)
        (E : RealComplexStrongUnits N.unit) (ε : ℝ), 0 < ε → (hVat : ScalarIdentityPiece.ChartAtlasOver L {x | clockBasePoint L x ∈ V}) →
        ∃ T : ScalarIdentityPiece A,
          T.region = L.region ∩ C.preparedLargeRadiusRegion V δ r ∧
          T.coordinate = (preparedClockPiece L hdef hopen N).coordinate ∧
          T.scalar = (preparedClockPiece L hdef hopen N).scalar ∧
          (∀ x ∈ L.region, clockBasePoint L x ∈ V →
            δ < C.radius (clockBasePoint P x) →
            |C.center.center (clockBasePoint P x) - (P.coordinate x).2| < η →
            (∀ j : Fin (n + 1), j ≠ 0 →
              ‖iteratedDeriv j.val (B.extension (fun k => x (Fin.castAdd 2 k))
                (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ <
                  κ * B.scale (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1) →
            x ∈ T.region) ∧
          ∃ F : ScalarPieceSubdivision T, ∀ k, (F.piece k).HasLiteralChartAtlas ∧
            RegBox (F.piece k) ε := by
  obtain ⟨r, hr, hrρ, hterminal⟩ :=
    C.exists_largeRadiusTerminalResponse_reg_atlas hL hcoord hscalar R D hN hNbase hδ (m := m)
  obtain ⟨η₀, κ, hη₀, hκ, hcoefficients⟩ := C.positive_balanceRadius_thresholds_reg (half_pos hδ)
  refine ⟨r, min η₀ r, κ, hr, hrρ, lt_min hη₀ hr, min_le_right _ _, hκ, ?_⟩
  intro earlier V hV hVD hdef hopen Q hR N E ε hε hVat
  obtain ⟨T, hregion, hcoordinate, hfield, F, hF⟩ :=
    hterminal earlier V hV hVD hdef hopen Q hR N E ε hε hVat
  refine ⟨T, hregion, hcoordinate, hfield, ?_, F, hF⟩
  intro x hx hbase hlarge hnear hsmall
  have hxP : x ∈ P.region := (hL hx).1
  have hclock : clockBasePoint L x = clockBasePoint C.positiveCenterPiece x :=
    congrFun (clockBasePoint_eq_of_coordinate_eq hcoord) x
  have hclockP : clockBasePoint C.positiveCenterPiece x = clockBasePoint P x :=
    (C.positiveCenterPiece_clockBasePoint x).symm
  have hq : clockBasePoint P x ∈ C.center.base := by
    rw [hclock, hclockP] at hbase
    exact hV hbase
  have hcoeff := hcoefficients x hxP hq (hnear.trans_le (min_le_left _ _)) hsmall
  rw [hregion]
  refine ⟨hx, ⟨hL hx, ?_⟩, ?_, ?_, ?_⟩
  · rwa [← hclock]
  · rwa [hclockP]
  · intro j hj
    rw [hclockP]
    exact hcoeff j hj
  · rw [C.positiveCenterPiece_coordinate]
    rw [abs_sub_comm]
    exact hnear.trans_le (min_le_right _ _)


end RegularCriticalBranch

end LR

section PF

variable {d a m M q n : ℕ} {A : PolynomialFieldFamily d a}
    {P S : ScalarIdentityPiece A} {B : UniformBoxForm P} {θ : ℝ}
variable {C : RegularCriticalBranch P B n θ} {R : RationalScalarData P M q}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- The complete original critical preparation supplies its actual
normalized positive projection, including the same complex unit domains
and Euler clock, on every large-radius terminal response.
Source: 09-subdivision.tex:433–470,566–573. -/
theorem FullCriticalPreparation.positive_largeRadius_terminal_family_reg_atlas
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    (hsub : S.region ⊆ P.region) (hcoord : S.coordinate = P.coordinate)
    (hscalar : S.scalar = P.scalar) (ν : ℝ) {ρ : ℝ}
    (D : RationalDiskData ((R.restrictTo hsub hcoord hscalar).signedNear C.center ν
      (stateSign_sign true)) ρ)
    (hbase : D.base = C.center.base)
    (hR : ((R.restrictTo hsub hcoord hscalar).signedNear C.center ν
      (stateSign_sign true)).DefinableOn D.base)
    (hNbase : ∀ v ∈ D.base, ((R.restrictTo hsub hcoord hscalar).signedNear C.center ν
      (stateSign_sign true)).numerator v ≠ 0)
    (E : ∀ c, RealComplexStrongUnits (F.prepared c).unit)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hPat : P.HasLiteralChartAtlas) :
    let L := signedNearCenterPiece S C.center ν (stateSign_sign true)
    ∃ r η κ : ℝ, 0 < r ∧ r ≤ ρ / 2 ∧ 0 < η ∧ η ≤ r ∧ 0 < κ ∧
      ∀ c : OpenClockCell F.partition, ∃ T : ScalarIdentityPiece A,
        T.region = L.region ∩ C.preparedLargeRadiusRegion (F.partition.cell c.val) δ r ∧
        T.coordinate = (preparedClockPiece L (F.partition.definableCell c.val)
          c.property (F.prepared c.val)).coordinate ∧
        T.scalar = (preparedClockPiece L (F.partition.definableCell c.val)
          c.property (F.prepared c.val)).scalar ∧
        (∀ x ∈ L.region, clockBasePoint L x ∈ F.partition.cell c.val →
          δ < C.radius (clockBasePoint P x) →
          |C.center.center (clockBasePoint P x) - (P.coordinate x).2| < η →
          (∀ j : Fin (n + 1), j ≠ 0 →
            ‖iteratedDeriv j.val (B.extension (fun k => x (Fin.castAdd 2 k))
              (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ <
                κ * B.scale (fun k => x (Fin.castAdd 2 k)) (P.coordinate x).1) →
          x ∈ T.region) ∧
        ∃ G : ScalarPieceSubdivision T, ∀ k, (G.piece k).HasLiteralChartAtlas ∧
          RegBox (G.piece k) ε := by
  let L := signedNearCenterPiece S C.center ν (stateSign_sign true)
  let Rs := (R.restrictTo hsub hcoord hscalar).signedNear C.center ν (stateSign_sign true)
  have hN : ∀ x ∈ L.region, Rs.numerator (clockBasePoint L x) ≠ 0 :=
    fun x hx => hNbase _ (D.base_actual x hx)
  obtain ⟨hL, hLcoord, hLscalar⟩ := C.positive_signedNear_restriction_reg hsub hcoord hscalar ν
  obtain ⟨r, η, κ, hr, hrρ, hη, hηr, hκ, hresponse⟩ :=
    C.selected_largeRadius_terminal_response_reg_atlas hL hLcoord hLscalar Rs D hN hNbase hδ
      (m := signedNormalizationCount M q + (signedNormalizationCount M q + m))
  refine ⟨r, η, κ, hr, hrρ, hη, hηr, hκ, fun c => ?_⟩
  have hV : F.partition.cell c.val ⊆ C.center.base :=
    fun v hv => ((F.partition.cover v).mpr ⟨c.val, hv⟩).1
  have hVD : F.partition.cell c.val ⊆ D.base := fun v hv => hbase.symm ▸ hV hv
  have hRcell : Rs.DefinableOn (F.partition.cell c.val) :=
    ⟨fun k => globallySubanalyticOn_mono (hR.1 k) (F.partition.definableCell c.val) hVD,
      fun k => globallySubanalyticOn_mono (hR.2 k) (F.partition.definableCell c.val) hVD⟩
  let N := F.actualSignedNormalizedProjection hsub hcoord hscalar ν true D hN c.val
  let EN := F.actualSignedNormalizedProjection_units hsub hcoord hscalar ν true D hN c.val (E c.val)
  exact hresponse (jointSignedNormalizedEarlier R C.center earlier) (F.partition.cell c.val)
    hV hVD (F.partition.definableCell c.val) c.property (F.prepared c.val) hRcell N EN ε hε
    (chartAtlasOver_positiveCenterCell C F c hPat L hL hLcoord)


end PF

section PCS

variable {d a n m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {earlier : Fin m → Space (a + 1) → ℝ}

/-- On a positive-center subpiece with a uniform displacement window, a
small-scale response and a large-scale terminal response combine while
retaining the exact restricted parent chart.
Source: 09-subdivision.tex:467–493,540–583. -/
theorem exists_positiveCenter_subpiece_terminal_or_rank_reg_atlas
    (s : ScalarBoxState_reg A) (ε : ℝ)
    (C : RegularCriticalBranch P B n θ)
    (F : FullCriticalPreparation C earlier)
    (cell : OpenClockCell F.partition)
    {δ η : ℝ} (hδ : 0 < δ)
    (Q : ScalarIdentityPiece A)
    (hQsub : Q.region ⊆ (positiveCenterCellPiece C F cell).region)
    (hwindow : ∀ x ∈ Q.region,
      |(C.positiveCenterPiece.coordinate x).2| < η)
    (hsmall : ∃ D : ScalarPieceSubdivision
        (smallScalePositivePiece C.positiveCenterPiece
          (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
          (RegularCriticalBranch.radiusIndex n m) δ η),
      ∀ l, (D.piece l).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (D.piece l) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = D.piece l ∧ t.rank_reg < s.rank_reg))
    (T : ScalarIdentityPiece A)
    (hlarge : ∀ x ∈ Q.region,
      δ / 2 < preparedScaleValue C.positiveCenterPiece
        (F.prepared cell.val) (RegularCriticalBranch.radiusIndex n m) x →
      x ∈ T.region)
    (G : ScalarPieceSubdivision T)
    (hG : ∀ k, (G.piece k).HasLiteralChartAtlas ∧ RegBox (G.piece k) ε) :
    ∃ R : ScalarPieceSubdivision Q,
      ∀ j, (R.piece j).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (R.piece j) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = R.piece j ∧ t.rank_reg < s.rank_reg) := by
  let S := positiveCenterCellPiece C F cell
  let V := F.partition.definableCell cell.val
  let prep := F.prepared cell.val
  let i := RegularCriticalBranch.radiusIndex n m
  let small := smallScalePositivePiece C.positiveCenterPiece V cell.property prep i δ η
  let smallQ := intersectScalarPiece Q small
  obtain ⟨Dsmall, hDsmall⟩ := hsmall
  obtain ⟨Esmall, hEsmall⟩ := ScalarPieceSubdivision.exists_restrict_terminal_or_rank_reg_atlas
    s Dsmall hDsmall smallQ (by
      intro x hx
      exact hx.1)

  have hconst (c : ℝ) : GloballySubanalyticOn Q.region (fun _ => c) := by
    simpa using globallySubanalytic_polynomialGraphOn Q.region_definable (MvPolynomial.C c)
  have hcconst (c : ℝ) (p : Space a) : ContinuousOn (fun _ : Plane => c)
      {z : Plane | Fin.append p (planeCoordinates z) ∈ Q.region} := continuousOn_const
  have hscaleDefS : GloballySubanalyticOn S.region
      (preparedScaleValue C.positiveCenterPiece prep i) :=
    preparedScaleValue_definable C.positiveCenterPiece V cell.property prep i
  have hscaleDef : GloballySubanalyticOn Q.region
      (preparedScaleValue C.positiveCenterPiece prep i) :=
    globallySubanalyticOn_mono hscaleDefS Q.region_definable hQsub
  have hscaleContS (p : Space a) : ContinuousOn
      (fun z : Plane => preparedScaleValue C.positiveCenterPiece prep i
        (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ S.region} := by
    apply (preparedClockScale_continuous C.positiveCenterPiece V cell.property prep i p).congr
    intro z _
    simp only [preparedScaleValue, Fin.append_left]
  have hscaleCont (p : Space a) : ContinuousOn
      (fun z : Plane => preparedScaleValue C.positiveCenterPiece prep i
        (Fin.append p (planeCoordinates z)))
      {z : Plane | Fin.append p (planeCoordinates z) ∈ Q.region} :=
    (hscaleContS p).mono (fun _ hz => hQsub hz)
  let large := scalarLessPiece Q (fun _ => δ / 2)
    (preparedScaleValue C.positiveCenterPiece prep i)
    (hconst (δ / 2)) hscaleDef (hcconst (δ / 2)) hscaleCont
  let largeT := intersectScalarPiece T large
  let pieces : Fin 2 → ScalarIdentityPiece A := ![smallQ, largeT]
  have hsubset : ∀ k, (pieces k).region ⊆ Q.region := by
    intro k x hx
    fin_cases k
    · change x ∈ small.region ∧ x ∈ Q.region at hx
      exact hx.2
    · change (x ∈ Q.region ∧ δ / 2 <
        preparedScaleValue C.positiveCenterPiece prep i x) ∧ x ∈ T.region at hx
      exact hx.1.1
  have hcover : ∀ x ∈ Q.region, ∃ k : Fin 2, x ∈ (pieces k).region := by
    intro x hx
    by_cases hscale : preparedScaleValue C.positiveCenterPiece prep i x < δ
    · have hxS : x ∈ S.region := hQsub hx
      have hxCell : x ∈ preparedClockRegion C.positiveCenterPiece
          (F.partition.cell cell.val) := by
        change x ∈ preparedClockRegion C.positiveCenterPiece
          (F.partition.cell cell.val) at hxS
        exact hxS
      have hxPositive : x ∈ C.positiveCenterPiece.region := hxCell.1
      have hstatePos := positiveCenter_state_pos C hxPositive
      have hstateSmall : (C.positiveCenterPiece.coordinate x).2 < η :=
        (abs_lt.mp (hwindow x hx)).2
      have hxsmall : x ∈ small.region := by
        change x ∈ smallScalePositiveRegion C.positiveCenterPiece prep i δ η
        exact ⟨hxCell, hstatePos, hstateSmall, hscale⟩
      refine ⟨0, ?_⟩
      change x ∈ small.region ∧ x ∈ Q.region
      exact ⟨hxsmall, hx⟩
    · have hge : δ ≤ preparedScaleValue C.positiveCenterPiece prep i x :=
        le_of_not_gt hscale
      have hhalf : δ / 2 < preparedScaleValue C.positiveCenterPiece prep i x :=
        (half_lt_self hδ).trans_le hge
      refine ⟨1, ?_⟩
      change x ∈ large.region ∧ x ∈ T.region
      constructor
      · change x ∈ Q.region ∧ δ / 2 <
          preparedScaleValue C.positiveCenterPiece prep i x
        exact ⟨hx, hhalf⟩
      · exact hlarge x hx hhalf
  let R : ScalarPieceSubdivision Q := {
    count := 2
    piece := pieces
    subset := hsubset
    dense := by
      intro p z hz
      obtain ⟨k, hk⟩ := hcover _ hz
      exact mem_iUnion.mpr ⟨k, subset_closure hk⟩
  }
  have hchildren : ∀ k, ∃ E : ScalarPieceSubdivision (R.piece k), ∀ l,
      (E.piece l).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (E.piece l) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = E.piece l ∧ t.rank_reg < s.rank_reg) := by
    intro k
    fin_cases k
    · exact ⟨Esmall, hEsmall⟩
    · obtain ⟨Elarge, hElarge⟩ := exists_terminal_on_intersection_reg_atlas ε G hG (Q := large)
      exact ⟨Elarge, fun l => ⟨(hElarge l).1, Or.inl (hElarge l).2⟩⟩
  exact exists_terminal_or_rank_of_mixed_children_reg_atlas s ε R hchildren


end PCS

section JW

variable {d a M q m n : ℕ} {A : PolynomialFieldFamily d a}
    {s : ScalarBoxState_reg A} {θ : ℝ}
    {C : RegularCriticalBranch s.piece s.box n θ}
    {R : RationalScalarData s.piece M q}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- A terminal-or-rank_reg subdivision of a small positive chart restricts to
the same chart cut by a narrower state window.
Source: 09-subdivision.tex:467–493,543–555. -/
theorem smallScalePositive_of_smaller_state_reg_atlas
    {N : ℕ} {V : Set (Space (a + 1))} {f : Fin N → Space (a + 1) → ℝ}
    (P : ScalarIdentityPiece A) (hV : GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V f) (i : Fin N) {δ η ηWide ε : ℝ}
    (hηle : η ≤ ηWide)
    (D : ScalarPieceSubdivision (smallScalePositivePiece P hV hopen Q i δ ηWide))
    (hD : ∀ l, (D.piece l).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (D.piece l) ε ∨
      ∃ t : ScalarBoxState_reg A, t.piece = D.piece l ∧ t.rank_reg < s.rank_reg)) :
    ∃ E : ScalarPieceSubdivision (smallScalePositivePiece P hV hopen Q i δ η),
      ∀ l, (E.piece l).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (E.piece l) ε ∨
        ∃ t : ScalarBoxState_reg A, t.piece = E.piece l ∧ t.rank_reg < s.rank_reg) := by
  have hsub : (smallScalePositivePiece P hV hopen Q i δ η).region ⊆
      (smallScalePositivePiece P hV hopen Q i δ ηWide).region := by
    intro x hx
    change x ∈ smallScalePositiveRegion P Q i δ η at hx
    change x ∈ smallScalePositiveRegion P Q i δ ηWide
    exact ⟨hx.1, hx.2.1, lt_of_lt_of_le hx.2.2.1 hηle, hx.2.2.2⟩
  exact ScalarPieceSubdivision.exists_restrict_terminal_or_rank_reg_atlas s D hD _ hsub


/-- Scale above half the small-chart cutoff meets the large-radius terminal
piece once the centered state and the original lower jets lie under the
thresholds chosen for the smaller cutoff `δ / (2 * F.constant)`.
Source: 09-subdivision.tex:454–465,540–571. -/
theorem positive_halfScale_mem_largeTerminal_reg_atlas
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    {ρ η₀ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ s.piece.region, R.numerator (clockBasePoint s.piece x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base) (hηρ : η₀ ≤ ρ / 4)
    (hRdef : R.DefinableOn C.center.base)
    (E : ∀ c, RealComplexStrongUnits (F.prepared c).unit)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (cell : OpenClockCell F.partition)
    (hsat : s.piece.HasLiteralChartAtlas) :
    ∃ η κ : ℝ, 0 < η ∧ 0 < κ ∧
      ∃ T : ScalarIdentityPiece A, ∃ G : ScalarPieceSubdivision T,
        (∀ k, (G.piece k).HasLiteralChartAtlas ∧ RegBox (G.piece k) ε) ∧
        ∀ x, x ∈ s.piece.region →
          x ∈ preparedClockRegion C.positiveCenterPiece (F.partition.cell cell.val) →
          δ / 2 < preparedScaleValue C.positiveCenterPiece (F.prepared cell.val)
            (RegularCriticalBranch.radiusIndex n
              (signedNormalizationCount M q + (signedNormalizationCount M q + m))) x →
          |(C.positiveCenterPiece.coordinate x).2| < min η η₀ →
          (∀ j : Fin (n + 1), j ≠ 0 →
            ‖iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
              (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
                κ * s.box.scale (fun k => x (Fin.castAdd 2 k))
                  (s.piece.coordinate x).1) →
          x ∈ T.region := by
  let hsub : s.piece.region ⊆ s.piece.region := Subset.rfl
  let hcoord : s.piece.coordinate = s.piece.coordinate := rfl
  let hscalar : s.piece.scalar = s.piece.scalar := rfl
  let δLarge := δ / (2 * F.constant)
  have hconst : 0 < F.constant := lt_of_lt_of_le zero_lt_one F.constant_ge_one
  have hδLarge : 0 < δLarge := div_pos hδ (mul_pos two_pos hconst)
  have hprod : F.constant * δLarge = δ / 2 := by
    dsimp only [δLarge]
    calc
      F.constant * (δ / (2 * F.constant)) = (F.constant * δ) / (2 * F.constant) := by
        rw [mul_div_assoc]
      _ = (F.constant * δ) / (F.constant * 2) := by rw [mul_comm 2 F.constant]
      _ = δ / 2 := by rw [mul_div_mul_left δ 2 (ne_of_gt hconst)]
  let D := (D0.restrictTo hsub hcoord hscalar).signedNear
    C.center η₀ (stateSign_sign true) hbase0 hroom hηρ
  have hbase : D.base = C.center.base :=
    RationalDiskData.signedNear_base (D0.restrictTo hsub hcoord hscalar)
      C.center η₀ (stateSign_sign true) hbase0 hroom hηρ
  let Rs := (R.restrictTo hsub hcoord hscalar).signedNear
    C.center η₀ (stateSign_sign true)
  have hR : Rs.DefinableOn D.base := by
    rw [hbase]
    exact RationalScalarData.signedNear_definable
      (R.restrictTo hsub hcoord hscalar) C.center η₀ (stateSign_sign true)
      (RationalScalarData.restrictTo_definable R hsub hcoord hscalar hRdef)
  have hNbase : ∀ v ∈ D.base, Rs.numerator v ≠ 0 := by
    intro v hv
    rw [hbase] at hv
    rw [R.signedNear_restrictTo_numerator_eq_reg hsub hcoord hscalar
      C.center η₀ (stateSign_sign true)]
    exact C.signedNear_numerator_ne D0 hN0 hroom η₀ (stateSign_sign true) hv
  have hfamily := F.positive_largeRadius_terminal_family_reg_atlas (S := s.piece)
    hsub hcoord hscalar η₀ D hbase hR hNbase E hδLarge hε hsat
  dsimp only at hfamily
  obtain ⟨_r, η, κ, _hr, _hrρ, hη, _hηr, hκ, hcell⟩ := hfamily
  obtain ⟨T, _hregion, _hcoordinate, _hscalarT, hmem, G, hG⟩ := hcell cell
  refine ⟨η, κ, hη, hκ, T, G, hG, fun x hxS hx hhalf hstate hjets => ?_⟩
  have hscale : F.constant * δLarge < preparedScaleValue C.positiveCenterPiece
      (F.prepared cell.val) (RegularCriticalBranch.radiusIndex n
        (signedNormalizationCount M q + (signedNormalizationCount M q + m))) x := by
    rw [hprod]
    exact hhalf
  exact largeScale_signedNear_mem_terminal_reg C F cell (S := s.piece) rfl hmem x hxS hx
    hscale hstate hjets


/-- On the subdivision branch, every positive-cell subpiece inside the
state and lower-jet window splits into terminal pieces or lower-rank_reg boxes.
Source: 09-subdivision.tex:467–493,540–583. -/
theorem exists_positive_jetWindow_of_subdivision_reg_atlas
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    {ρ η₀ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ s.piece.region, R.numerator (clockBasePoint s.piece x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base) (hη₀ : 0 < η₀) (hηρ : η₀ ≤ ρ / 4)
    (hRdef : R.DefinableOn C.center.base)
    (E : ∀ c, RealComplexStrongUnits (F.prepared c).unit)
    {δ ηSmall ε : ℝ} (hδ : 0 < δ) (hηSmall : 0 < ηSmall) (hε : 0 < ε)
    (cell : OpenClockCell F.partition)
    (Dsmall : ScalarPieceSubdivision (smallScalePositivePiece C.positiveCenterPiece
      (F.partition.definableCell cell.val) cell.property (F.prepared cell.val)
      (RegularCriticalBranch.radiusIndex n
        (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
      δ ηSmall))
    (hDsmall : ∀ j, (Dsmall.piece j).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (Dsmall.piece j) ε ∨
      ∃ t : ScalarBoxState_reg A, t.piece = Dsmall.piece j ∧ t.rank_reg < s.rank_reg))
    (hsat : s.piece.HasLiteralChartAtlas) :
    ∃ η κ : ℝ, 0 < η ∧ η ≤ ηSmall ∧ η ≤ η₀ ∧ 0 < κ ∧
      ∀ (Q : ScalarIdentityPiece A)
        (hQsub : Q.region ⊆ (positiveCenterCellPiece C F cell).region)
        (hwindow : ∀ x ∈ Q.region, |(C.positiveCenterPiece.coordinate x).2| < η)
        (hjets : ∀ x ∈ Q.region, ∀ j : Fin (n + 1), j ≠ 0 →
          ‖iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
            (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
              κ * s.box.scale (fun k => x (Fin.castAdd 2 k)) (s.piece.coordinate x).1),
        ∃ R : ScalarPieceSubdivision Q,
          ∀ k, (R.piece k).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (R.piece k) ε ∨
            ∃ t : ScalarBoxState_reg A, t.piece = R.piece k ∧ t.rank_reg < s.rank_reg) := by
  obtain ⟨ηF, κ, hηF, hκ, T, G, hG, hpoint⟩ :=
    positive_halfScale_mem_largeTerminal_reg_atlas F D0 hN0 hroom hbase0 hηρ hRdef E hδ hε cell hsat
  let η := min ηSmall (min ηF η₀)
  have hη : 0 < η := lt_min hηSmall (lt_min hηF hη₀)
  have hηSmallLe : η ≤ ηSmall := min_le_left _ _
  have hηBound : η ≤ min ηF η₀ := min_le_right _ _
  have hη₀le : η ≤ η₀ := hηBound.trans (min_le_right _ _)
  obtain ⟨Esmall, hEsmall⟩ := smallScalePositive_of_smaller_state_reg_atlas
    C.positiveCenterPiece (F.partition.definableCell cell.val) cell.property
    (F.prepared cell.val)
    (RegularCriticalBranch.radiusIndex n
      (signedNormalizationCount M q + (signedNormalizationCount M q + m)))
    hηSmallLe Dsmall hDsmall
  refine ⟨η, κ, hη, hηSmallLe, hη₀le, hκ, fun Q hQsub hwindow hjets => ?_⟩
  have hlarge : ∀ x ∈ Q.region,
      δ / 2 < preparedScaleValue C.positiveCenterPiece (F.prepared cell.val)
        (RegularCriticalBranch.radiusIndex n
          (signedNormalizationCount M q + (signedNormalizationCount M q + m))) x →
      x ∈ T.region := by
    intro x hx hscale
    have hxClock : x ∈ preparedClockRegion C.positiveCenterPiece
        (F.partition.cell cell.val) := hQsub hx
    have hxP : x ∈ s.piece.region := by
      have hxC : x ∈ C.positiveCenterPiece.region := hxClock.1
      simpa only [RegularCriticalBranch.positiveCenterPiece, clockBandPiece, movingCenterPiece] using
        (clockBandDomain s.piece C.center 1).subset hxC
    exact hpoint x hxP hxClock hscale (lt_of_lt_of_le (hwindow x hx) hηBound) (hjets x hx)
  exact exists_positiveCenter_subpiece_terminal_or_rank_reg_atlas s ε C F cell hδ Q hQsub hwindow
    ⟨Esmall, hEsmall⟩ T hlarge G hG


theorem exists_positive_prepared_jetWindow_terminal_or_rank_all_reg_atlas
    (F : FullCriticalPreparation C (jointSignedNormalizedEarlier R C.center earlier))
    {ρ η₀ : ℝ} (D0 : RationalDiskData R ρ)
    (hN0 : ∀ x ∈ s.piece.region, R.numerator (clockBasePoint s.piece x) ≠ 0)
    (hroom : ∀ v ∈ C.center.base, |C.center.center v| < ρ)
    (hbase0 : C.center.base ⊆ D0.base) (hη₀ : 0 < η₀) (hηρ : η₀ ≤ ρ / 4)
    (hRdef : R.DefinableOn C.center.base)
    (cell : OpenClockCell F.partition)
    (r : Fin (max M q + 1)) (hr : r.val = n + 1)
    (hn : 0 < n) (hselected : n + 1 ≤ s.box.order)
    {ε : ℝ} (hε : 0 < ε) (hsat : s.piece.HasLiteralChartAtlas) :
    ∃ δ ηSmall : ℝ, 0 < δ ∧ 0 < ηSmall ∧
      ∃ η κ : ℝ, 0 < η ∧ η ≤ ηSmall ∧ η ≤ η₀ ∧ 0 < κ ∧
        ∀ (Q : ScalarIdentityPiece A),
          Q.region ⊆ (positiveCenterCellPiece C F cell).region →
          (∀ x ∈ Q.region, Q.coordinate x = (positiveCenterCellPiece C F cell).coordinate x) →
          (∀ x ∈ Q.region, |(C.positiveCenterPiece.coordinate x).2| < η) →
          (∀ x ∈ Q.region, ∀ j : Fin (n + 1), j ≠ 0 →
            ‖iteratedDeriv j.val (s.box.extension (fun k => x (Fin.castAdd 2 k))
              (s.piece.coordinate x).1) ((s.piece.coordinate x).2 : ℂ)‖ <
                κ * s.box.scale (fun k => x (Fin.castAdd 2 k))
                  (s.piece.coordinate x).1) →
          ∃ Rsub : ScalarPieceSubdivision Q,
            ∀ k, (Rsub.piece k).HasLiteralChartAtlas ∧ (terminalScalarPiece_reg (Rsub.piece k) ε ∨
              ∃ t : ScalarBoxState_reg A, t.piece = Rsub.piece k ∧ t.rank_reg < s.rank_reg) := by
  classical
  obtain ⟨δ, ηSmall, hδ, hηSmall, Dsmall, hDsmall⟩ :=
    exists_smallScalePositive_prepared_response_all_reg_atlas F D0 hN0 hroom hbase0 hη₀ hηρ
      cell r hr hn hselected hε hsat
  let E : ∀ c, RealComplexStrongUnits (F.prepared c).unit :=
    fun c => Classical.choice
      (Hilbert16.ScalarSubdivision.PreparedFamily.realComplexStrongUnits (F.prepared c))
  obtain ⟨η, κ, hη, hηle, hη₀le, hκ, hQ⟩ :=
    exists_positive_jetWindow_of_subdivision_reg_atlas F D0 hN0 hroom hbase0 hη₀ hηρ hRdef E
      hδ hηSmall hε cell Dsmall hDsmall hsat
  exact ⟨δ, ηSmall, hδ, hηSmall, η, κ, hη, hηle, hη₀le, hκ,
    fun Q hsub _ hwin hjets => hQ Q hsub hwin hjets⟩


end JW

end Hilbert16.ScalarSubdivision

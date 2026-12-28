import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Atlas.Basic
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.CoefficientClockSubdivision
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.NearestRegions
import Hilbert16.ScalarSubdivision.PositiveCenterCellSplit
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedInnerCore
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.PureTimeContact
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RestrictedSubdivision
import Hilbert16.ScalarSubdivision.SignedNearCenterPieces
/-! # Literal chart atlases on prepared cells of a critical branch

On one prepared cell of a critical branch the moving center is one of the
prepared functions, so its value is a prepared expression in the prepared
clock. The centered state is then a literal expression in the prepared clock,
and the old clock is an affine function of the prepared clock with a
parameter-only center. Source: 09-subdivision.tex:148–206,433–470,746–764.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}

/-- Every subpiece of `L` inside `W` that keeps the chart of `L` has a literal
chart atlas. -/
def _root_.Hilbert16.Blueprint.ScalarIdentityPiece.ChartAtlasOver (L : ScalarIdentityPiece A)
    (W : Set (Space (a + 2))) : Prop :=
  ∀ X : ScalarIdentityPiece A, X.region ⊆ L.region → X.region ⊆ W →
    (∀ x ∈ X.region, X.coordinate x = L.coordinate x) → X.HasLiteralChartAtlas

theorem chartAtlasOver_mono_set {L : ScalarIdentityPiece A} {W W' : Set (Space (a + 2))}
    (hW : W' ⊆ W) (h : L.ChartAtlasOver W) : L.ChartAtlasOver W' :=
  fun X h1 h2 h3 => h X h1 (h2.trans hW) h3

/-- A parameter-only change of Euler clock keeps the property that subpieces
over `W` have literal chart atlases. Source: 09-subdivision.tex:78–105,746–764. -/
theorem chartAtlasOver_clockChange (L : ScalarIdentityPiece A) (W : Set (Space (a + 2)))
    (c : Space a → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (D : ClockChangeDomain L c σ)
    (h : L.ChartAtlasOver W) : (clockChangePiece L c hσ D).ChartAtlasOver W := by
  intro X h1 h2 h3
  have hY : (intersectScalarPiece L X).HasLiteralChartAtlas :=
    h _ (fun _ hx => hx.2) (fun _ hx => h2 hx.1) (fun _ _ => rfl)
  refine ScalarIdentityPiece.HasLiteralChartAtlas.of_clock_affine
    (P := intersectScalarPiece L X) (Q := X) (fun x hx => ⟨hx, D.subset (h1 hx)⟩) c σ
    (fun x hx => ?_) hY
  rw [h3 x hx]
  rfl

theorem chartAtlasOver_preparedClock (L : ScalarIdentityPiece A) (W : Set (Space (a + 2)))
    {C : Set (Space (a + 1))}
    (hC : GloballySubanalytic C) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f)
    (h : L.ChartAtlasOver W) : (preparedClockPiece L hC hopen Q).ChartAtlasOver W :=
  chartAtlasOver_clockChange L W Q.center Q.sideSign _ h

theorem chartAtlasOver_pureTimeContact (L : ScalarIdentityPiece A) (W : Set (Space (a + 2)))
    {B : Set (Space a)} {b : Space a → ℝ} (hb : GloballySubanalyticOn B b) (r : ℚ) (k η : ℝ)
    (h : L.ChartAtlasOver W) : (pureTimeContactPiece L hb r k η).ChartAtlasOver W :=
  chartAtlasOver_clockChange L W _ (Or.inl rfl) _ h

/-- The prepared state chart of a prepared clock cell: the state is divided by
the prepared pure scale, a parameter coefficient times a rational power of the
prepared clock. Source: 09-subdivision.tex:461–493,746–764. -/
theorem preparedStatePiece_atlas (P : ScalarIdentityPiece A) {C : Set (Space (a + 1))}
    (hC : GloballySubanalytic C) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f) (i : Fin N)
    (hne : ∀ p ∈ Hilbert16.Preparation.parameterBase C, Q.coefficient i p ≠ 0)
    (h : (preparedClockPiece P hC hopen Q).HasLiteralChartAtlas) :
    (preparedStatePiece P hC hopen Q i hne).HasLiteralChartAtlas :=
  ScalarIdentityPiece.HasLiteralChartAtlas.of_state_scaling
    (P := preparedClockPiece P hC hopen Q) (Q := preparedStatePiece P hC hopen Q i hne)
    (fun _ hx => hx) (Q.coefficient i) (Q.exponent i) (fun _ _ => rfl) h

/-- A subpiece of a prepared clock cell that keeps the old chart has a literal
chart atlas when the prepared clock piece of that cell has one. -/
theorem atlas_of_preparedClockPiece_atlas (P : ScalarIdentityPiece A) {C : Set (Space (a + 1))}
    (hC : GloballySubanalytic C) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f)
    (R : ScalarIdentityPiece A) (hsub : R.region ⊆ preparedClockRegion P C)
    (hcoord : ∀ x ∈ R.region, R.coordinate x = P.coordinate x)
    (h : (preparedClockPiece P hC hopen Q).HasLiteralChartAtlas) : R.HasLiteralChartAtlas := by
  refine ScalarIdentityPiece.HasLiteralChartAtlas.of_clock_affine
    (P := preparedClockPiece P hC hopen Q) (Q := R) hsub
    (fun p => -(Q.side * Q.center p)) Q.side (fun x hx => ?_) h
  rw [hcoord x hx]
  change P.coordinate x = (Q.side * (Q.side * ((P.coordinate x).1 -
    Q.center (fun i => x (Fin.castAdd 2 i))) - -(Q.side * Q.center (fun i => x (Fin.castAdd 2 i)))),
    (P.coordinate x).2)
  refine Prod.ext ?_ rfl
  rcases Q.sideSign with hs | hs <;> rw [hs] <;> ring

/-- The positive-center chart of a critical branch restricted to one prepared
cell has a literal chart atlas when the box chart has one.
Source: 09-subdivision.tex:148–206,433–470,746–764. -/
theorem positiveCenterCellPiece_atlas {P : ScalarIdentityPiece A} {B : UniformBoxForm P}
    {n m : ℕ} {θ : ℝ} (C : RegularCriticalBranch P B n θ) {earlier : Fin m → Space (a + 1) → ℝ}
    (F : FullCriticalPreparation C earlier) (cell : OpenClockCell F.partition)
    (hP : P.HasLiteralChartAtlas) : (positiveCenterCellPiece C F cell).HasLiteralChartAtlas := by
  have hM := preparedClock_movingCenter_atlas P hP C.center.value (Or.inl rfl)
    (clockBandDomain P C.center 1) (F.partition.definableCell cell.val) cell.property
    (F.prepared cell.val) (Fin.natAdd (n + 2) (Fin.castAdd m (1 : Fin 5))) (fun x _ => by
      simp [RegularCriticalBranch.preparationData, RegularCriticalBranch.basicPreparationData,
        ClockBandCenter.value, clockBasePoint_eq])
  exact atlas_of_preparedClockPiece_atlas C.positiveCenterPiece _ _ (F.prepared cell.val)
    (positiveCenterCellPiece C F cell) (fun x hx => hx) (fun x _ => rfl) hM

/-- The prepared clock chart of the positive-center chart on one prepared cell
has a literal chart atlas. Source: 09-subdivision.tex:148–206,433–470. -/
theorem positiveCenterPreparedClock_atlas {P : ScalarIdentityPiece A} {B : UniformBoxForm P}
    {n m : ℕ} {θ : ℝ} (C : RegularCriticalBranch P B n θ) {earlier : Fin m → Space (a + 1) → ℝ}
    (F : FullCriticalPreparation C earlier) (cell : OpenClockCell F.partition)
    (hP : P.HasLiteralChartAtlas) :
    (preparedClockPiece C.positiveCenterPiece (F.partition.definableCell cell.val) cell.property
      (F.prepared cell.val)).HasLiteralChartAtlas :=
  preparedClock_movingCenter_atlas P hP C.center.value (Or.inl rfl)
    (clockBandDomain P C.center 1) (F.partition.definableCell cell.val) cell.property
    (F.prepared cell.val) (Fin.natAdd (n + 2) (Fin.castAdd m (1 : Fin 5))) (fun x _ => by
      simp [RegularCriticalBranch.preparationData, RegularCriticalBranch.basicPreparationData,
        ClockBandCenter.value, clockBasePoint_eq])

/-- The prepared inner core of the positive-center chart on one prepared cell
has a literal chart atlas. Source: 09-subdivision.tex:479–555,746–764. -/
theorem positiveCenter_preparedInnerCore_atlas {P : ScalarIdentityPiece A} {B : UniformBoxForm P}
    {n m : ℕ} {θ : ℝ} (C : RegularCriticalBranch P B n θ) {earlier : Fin m → Space (a + 1) → ℝ}
    (F : FullCriticalPreparation C earlier) (cell : OpenClockCell F.partition)
    (hP : P.HasLiteralChartAtlas) (i : Fin (n + 2 + (5 + m)))
    (hne : ∀ p ∈ Hilbert16.Preparation.parameterBase (F.partition.cell cell.val),
      (F.prepared cell.val).coefficient i p ≠ 0) (δ H : ℝ) :
    (preparedInnerCorePiece C.positiveCenterPiece (F.partition.definableCell cell.val)
      cell.property (F.prepared cell.val) i hne δ H).HasLiteralChartAtlas :=
  ScalarIdentityPiece.HasLiteralChartAtlas.mono
    (P := preparedStatePiece C.positiveCenterPiece (F.partition.definableCell cell.val)
      cell.property (F.prepared cell.val) i hne)
    (Q := preparedInnerCorePiece C.positiveCenterPiece (F.partition.definableCell cell.val)
      cell.property (F.prepared cell.val) i hne δ H) (fun _ hx => hx.1) (fun _ _ => rfl)
    (preparedStatePiece_atlas C.positiveCenterPiece _ _ (F.prepared cell.val) i hne
      (positiveCenterPreparedClock_atlas C F cell hP))

/-- Subpieces of the positive signed-near chart over one prepared cell of the
critical branch have literal chart atlases. Source: 09-subdivision.tex:433–470. -/
theorem signedNear_chartAtlasOver_positiveCenterCell {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {n m : ℕ} {θ : ℝ} (C : RegularCriticalBranch P B n θ)
    {earlier : Fin m → Space (a + 1) → ℝ} (F : FullCriticalPreparation C earlier)
    (cell : OpenClockCell F.partition) (hP : P.HasLiteralChartAtlas) (η₀ : ℝ)
    (Q : ScalarIdentityPiece A) (hcoord : Q.coordinate = P.coordinate) :
    (signedNearCenterPiece Q C.center η₀ (stateSign_sign true)).ChartAtlasOver
      (positiveCenterCellPiece C F cell).region := by
  intro X h1 h2 h3
  refine (positiveCenterCellPiece_atlas C F cell hP).mono h2 (fun x hx => ?_)
  rw [h3 x hx, signedNearCenterPiece_coordinate, clockBasePoint_eq_of_coordinate_eq hcoord]
  change _ = C.positiveCenterPiece.coordinate x
  rw [RegularCriticalBranch.positiveCenterPiece_coordinate, hcoord]
  simp [stateSign]

end Hilbert16.ScalarSubdivision

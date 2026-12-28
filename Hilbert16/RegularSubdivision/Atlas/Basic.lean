import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PureStateScaling
import Hilbert16.ScalarSubdivision.PureTimeContact
import Hilbert16.ScalarSubdivision.PureTimeContactCharts
import Hilbert16.ScalarSubdivision.ResonantWeighting
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.ScalarSubdivision.StateBins
import Hilbert16.ScalarSubdivision.StateReflection
import Hilbert16.ScalarSubdivision.StateTranslation
import Hilbert16.TerminalModels.PreparedUnitOperationCover
/-! # Literal chart atlases under the basic chart changes

Restrictions keep the chart; a change of Euler center by a parameter-only
center is an affine clock change; a pure state scaling by a parameter-only
coefficient and a rational clock power is a state scaling.
Source: 09-subdivision.tex:78–105,600–624,746–764.
-/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn PreparedFamily)

variable {d a N : ℕ} {A : PolynomialFieldFamily d a}

theorem restrictScalarPiece_atlas (P : ScalarIdentityPiece A) (U : Set (Space (a + 2)))
    (hsub : U ⊆ P.region)
    (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
    (hdef : GloballySubanalytic U) (hP : P.HasLiteralChartAtlas) :
    (restrictScalarPiece P U hsub hopen hdef).HasLiteralChartAtlas :=
  hP.mono hsub (fun _ _ => rfl)

theorem clockChangePiece_atlas (P : ScalarIdentityPiece A) (c : Space a → ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (D : ClockChangeDomain P c σ)
    (hP : P.HasLiteralChartAtlas) : (clockChangePiece P c hσ D).HasLiteralChartAtlas :=
  hP.of_clock_affine D.subset c σ (fun _ _ => rfl)

theorem preparedClockPiece_atlas (P : ScalarIdentityPiece A) {C : Set (Space (a + 1))}
    (hC : GloballySubanalytic C) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f) (hP : P.HasLiteralChartAtlas) :
    (preparedClockPiece P hC hopen Q).HasLiteralChartAtlas :=
  clockChangePiece_atlas P Q.center Q.sideSign _ hP

theorem pureStateScalingPiece_atlas (P : ScalarIdentityPiece A) (C : Space a → ℝ) (γ : ℚ)
    (hC : GloballySubanalyticOn P.region (fun x => C (fun i => x (Fin.castAdd 2 i))))
    (hne : ∀ x ∈ P.region, C (fun i => x (Fin.castAdd 2 i)) ≠ 0)
    (hP : P.HasLiteralChartAtlas) : (pureStateScalingPiece P C γ hC hne).HasLiteralChartAtlas :=
  ScalarIdentityPiece.HasLiteralChartAtlas.of_state_scaling (P := P)
    (Q := pureStateScalingPiece P C γ hC hne) (fun _ hx => hx) C γ
    (fun x _ => pureStateScalingPiece_coordinate P C γ hC hne x) hP

theorem weightedScalarPiece_atlas (P : ScalarIdentityPiece A) (α : ℚ)
    (hP : P.HasLiteralChartAtlas) : (weightedScalarPiece P α).HasLiteralChartAtlas :=
  pureStateScalingPiece_atlas P _ α _ _ hP

/-- A prepared clock cell of a moving-center chart has a literal chart atlas
when the parent chart has one and the moving center is one of the prepared
functions: the clock shift is parameter-only, and the center is prepared in the
new clock with bounded unit arguments. Source: 09-subdivision.tex:148–206,746–764. -/
theorem preparedClock_movingCenter_atlas (P : ScalarIdentityPiece A)
    (hP : P.HasLiteralChartAtlas) (c : Space a → ℝ → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (D : MovingCenterDomain P c σ) {C : Set (Space (a + 1))}
    (hC : GloballySubanalytic C) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    {f : Fin N → Space (a + 1) → ℝ} (Q : PreparedFamily C f) (k : Fin N)
    (hk : ∀ x ∈ preparedClockRegion (movingCenterPiece P c hσ D) C,
      c (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 = f k (clockBasePoint P x)) :
    (preparedClockPiece (movingCenterPiece P c hσ D) hC hopen Q).HasLiteralChartAtlas := by
  obtain ⟨count, op, hsame, hcover⟩ :=
    Hilbert16.TerminalModels.prepared_unit_operation_cover_proof a N C f Q
  let M := movingCenterPiece P c hσ D
  let R := preparedClockPiece M hC hopen Q
  have hbase : ∀ x, clockBasePoint M x = clockBasePoint P x := fun x => rfl
  have hclock : ∀ x ∈ R.region,
      (R.coordinate x).1 = Q.side * ((P.coordinate x).1 - Q.center (fun i => x (Fin.castAdd 2 i))) :=
    fun x _ => rfl
  refine ScalarIdentityPiece.HasLiteralChartAtlas.of_prepared_center_shift (P := P) (Q := R)
    (fun x hx => D.subset hx.1) Q.center Q.side σ (Q.coefficient k) (Q.exponent k)
    Q.argumentCoefficient Q.argumentExponent (Q.unit k) (op k) (hsame k) ?_ hclock ?_ hP
  · intro x hx
    obtain ⟨l, hl⟩ := hcover k (clockBasePoint M x) hx.2
    refine ⟨l, ?_⟩
    rw [preparedClockPiece_clock M hC hopen Q x hx]
    simpa only [clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last] using hl
  · intro x hx
    have hrep := preparedClockPiece_representation M hC hopen Q k x hx
    rw [hbase, ← hk x hx] at hrep
    change σ * ((P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1) = _
    rw [hrep]

theorem stateTranslationPiece_atlas (P : ScalarIdentityPiece A) (center : ℝ)
    (hP : P.HasLiteralChartAtlas) : (stateTranslationPiece P center).HasLiteralChartAtlas :=
  ScalarIdentityPiece.HasLiteralChartAtlas.of_state_affine (P := P)
    (Q := stateTranslationPiece P center) (fun _ hx => hx) (fun _ => center) 1
    (fun x _ => by
      change P.coordinate x - (0, center) = _
      ext <;> simp) hP

theorem stateBinPiece_atlas (P : ScalarIdentityPiece A) (center δ : ℝ)
    (hP : P.HasLiteralChartAtlas) : (stateBinPiece P center δ).HasLiteralChartAtlas :=
  restrictScalarPiece_atlas P _ _ _ _ hP

theorem centeredStateBinPiece_atlas (P : ScalarIdentityPiece A) (center δ : ℝ)
    (hP : P.HasLiteralChartAtlas) : (centeredStateBinPiece P center δ).HasLiteralChartAtlas :=
  stateTranslationPiece_atlas _ center (stateBinPiece_atlas P center δ hP)

theorem contactClockPiece_atlas (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {c : Space a → ℝ} (hc : GloballySubanalyticOn B c) (η : ℝ)
    (hP : P.HasLiteralChartAtlas) : (contactClockPiece P hc η).HasLiteralChartAtlas :=
  clockChangePiece_atlas P c _ _ hP

theorem pureTimeContactPiece_atlas (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {b : Space a → ℝ} (hb : GloballySubanalyticOn B b) (r : ℚ) (k η : ℝ)
    (hP : P.HasLiteralChartAtlas) : (pureTimeContactPiece P hb r k η).HasLiteralChartAtlas :=
  contactClockPiece_atlas P _ η hP

theorem stateReflectionPiece_atlas (P : ScalarIdentityPiece A)
    (hP : P.HasLiteralChartAtlas) : (stateReflectionPiece P).HasLiteralChartAtlas :=
  ScalarIdentityPiece.HasLiteralChartAtlas.of_state_affine (P := P)
    (Q := stateReflectionPiece P) (fun _ hx => hx) (fun _ => 0) (-1)
    (fun x _ => by
      change stateReflection (P.coordinate x) = _
      ext <;> simp [stateReflection, div_neg]) hP

end Hilbert16.ScalarSubdivision

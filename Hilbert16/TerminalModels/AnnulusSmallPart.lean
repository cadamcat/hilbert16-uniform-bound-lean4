import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame3
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ProfileRegularity
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.AnnulusLater
import Hilbert16.TerminalModels.AnnulusSmallError
/-! # The all-small part of a monomial annulus

Where every generator is below a fixed multiple of the later tolerance, the
annulus is an annulus at the later tolerance, in the same frame: the factor
error and the logarithmic state derivative are linear in the generators.
Source: 09-subdivision.tex:233–254.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The realized generators of an annulus are globally subanalytic on the
piece when the coefficients are. -/
theorem annulusProfile_definable {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hcoef : ∀ j, GloballySubanalyticOn univ (fun p => N.profiles.coefficient j p))
    (j : Fin N.profiles.count) :
    GloballySubanalyticOn P.region (fun x => N.profiles.value (fun i => x (Fin.castAdd 2 i))
      (P.coordinate x).1 (P.coordinate x).2 j) := by
  have ht : GloballySubanalyticOn P.region (fun x => (P.coordinate x).1) := by
    simpa using P.coordinate_definable 0
  have hz : GloballySubanalyticOn P.region (fun x => (P.coordinate x).2) := by
    simpa using P.coordinate_definable 1
  have h1 := scalarParameterFunction_definable P (hcoef j) (fun x _ => Set.mem_univ _)
  have h2 := globallySubanalyticOn_rpow_rat ht (fun x hx => (P.positive_clock x hx).le)
    (N.profiles.clockPower j)
  have h3 := globallySubanalyticOn_rpow_rat hz (fun x hx => (N.positive_state x hx).le)
    (N.profiles.statePower j)
  exact globallySubanalyticOn_mul (globallySubanalyticOn_mul h1 h2) h3

/-- The realized generators are continuous along parameter fibers. -/
theorem annulusProfile_fiber_continuousOn {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : AnnulusForm P ε) (p : Space a) (j : Fin N.profiles.count) :
    ContinuousOn (fun z : Plane => N.profiles.value p
      (P.coordinate (Fin.append p (planeCoordinates z))).1
      (P.coordinate (Fin.append p (planeCoordinates z))).2 j)
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  intro z hz
  have hc := (P.coordinate_analytic p z hz).continuousAt
  have hτ : 0 < (P.coordinate (Fin.append p (planeCoordinates z))).1 := P.positive_clock _ hz
  have hzz : 0 < (P.coordinate (Fin.append p (planeCoordinates z))).2 := by
    have := N.positive_state _ hz
    simpa [Fin.append_left] using this
  have hp : (fun i => (Fin.append p (planeCoordinates z)) (Fin.castAdd 2 i)) = p := by
    funext i; simp [Fin.append_left]
  apply ContinuousAt.continuousWithinAt
  simp only [ScalarProfiles.value]
  refine (continuousAt_const.mul ?_).mul ?_
  · exact (hc.fst).rpow_const (Or.inl hτ.ne')
  · exact (hc.snd).rpow_const (Or.inl hzz.ne')

/-- The part of the annulus where every generator is below `δ`. -/
def annulusSmallRegion {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε) (δ : ℝ) :
    Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ ∀ j, |N.profiles.value (fun i => x (Fin.castAdd 2 i))
    (P.coordinate x).1 (P.coordinate x).2 j| < δ}

theorem annulusSmallRegion_definable {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hcoef : ∀ j, GloballySubanalyticOn univ (fun p => N.profiles.coefficient j p)) (δ : ℝ) :
    GloballySubanalytic (annulusSmallRegion N δ) := by
  have hS : ∀ j, GloballySubanalytic {x | x ∈ P.region ∧
      |N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1
        (P.coordinate x).2 j| < (fun _ => δ) x} := fun j =>
    globallySubanalytic_lt (globallySubanalyticOn_abs (annulusProfile_definable N hcoef j))
      (GloballySubanalyticOn.const P.region_definable δ)
  have h := P.region_definable.inter (globallySubanalytic_forall_fin _ hS)
  convert h using 1
  ext x
  simp only [annulusSmallRegion, mem_setOf_eq, mem_inter_iff]
  constructor
  · rintro ⟨hx, hj⟩; exact ⟨hx, fun j => ⟨hx, hj j⟩⟩
  · rintro ⟨hx, hj⟩; exact ⟨hx, fun j => (hj j).2⟩

theorem annulusSmallRegion_fiber_open {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (δ : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ annulusSmallRegion N δ} := by
  have hj : ∀ j, IsOpen ({z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} ∩
      (fun z : Plane => |N.profiles.value p
        (P.coordinate (Fin.append p (planeCoordinates z))).1
        (P.coordinate (Fin.append p (planeCoordinates z))).2 j|) ⁻¹' Iio δ) := fun j =>
    (annulusProfile_fiber_continuousOn N p j).abs.isOpen_inter_preimage
      (P.region_fiber_open p) isOpen_Iio
  have h := (P.region_fiber_open p).inter (isOpen_iInter_of_finite hj)
  convert h using 1
  ext z
  simp only [annulusSmallRegion, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Iio,
    Fin.append_left]
  constructor
  · rintro ⟨hx, hj⟩; exact ⟨hx, fun j => ⟨hx, hj j⟩⟩
  · rintro ⟨hx, hj⟩; exact ⟨hx, fun j => (hj j).2⟩

/-- The all-small part as a piece. -/
def annulusSmallPiece {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hcoef : ∀ j, GloballySubanalyticOn univ (fun p => N.profiles.coefficient j p)) (δ : ℝ) :
    ScalarIdentityPiece A :=
  restrictScalarPiece P (annulusSmallRegion N δ) (fun _ hx => hx.1)
    (annulusSmallRegion_fiber_open N δ) (annulusSmallRegion_definable N hcoef δ)

/-- The all-small part is an annulus at every later tolerance in any frame
fitting the annulus, once the generators are below `η / K`.
Source: 09-subdivision.tex:233–254. -/
theorem annulus_small_part {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (N : AnnulusForm P ε)
    (hcoef : ∀ j, GloballySubanalyticOn univ (fun p => N.profiles.coefficient j p)) :
    ∃ K : ℝ, 1 < K ∧ ∀ {F : TerminalAnalyticFrame}, N.FitsFrame F → ∀ η : ℝ, 0 < η → η ≤ ε →
      ∃ M : AnnulusForm (annulusSmallPiece N hcoef (η / K)) η, M.FitsFrame F := by
  set B := N.factor.field.bound
  set R := N.factor.radius
  have hB : 0 < B := N.factor.field.bound_positive
  have hR : 0 < R := N.factor.radius_positive
  set S := ∑ j, |(N.profiles.statePower j : ℝ)|
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hT1 : 0 ≤ 4 * B / R * (1 + S) := by positivity
  have hT2 : 0 ≤ 2 * ε / R := by positivity
  refine ⟨4 * B / R * (1 + S) + 2 + 2 * ε / R, by linarith, fun {F} hfit η hη hηε => ?_⟩
  set K := 4 * B / R * (1 + S) + 2 + 2 * ε / R with hK
  have hK0 : 0 < K := by linarith
  set δ := η / K with hδ
  have hδ0 : 0 < δ := div_pos hη hK0
  have hδη : δ ≤ η := div_le_self hη.le (by linarith)
  have hδR : δ ≤ R / 2 := by
    rw [hδ, div_le_iff₀ hK0]
    have h1 : R / 2 * (2 * ε / R) = ε := by field_simp
    have h2 : R / 2 * K = R / 2 * (4 * B / R * (1 + S) + 2) + R / 2 * (2 * ε / R) := by
      rw [hK]; ring
    have h3 : 0 ≤ R / 2 * (4 * B / R * (1 + S) + 2) := by positivity
    linarith
  have hδerr : 4 * B / R * (1 + S) * δ < η := by
    rw [hδ, mul_div_assoc', div_lt_iff₀ hK0]
    have : 4 * B / R * (1 + S) < K := by linarith
    nlinarith
  refine (annulusForm_later (Q := annulusSmallPiece N hcoef δ) hηε (fun _ hx => hx.1) rfl rfl N
    (fun x hx j => ?_) ?_ hfit).imp fun M hM => hM.1
  · exact (hx.2 j).trans_le hδη
  · intro x hx
    have hxP : x ∈ P.region := hx.1
    obtain ⟨-, hroom, -⟩ := N.bounds x hxP
    have hXn : ‖N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1
        (P.coordinate x).2‖ < δ := (pi_norm_lt_iff hδ0).2 fun j => by
      simpa [Real.norm_eq_abs] using hx.2 j
    have h := annulus_error_le N.factor.field N.factor.center hR N.factor.larger_room
      (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
      (N.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 (P.coordinate x).2)
      hroom (N.normalized _) (hXn.trans_le hδR) (fun j => (N.profiles.statePower j : ℝ))
    have h2 : 4 * B / R * (1 + S) * ‖N.profiles.value (fun i => x (Fin.castAdd 2 i))
        (P.coordinate x).1 (P.coordinate x).2‖ ≤ 4 * B / R * (1 + S) * δ :=
      mul_le_mul_of_nonneg_left hXn.le (by positivity)
    exact lt_of_le_of_lt (h.trans h2) hδerr

end Hilbert16.TerminalModels

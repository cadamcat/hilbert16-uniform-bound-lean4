import Hilbert16.Blueprint.Controls
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalModels.AnnulusLater
import Hilbert16.TerminalModels.AnnulusSmallError
import Hilbert16.ScalarSubdivision.ProfileRegularity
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

end Hilbert16.TerminalModels

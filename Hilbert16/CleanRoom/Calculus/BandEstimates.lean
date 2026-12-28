import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
import Hilbert16.CleanRoom.Calculus.ColumnGeometry
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.PreparedContourRegime
import Hilbert16.CleanRoom.Calculus.PreparedNativeContour
import Hilbert16.CleanRoom.Calculus.TrialPathEstimates
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
/-! # Path estimates of determinations which depend on the band

The real estimates of a path do not depend on the determination, and the angular ones read one band at a time. Path
estimates with common constants for the determinations of the single bands are path estimates for all of them.
Source: `02-flags.tex:352–407,581–597`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} {N : ℕ} {width start : ℝ}

/-- Path estimates with common constants for the determinations of the single bands.
Source: `02-flags.tex:352–407`. -/
theorem exists_bandPathEstimates {D : Bool → Fin m → BandDetermination P} {C : ℝ} {p : ℕ} {error : VanishingModulus}
    {exceptional : ℕ → VanishingModulus}
    (H : ∀ sign j, ∃ H : PathEstimates P (fun _ _ => D sign j) N width start, H.constant = C ∧ H.polylogPower = p ∧
      H.error = error ∧ H.exceptional_error = exceptional) :
    ∃ H : PathEstimates P D N width start, H.constant = C ∧ H.polylogPower = p ∧ H.error = error ∧
      H.exceptional_error = exceptional := by
  choose E const poly err exc using H
  let j₀ := P.smallestNode
  let E₀ := E true j₀
  refine ⟨{
    path_domain := E₀.path_domain
    determination_domain := fun sign j => (E sign j).determination_domain sign j
    constant := C
    constant_positive := const true j₀ ▸ E₀.constant_positive
    polylogPower := p
    error := error
    positive := E₀.positive
    diverges := E₀.diverges
    rate_diverges := E₀.rate_diverges
    gap_diverges := E₀.gap_diverges
    first_bounds := by simpa only [E₀, const, poly] using E₀.first_bounds
    gaps := by simpa only [E₀, const, poly] using E₀.gaps
    rate_order := E₀.rate_order
    adjacent_speed := by simpa only [E₀, const] using E₀.adjacent_speed
    jets := by simpa only [E₀, const, poly] using E₀.jets
    gap_jets := by simpa only [E₀, const, poly] using E₀.gap_jets
    second_small := by simpa only [E₀, err] using E₀.second_small
    angular_real := fun sign j i z ji hz => by simpa only [err] using (E sign j).angular_real sign j i z ji hz
    angular_imaginary := fun sign j i z ji hz => by simpa only [err] using (E sign j).angular_imaginary sign j i z ji hz
    angular_gap := fun sign j i l z ji il hz => by simpa only [err] using (E sign j).angular_gap sign j i l z ji il hz
    angular_speed := fun sign j i z ji hz => by simpa only [err] using (E sign j).angular_speed sign j i z ji hz
    vertical_real_speed := fun sign j i z ji hz => by
      simpa only [err] using (E sign j).vertical_real_speed sign j i z ji hz
    vertical_jets := fun sign j i r z ji h₁ h₂ hz => by
      simpa only [const, poly] using (E sign j).vertical_jets sign j i r z ji h₁ h₂ hz
    vertical_gap_jets := fun sign j i l r z ji il h₁ h₂ hz => by
      simpa only [const, poly] using (E sign j).vertical_gap_jets sign j i l r z ji il h₁ h₂ hz
    free_jets := by simpa only [E₀, const] using E₀.free_jets
    exceptional_error := exceptional
    exceptional := by simpa only [E₀, const, exc] using E₀.exceptional
    exceptional_speed := by simpa only [E₀, const] using E₀.exceptional_speed
    horizontal_phase := fun sign j => (E sign j).horizontal_phase sign j }, rfl, rfl, rfl, rfl⟩

/-- Regular determinations at the columns of one path. A determination with a background close to the regular one has
path estimates with the constants of the contour settings. Source: `02-flags.tex:352–407,581–634`; `04-calculus.tex:46–77`. -/
structure RegularColumns (c : ContourSettings m) (P : FreePath F) (D₀ : BandDetermination P) (N : ℕ) (start e M width : ℝ) where
  whole : P.domain = univ
  domain : D₀.domain = univ
  smooth : ContDiff ℝ (⊤ : ℕ∞) D₀.background
  error : VanishingModulus
  exceptional : ℕ → VanishingModulus
  gap : VanishingModulus
  small : ∀ u, start < u → (nativeContourError error (exceptional 8) gap).value u ≤ 1 / 100
  trial : ∀ u, start < u → TrialBackground P D₀ u M width
  defect : ∀ i, ∃ c : ℝ, ∀ z ∈ {z : ℂ | start < z.re ∧ |z.im| < width},
    ‖fderiv ℝ (fun w => D₀.background w i) z 1 + Complex.I * fderiv ℝ (fun w => D₀.background w i) z Complex.I‖ ≤ c * |z.im|
  serve : ∀ D : BandDetermination P, (∀ u, start < u → TrialBackground P D u (M + e) width) →
    (∀ i, ∃ c : ℝ, ∀ z ∈ {z : ℂ | start < z.re ∧ |z.im| < width},
      ‖fderiv ℝ (fun w => D.background w i) z 1 + Complex.I * fderiv ℝ (fun w => D.background w i) z Complex.I‖ ≤ c * |z.im|) →
    ∃ H : PathEstimates P (fun _ _ => D) N 4 start, H.constant = c.constant ∧ H.polylogPower = c.polylog ∧
      H.error = error ∧ H.exceptional_error = exceptional
  regime : ∀ {D : Bool → Fin m → BandDetermination P} (H : PathEstimates P D N 4 start), H.error = error →
    ∀ u, start < u → Regime H c.constant c.polylog c.weight c.least u
  ratio : ∀ u, start < u → ∀ i j, i < j →
    gapRatio c.constant c.polylog (P.referenceLog i u - P.referenceLog j u) ≤ gap.value u

namespace RegularColumns

variable {c : ContourSettings m} {D₀ : BandDetermination P} {e M : ℝ}

/-- The contour error of regular columns. -/
def contourError (X : RegularColumns c P D₀ N start e M width) : VanishingModulus :=
  nativeContourError X.error (X.exceptional 8) X.gap

theorem angular_small (X : RegularColumns c P D₀ N start e M width) {u : ℝ} (hu : start < u) :
    X.error.value u ≤ 1 / 100 := by
  have h := X.small u hu
  change X.error.value u + (X.exceptional 8).value u + X.gap.value u ≤ 1 / 100 at h
  linarith only [h, (X.exceptional 8).nonnegative u, X.gap.nonnegative u]

/-- The errors of a setup over regular columns are controlled by the contour error. -/
theorem control (X : RegularColumns c P D₀ N start e M width) {c' : ContourSettings m} {D : Bool → Fin m → BandDetermination P}
    (H : PathEstimates P D N 4 start) (err : H.error = X.error) (exc : H.exceptional_error = X.exceptional)
    (const : H.constant ≤ c'.constant) (poly : H.polylogPower ≤ c'.polylog)
    (regime : ∀ u, start < u → Regime H c'.constant c'.polylog c'.weight c'.least u) (sameC : c'.constant = c.constant)
    (sameP : c'.polylog = c.polylog) : ErrorControl (c'.setup H const poly regime) X.contourError where
  angular u _ := by
    rw [err]
    change X.error.value u ≤ X.error.value u + (X.exceptional 8).value u + X.gap.value u
    linarith only [(X.exceptional 8).nonnegative u, X.gap.nonnegative u]
  exceptional u _ := by
    rw [exc]
    change (X.exceptional 8).value u ≤ X.error.value u + (X.exceptional 8).value u + X.gap.value u
    linarith only [X.error.nonnegative u, X.gap.nonnegative u]
  ratio u hu i l il := by
    change gapRatio c'.constant c'.polylog _ ≤ X.error.value u + (X.exceptional 8).value u + X.gap.value u
    rw [sameC, sameP]
    linarith only [X.ratio u hu i l il, X.error.nonnegative u, (X.exceptional 8).nonnegative u]

end RegularColumns

#print axioms exists_bandPathEstimates
#print axioms RegularColumns.control

end Hilbert16.CleanRoom

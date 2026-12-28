import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.BoundedRows
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Compat
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
/-! # Far columns of a path with estimates

A path with estimates has rates and reference logarithms beyond any level from some column on, and a path whose real
backgrounds are bounded has row bounds from some column on.
Source: `02-flags.tex:288–336,409–505`; `03-separation.tex:114–147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours Hilbert16.PackageProofs.UniformContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} {D : Bool → Fin m → BandDetermination P} {N : ℕ}
  {width start : ℝ}

/-- A property eventually true along the columns holds beyond some column. -/
theorem exists_beyond_of_eventually {p : ℝ → Prop} (h : ∀ᶠ u in atTop, p u) : ∃ s₀ : ℝ, ∀ u, s₀ < u → p u := by
  obtain ⟨s₀, hs⟩ := eventually_atTop.mp h
  exact ⟨s₀, fun u hu => hs u hu.le⟩

theorem estimates_eventually_rates (H : PathEstimatesBase P D N width start) (x : ℝ) :
    ∀ᶠ u in atTop, ∀ i, x ≤ P.rate i u :=
  eventually_all.mpr fun i => (H.rate_diverges i).eventually_ge_atTop x

theorem estimates_eventually_refs (H : PathEstimatesBase P D N width start) (y : ℝ) :
    ∀ᶠ u in atTop, ∀ i, y ≤ P.referenceLog i u :=
  eventually_all.mpr fun i => (H.diverges i).eventually_ge_atTop y

theorem estimates_eventually_gaps (H : PathEstimatesBase P D N width start) (y : ℝ) :
    ∀ᶠ u in atTop, ∀ i l : Fin m, i < l → y ≤ P.referenceLog i u - P.referenceLog l u :=
  eventually_all.mpr fun i => eventually_all.mpr fun l => by
    by_cases h : i < l
    · filter_upwards [(H.gap_diverges i l h).eventually_ge_atTop y] with u hu _
      exact hu
    · exact Eventually.of_forall fun u hil => absurd hil h

/-- Rates beyond every level from some column on. -/
theorem estimates_rates_beyond (H : PathEstimatesBase P D N width start) :
    ∀ x : ℝ, ∃ s₀, ∀ u, s₀ < u → ∀ i, x ≤ P.rate i u :=
  fun x => exists_beyond_of_eventually (estimates_eventually_rates H x)

/-- Reference logarithms beyond every level from some column on. -/
theorem estimates_refs_beyond (H : PathEstimatesBase P D N width start) :
    ∀ y : ℝ, ∃ s₀, ∀ u, s₀ < u → ∀ i, y ≤ P.referenceLog i u :=
  fun y => exists_beyond_of_eventually (estimates_eventually_refs H y)

/-- Row bounds from some column on, for real backgrounds bounded from some column on. -/
theorem estimates_rows_beyond (H : PathEstimatesBase P D N width start) {M s₁ : ℝ}
    (bounded : ∀ u, s₁ < u → ∀ i, |P.referenceBackground u i| ≤ M) :
    ∃ s₀, ∀ u, s₀ < u → RowBounds F P (rowConst F) u := by
  obtain ⟨X, rows⟩ := exists_rowFloor F
  refine exists_beyond_of_eventually ?_
  filter_upwards [eventually_gt_atTop P.start, eventually_gt_atTop s₁, estimates_eventually_gaps H (rowGap F),
    estimates_eventually_refs H (max X (rowLevel F M))] with u past late gaps levels
  exact rows P u M past (bounded u late) gaps levels

end Hilbert16.CleanRoom

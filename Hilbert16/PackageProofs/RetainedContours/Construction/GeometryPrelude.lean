import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.FirstLower
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# Assembly of the angular geometry

From the standing setup, a compatibility of consecutive band determinations,
a common start and an error modulus dominating the angular errors and the
explicit gap ratios, we assemble the quantitative angular geometry and the
contour construction for one finite request.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

theorem poly_mono {A B x : ℝ} {p q : ℕ} (hA : 0 ≤ A) (hAB : A ≤ B) (hpq : p ≤ q) (hx : 1 ≤ x) :
    A * x * (1 + Real.log x) ^ p ≤ B * x * (1 + Real.log x) ^ q := by
  have h1 : (1 + Real.log x) ^ p ≤ (1 + Real.log x) ^ q := plg_mono_pow hpq hx
  have h0 : 0 ≤ (1 + Real.log x) ^ p := by have := Real.log_nonneg hx; positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right hAB (by linarith)) h1 h0
    (mul_nonneg (le_trans hA hAB) (by linarith))

/-- Hypotheses on the error modulus of the geometry. -/
structure ErrorControl (T : Setup H) (E : VanishingModulus) : Prop where
  angular : ∀ u, T.S0 < u → H.error.value u ≤ E.value u
  exceptional : ∀ u, T.S0 < u → (H.exceptional_error 8).value u ≤ E.value u
  ratio : ∀ u, T.S0 < u → ∀ i l : Fin m, i < l →
    gapRatio T.C T.Pw (P.referenceLog i u - P.referenceLog l u) ≤ E.value u

namespace Setup

variable {T : Setup H}

/-- Points of a room, in coordinates. -/
theorem room_point (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S) {σ : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ (T.room hc hS σ j).domain) :
    z = atHeight σ z.re (signedHeight σ z) ∧ T.S0 < z.re ∧
      |signedHeight σ z| ≤ 2 / P.rate j z.re ∧
      z ∈ angularRange P j width start := by
  obtain ⟨-, hu0, -, -, hIn⟩ := mem_room hc hS hz
  have hta := hIn.habs T hu0
  have hz' := (atHeight_signedHeight σ z).symm
  refine ⟨hz', hu0, hta, ?_⟩
  rw [hz', mem_angularRange_atHeight]
  exact ⟨T.start_lt hu0, in_range (T.reg hu0) T.hw hta⟩

theorem enteringExceptional_nonneg (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · unfold FreePath.exceptional
    split
    · norm_num
    · rename_i x hx
      have := P.uncapped_positive _ x hx
      exact Real.log_nonneg (by linarith)
  · exact le_refl 0

theorem Cg_ge4 (T : Setup H) : 4 ≤ T.Cg := by linarith [T.Cg_ge.1]

theorem HC_le_Cg (T : Setup H) : H.constant ≤ T.Cg := T.hC.trans T.Cg_ge.2.1

theorem HC_pos : 0 < H.constant := H.constant_positive

end Setup

end Hilbert16.PackageProofs.RetainedContours

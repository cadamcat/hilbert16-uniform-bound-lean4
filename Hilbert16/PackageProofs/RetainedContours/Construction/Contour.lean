import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Exponential
import Hilbert16.PackageProofs.RetainedContours.Construction.Geometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEst
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# The contour construction for one finite request

The assembled geometry retains the given band determinations, starts after
the estimate start, stays in the broad angular ranges, and satisfies the
good-contour comparisons and the eventual absorption of fixed derivative
losses.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

/-- Polynomials are eventually dominated by the exponential. -/
theorem eventually_lin_poly_le_exp (C : ℝ) :
    ∀ᶠ x in atTop, C * x * (1 + x) ^ 8 ≤ Real.exp x := by
  filter_upwards [Hilbert16.PackageProofs.RetainedContours.eventually_poly_le_exp |C| 9,
    eventually_ge_atTop (0 : ℝ)] with x hx hx0
  have h1 : C * x * (1 + x) ^ 8 ≤ |C| * (1 + x) ^ 9 := by
    have h2 : C * x ≤ |C| * (1 + x) := by
      have := le_abs_self C
      have : |C| * x ≤ |C| * (1 + x) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
      nlinarith [abs_nonneg C]
    calc C * x * (1 + x) ^ 8 ≤ |C| * (1 + x) * (1 + x) ^ 8 :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = |C| * (1 + x) ^ 9 := by ring
  linarith

namespace Setup

variable {T : Setup H}

/-- The contour construction for one finite request. -/
def contour (T : Setup H) (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    (hSP : P.start ≤ S)
    (hdom : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w)
    (E : VanishingModulus) (hE : ErrorControl T E) (A : ℝ) (hA : A ≤ T.w)
    (epsilonCeiling : Fin m → ℝ) (hεc : ∀ j, T.ε j ≤ epsilonCeiling j)
    (hεeq : ∀ j, epsilonCeiling j ≤ 1 / 2 → T.ε j = epsilonCeiling j) :
    ContourConstruction H A T.K epsilonCeiling where
  geometry := T.geometry hc hS hSP hdom E hE
  determination := fun _ _ => rfl
  starts := fun σ j => le_trans T.hS0 hS.le
  broad_range := fun σ j z hz => (room_point hc hS hz).2.2.2
  epsilon_bound := hεc
  epsilon_eq := hεeq
  side_weight := hA
  side_power := rfl
  order := le_refl N
  good_lower := fun σ j u hu => by
    have hu' : S < u := hu
    show T.ε j * P.joinCost j u / T.Cg ≤
      ((D σ j).scale j (atHeight σ u (frz (T.good σ j) S u))).re
    rw [frz_of_le hu'.le]
    exact T.good_lower σ j (hS.trans hu')
  good_later := fun σ j i u hji hu => by
    have hu' : S < u := hu
    show P.scale i u * (T.ε j + P.rate j u - P.rate i u) / P.rate j u / T.Cg ≤
        ((D σ j).scale i (atHeight σ u (frz (T.good σ j) S u))).re ∧
      ((D σ j).scale i (atHeight σ u (frz (T.good σ j) S u))).re ≤
        T.Cg * (P.scale i u * (T.ε j + P.rate j u - P.rate i u) / P.rate j u)
    rw [frz_of_le hu'.le]
    exact T.good_later σ hji (hS.trans hu')
  derivative_absorption := fun loss decay hdecay σ j i hji => by
    have hf := H.diverges j
    have h1 := hf.eventually (eventually_lin_poly_le_exp (loss / decay))
    filter_upwards [h1, eventually_gt_atTop S] with u hu hSu z hz hzu
    have hu0 := hS.trans hSu
    have hR := T.reg hu0
    have hIn := (mem_room hc hS (show z ∈ (T.room hc hS σ j).domain from hz)).2.2.2.2
    rw [hzu] at hIn
    have hret := T.retained σ (le_refl j) hu0 hIn
    have hz' : z = atHeight σ u (signedHeight σ z) := by
      rw [← hzu]; exact (atHeight_signedHeight σ z).symm
    have hfj := hR.f_ge j
    have hfi := hR.f_ge i
    have hfij := hR.ref_le hji
    rw [hz']
    show loss * P.referenceLog i u ≤ decay * ((D σ j).scale j (atHeight σ u (signedHeight σ z))).re
    have hpos : 0 < (1 + P.referenceLog j u) ^ 8 := by positivity
    -- `loss f_i ≤ decay e^{f_j}/(1+f_j)^8`
    have key : loss * P.referenceLog i u ≤
        decay * (Real.exp (P.referenceLog j u) / (1 + P.referenceLog j u) ^ 8) := by
      rw [mul_div_assoc', le_div_iff₀ hpos]
      have h2 : loss / decay * P.referenceLog j u * (1 + P.referenceLog j u) ^ 8 * decay ≤
          Real.exp (P.referenceLog j u) * decay := mul_le_mul_of_nonneg_right hu hdecay.le
      have h3 : loss / decay * P.referenceLog j u * (1 + P.referenceLog j u) ^ 8 * decay =
          loss * P.referenceLog j u * (1 + P.referenceLog j u) ^ 8 := by
        field_simp
      rw [h3] at h2
      rcases le_or_gt loss 0 with hl | hl
      · have : loss * P.referenceLog i u * (1 + P.referenceLog j u) ^ 8 ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hl (show 0 ≤ P.referenceLog i u by linarith)
          exact mul_nonpos_of_nonpos_of_nonneg this hpos.le
        have : 0 ≤ decay * Real.exp (P.referenceLog j u) := by positivity
        linarith
      · have : loss * P.referenceLog i u * (1 + P.referenceLog j u) ^ 8 ≤
            loss * P.referenceLog j u * (1 + P.referenceLog j u) ^ 8 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfij hl.le) hpos.le
        linarith
    exact key.trans (mul_le_mul_of_nonneg_left hret hdecay.le)

end Setup

end Hilbert16.PackageProofs.RetainedContours

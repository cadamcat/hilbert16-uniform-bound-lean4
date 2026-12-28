import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEst
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart3
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.Trig
/-!
# Nesting of consecutive rooms

The room of band `j` ends before the collar of band `j+1` begins, provided the
phase of node `j+1` in the determination of band `j` is not much smaller than
in its own determination. The rate gap `Λⱼ - Λⱼ₊₁` then moves the phase of `j`
past the vertical direction before the next good contour.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start}

/-- Compatibility of consecutive band determinations: the determination of band `j`
does not lower the phase of node `j+1` by more than a quarter of the rate gap. -/
def BandCompatible (H : PathEstimates P D N width start) (S0 : ℝ) : Prop :=
  ∀ (σ : Bool) (j : Fin m) (h : j.val + 1 < m) (u : ℝ), S0 < u → ∀ t, 0 ≤ t →
    t ≤ 2 / P.rate j u →
    th (D σ ⟨j.val + 1, h⟩) σ ⟨j.val + 1, h⟩ u t ≤
      th (D σ j) σ ⟨j.val + 1, h⟩ u t + t * (P.rate j u - P.rate ⟨j.val + 1, h⟩ u) / 4

namespace Setup

variable (T : Setup H)

/-- The upper boundary of band `j` lies below the collar of band `j+1`. -/
theorem upr_le_next (hc : BandCompatible H T.S0) (σ : Bool) (j : Fin m) (h : j.val + 1 < m)
    {u : ℝ} (hu : T.S0 < u) :
    T.upr σ j u ≤ T.good σ ⟨j.val + 1, h⟩ u - T.cw ⟨j.val + 1, h⟩ u := by
  set j' : Fin m := ⟨j.val + 1, h⟩ with hj'
  have hjj' : j < j' := by simp [hj', Fin.lt_def]
  have hR := T.reg hu
  set s := T.good σ j' u - T.cw j' u with hs
  have hup := (T.lroot_spec σ j 3 hu).2.1
  rcases le_or_gt (2 / P.rate j u) s with h2 | h2
  · unfold upr; linarith
  have hfs := T.fringe_start σ j' hu
  have hΛ' := hR.rate_pos' j'
  have hΛ := hR.rate_pos' j
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hfs
  have hsa : |s| ≤ 2 / P.rate j u := by rw [abs_of_pos hs0]; exact h2.le
  have hga' := (T.good_bounds σ j' hu)
  have hcw' := T.cw_pos j' hu
  have hsa' : |s| ≤ 2 / P.rate j' u := by
    rw [abs_of_pos hs0]; linarith [hga'.2]
  have he := T.err_le hu
  have he0 := H.error.nonnegative u
  -- phase of `j'` in its own band at `s`
  have hθ' : Real.pi / 2 - (19 / 10) * T.ε j' / P.rate j' u ≤ th (D σ j') σ j' u s := by
    have hgd := T.abs_lroot_le σ j' 0 hu
    have hd := th_diff_bounds hR T.hw σ (le_refl j') (show s ≤ T.good σ j' u by linarith) hsa' hgd
    have hθg := (T.lroot_spec σ j' 0 hu).2.2
    have hl := (pi_div_two_sub_arccos (T.level_pos hu j' 0).le
      (by linarith [T.level_le hu j' 0])).2
    unfold good at hd
    rw [hθg] at hd
    have hgs : T.lroot σ j' 0 u - s = T.cw j' u := by rw [hs]; unfold good; ring
    rw [hgs] at hd
    have hcwv : (1 + H.error.value u) * P.rate j' u * T.cw j' u ≤ (101 / 400) * T.ε j' / P.rate j' u := by
      unfold cw
      have : (1 + H.error.value u) * P.rate j' u * (T.ε j' / (4 * P.rate j' u ^ 2)) =
          (1 + H.error.value u) * T.ε j' / (4 * P.rate j' u) := by field_simp
      rw [this, div_le_div_iff₀ (by positivity) hΛ']
      have hεΛ : 0 < T.ε j' * P.rate j' u := mul_pos (T.ε_pos j') hΛ'
      have := mul_le_mul_of_nonneg_right (show H.error.value u ≤ 1 / 100 from he) hεΛ.le
      nlinarith
    have hlev : T.level j' 0 u = T.ε j' / P.rate j' u := rfl
    rw [hlev] at hl hd
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have : Real.pi / 2 * (T.ε j' / P.rate j' u) ≤ (158 / 100) * T.ε j' / P.rate j' u := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hΛ']; nlinarith [T.ε_pos j']
    have h19 : (158 / 100) * T.ε j' / P.rate j' u + (101 / 400) * T.ε j' / P.rate j' u ≤
        (19 / 10) * T.ε j' / P.rate j' u := by
      rw [← add_div, div_le_div_iff_of_pos_right hΛ']; nlinarith [T.ε_pos j']
    linarith [hd.2]
  -- phase of `j` in band `j` at `s`
  have hgap := th_gap_close H σ (le_refl j) hjj' hR.start_lt (in_range hR T.hw hsa)
  rw [abs_of_pos hs0] at hgap
  have hgl : s * (P.rate j u - P.rate j' u) * (99 / 100) ≤
      th (D σ j) σ j u s - th (D σ j) σ j' u s := by
    have hd : 0 ≤ P.rate j u - P.rate j' u := by linarith [hR.rate_lt hjj']
    have := mul_le_mul_of_nonneg_right he (mul_nonneg hs0.le hd)
    nlinarith [(abs_le.1 hgap).1]
  have hcomp := hc σ j h u hu s hs0.le h2.le
  -- the rate gap is large
  have hΔ : 5 ≤ P.rate j u - P.rate j' u := by
    have := hR.gap_rate_lower hjj'; have := hR.gap_ge hjj'; linarith
  have hsl : (98 / 100) / P.rate j' u ≤ s := hfs
  have hkey : (98 / 100) / P.rate j' u * (P.rate j u - P.rate j' u) * (74 / 100) ≤
      s * (P.rate j u - P.rate j' u) * (74 / 100) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsl (by linarith)) (by norm_num)
  have hε' := hR.join_le_gap T.hC T.hP T.hwt (T.hε j').2 hjj'
  have hΔ' := hR.gap_rate_lower hjj'
  have hbig : (19 / 10) * T.ε j' / P.rate j' u <
      (98 / 100) / P.rate j' u * (P.rate j u - P.rate j' u) * (74 / 100) := by
    have e1 : (98 / 100) / P.rate j' u * (P.rate j u - P.rate j' u) * (74 / 100) =
        ((98 / 100) * (P.rate j u - P.rate j' u) * (74 / 100)) / P.rate j' u := by ring
    rw [e1, div_lt_div_iff_of_pos_right hΛ']
    nlinarith
  have hθj : Real.pi / 2 < th (D σ j) σ j u s := by
    have : th (D σ j) σ j u s ≥ th (D σ j') σ j' u s + s * (P.rate j u - P.rate j' u) * (74 / 100) := by
      nlinarith
    linarith
  -- compare with the upper boundary
  have hθu : th (D σ j) σ j u (T.upr σ j u) < Real.pi / 2 := by
    unfold upr; rw [(T.lroot_spec σ j 3 hu).2.2]; exact T.arccos_level_le_pi_div_two hu j 3
  have := (T.th_lt_iff hu σ (le_refl j) (T.abs_lroot_le σ j 3 hu) hsa).1 (by unfold upr at hθu; linarith)
  unfold upr; linarith

/-- The side of band `j` and its width lie below the collar of band `j+1`. -/
theorem nested (hc : BandCompatible H T.S0) (σ : Bool) (j : Fin m) (h : j.val + 1 < m)
    {u : ℝ} (hu : T.S0 < u) :
    T.side σ j u + T.sw j u < T.good σ ⟨j.val + 1, h⟩ u - T.cw ⟨j.val + 1, h⟩ u := by
  have h1 := (T.side_spec σ j hu).2.1
  have h2 := T.v2_add_sw σ j hu
  have h3 := T.upr_le_next hc σ j h hu
  linarith

end Setup

end Hilbert16.PackageProofs.RetainedContours

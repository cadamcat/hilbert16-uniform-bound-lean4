import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.GluedGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.Room
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.SideDeriv
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.Trig
/-! # Contours of a determination which is known near each column

The contours at one real column depend on the logarithms near the room of this column alone. When every column has
regular path estimates for some determination which agrees with a given one near the rooms of all neighbouring
columns, the contours move continuously with the column, and the given determination has an angular geometry.
Source: `02-flags.tex:581–697`; `03-separation.tex:114–147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped Topology

/-- The constants of a contour request. The bounds of the joins against the least one replace a bound by one half.
Source: `02-flags.tex:581–634`. -/
structure ContourSettings (m : ℕ) where
  constant : ℝ
  polylog : ℕ
  weight : ℝ
  power : ℝ
  join : Fin m → ℝ
  least : ℝ
  weight_large : 2 ≤ weight
  power_lower : 2 ≤ power
  power_upper : power ≤ 4
  least_positive : 0 < least
  least_small : least ≤ 1 / 2
  joins : ∀ j, least ≤ join j ∧ 4 * join j * least ≤ 1

section Setups

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} {D : Bool → Fin m → BandDetermination P} {N : ℕ} {start : ℝ}

/-- The contour setup of path estimates in the regime of the settings from their start on. -/
def ContourSettings.setup (c : ContourSettings m) (H : PathEstimates P D N 4 start) (const : H.constant ≤ c.constant)
    (poly : H.polylogPower ≤ c.polylog)
    (regime : ∀ u, start < u → Regime H c.constant c.polylog c.weight c.least u) : Setup H where
  C := c.constant
  Pw := c.polylog
  w := c.weight
  K := c.power
  ε := c.join
  εmin := c.least
  S0 := start
  hC := const
  hP := poly
  hw := le_rfl
  hwt := c.weight_large
  hK2 := c.power_lower
  hK4 := c.power_upper
  hεmin := c.least_positive
  hεh := c.least_small
  hε := c.joins
  hS0 := le_rfl
  regime := regime

variable {width : ℝ} {H : PathEstimates P D N width start}

/-- Beyond the vertical window there is room for twice the side width. Source: `02-flags.tex:597–634`. -/
theorem setup_upper_room (T : Setup H) (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.lroot σ j 2 u + 2 * T.sw j u < T.upr σ j u := by
  have hR := T.reg hu
  have hlt := T.lroot_lt σ j (show (2 : Fin 4) < 3 by decide) hu
  have hd := (th_diff_bounds hR T.hw σ (le_refl j) hlt.le (T.abs_lroot_le σ j 2 hu)
    (T.abs_lroot_le σ j 3 hu)).2
  rw [(T.lroot_spec σ j 3 hu).2.2, (T.lroot_spec σ j 2 hu).2.2] at hd
  have hac := arccos_sub_arccos (T.level_pos hu j 3).le (T.level_bounds hu j).2.1.le
    (by linarith [T.level_le hu j 2])
  have hΛ := T.rate_ge_50 hu j
  have he := T.err_le hu
  have hf := hR.f_ge j
  have hp := T.fpow_pos hu j
  set Fk := P.referenceLog j u ^ (T.K + 1) with hFk
  have hlev : T.level j 2 u - T.level j 3 u = 1 / (64 * Fk) := by
    simp only [Setup.level]; rw [← hFk]; field_simp; ring
  rw [hlev] at hac
  have hgap : 1 / (64 * Fk) ≤ (101 / 100) * P.rate j u * (T.lroot σ j 3 u - T.lroot σ j 2 u) := by
    have := mul_le_mul_of_nonneg_right (show 1 + H.error.value u ≤ 101 / 100 by linarith)
      (mul_nonneg (by linarith : (0:ℝ) ≤ P.rate j u) (sub_nonneg.2 hlt.le))
    nlinarith
  have hF5 : Fk ≤ (1 + P.referenceLog j u) ^ 5 := by
    have h1 : Fk ≤ P.referenceLog j u ^ (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [T.hK4])
    have h2 : P.referenceLog j u ^ (5 : ℝ) = P.referenceLog j u ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h2] at h1
    exact h1.trans (pow_le_pow_left₀ (by linarith) (by linarith) 5)
  have hCg := T.Cg_ge.1
  have hsw : T.sw j u ≤ 1 / (100 * P.rate j u * (1 + P.referenceLog j u) ^ 8) := by
    unfold Setup.sw
    apply one_div_le_one_div_of_le (by positivity)
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCg (by linarith)) (by positivity)
  have h58 : (1 + P.referenceLog j u) ^ 5 * 2 ≤ (1 + P.referenceLog j u) ^ 8 := by
    have h1 : (2 : ℝ) ≤ (1 + P.referenceLog j u) ^ 3 := by
      have : (1 : ℝ) ≤ 1 + P.referenceLog j u := by linarith
      have := le_self_pow₀ this (show (3 : ℕ) ≠ 0 by norm_num)
      linarith
    calc (1 + P.referenceLog j u) ^ 5 * 2 ≤ (1 + P.referenceLog j u) ^ 5 *
          (1 + P.referenceLog j u) ^ 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + P.referenceLog j u) ^ 8 := by ring
  have hΛ0 : 0 < P.rate j u := by linarith
  have h1 : T.lroot σ j 3 u - T.lroot σ j 2 u ≥ 1 / (64 * Fk) / ((101 / 100) * P.rate j u) := by
    rw [ge_iff_le, div_le_iff₀ (by positivity)]; linarith
  have h2 : 1 / (50 * P.rate j u * (1 + P.referenceLog j u) ^ 8) <
      1 / (64 * Fk) / ((101 / 100) * P.rate j u) := by
    rw [div_div, one_div_lt_one_div (by positivity) (by positivity)]
    have a := mul_le_mul_of_nonneg_left hF5 (show (0:ℝ) ≤ 65 * P.rate j u by positivity)
    have b := mul_le_mul_of_nonneg_left h58 (show (0:ℝ) ≤ 65 / 2 * P.rate j u by positivity)
    have c : 0 < P.rate j u * Fk := by positivity
    have d : 0 < P.rate j u * (1 + P.referenceLog j u) ^ 8 := by positivity
    nlinarith
  have h3 : 2 * (1 / (100 * P.rate j u * (1 + P.referenceLog j u) ^ 8)) =
      1 / (50 * P.rate j u * (1 + P.referenceLog j u) ^ 8) := by field_simp; norm_num
  unfold Setup.upr
  linarith

variable {D' : Bool → Fin m → BandDetermination P} {H' : PathEstimates P D' N width start}

/-- Two setups with one level have one level curve at a column where their phases agree on it. -/
theorem levelRoot_congr (T : Setup H) (T' : Setup H') (σ : Bool) (j : Fin m) (l : Fin 4) {u : ℝ} (hu : T.S0 < u)
    (hu' : T'.S0 < u) (level : T'.level j l u = T.level j l u)
    (phase : th (D' σ j) σ j u (T.lroot σ j l u) = th (D σ j) σ j u (T.lroot σ j l u)) :
    T'.lroot σ j l u = T.lroot σ j l u := by
  have same : th (D' σ j) σ j u (T'.lroot σ j l u) = th (D' σ j) σ j u (T.lroot σ j l u) := by
    rw [phase, (T.lroot_spec σ j l hu).2.2, (T'.lroot_spec σ j l hu').2.2, level]
  exact le_antisymm
    ((T'.th_le_iff hu' σ le_rfl (T'.abs_lroot_le σ j l hu') (T.abs_lroot_le σ j l hu)).mp same.le)
    ((T'.th_le_iff hu' σ le_rfl (T.abs_lroot_le σ j l hu) (T'.abs_lroot_le σ j l hu')).mp same.ge)

/-- The good contour and the side at a column depend on the determination near the room of this column alone, from
any height below the good contour on. Source: `02-flags.tex:581–634`. -/
theorem contours_congr (T : Setup H) (T' : Setup H') (weight : T'.w = T.w) (power : T'.K = T.K) (joins : T'.ε = T.ε)
    (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) (hu' : T'.S0 < u) {floor : ℝ} (under : floor < T.good σ j u)
    (agree : ∀ t, floor < t → t < T.side σ j u + 2 * T.sw j u → ∀ i, j ≤ i →
      (D' σ j).logarithm i (atHeight σ u t) = (D σ j).logarithm i (atHeight σ u t)) :
    T'.good σ j u = T.good σ j u ∧ T'.side σ j u = T.side σ j u := by
  have collar := T.cw_pos j hu
  have width0 := T.sw_pos j hu
  have order : T.good σ j u < T.lroot σ j 1 u := T.lroot_lt σ j (by decide) hu
  obtain ⟨above, below, zero⟩ := T.side_spec σ j hu
  have level (l : Fin 4) : T'.level j l u = T.level j l u := by
    fin_cases l <;> simp only [Setup.level, power, joins]
  have phase (t : ℝ) (h₁ : floor < t) (h₂ : t < T.side σ j u + 2 * T.sw j u) :
      th (D' σ j) σ j u t = th (D σ j) σ j u t := by
    simp only [th, lg, agree t h₁ h₂ j le_rfl]
  have good : T'.good σ j u = T.good σ j u := levelRoot_congr T T' σ j 0 hu hu' (level 0)
    (phase _ (by change _ < T.good σ j u; linarith) (by change T.good σ j u < _; linarith))
  have one : T'.lroot σ j 1 u = T.lroot σ j 1 u := levelRoot_congr T T' σ j 1 hu hu' (level 1)
    (phase _ (by linarith) (by linarith))
  refine ⟨good, ?_⟩
  obtain ⟨above', below', zero'⟩ := T'.side_spec σ j hu'
  have short : |T.side σ j u| ≤ 2 / P.rate j u :=
    (T.window_props σ j hu ⟨above.le, below.le⟩).1
  have under : T.side σ j u < T'.lroot σ j 2 u := by
    rw [← T'.th_lt_iff hu' σ le_rfl short (T'.abs_lroot_le σ j 2 hu'), phase _ (by linarith) (by linarith),
      (T'.lroot_spec σ j 2 hu').2.2, level, ← (T.lroot_spec σ j 2 hu).2.2]
    exact (T.th_lt_iff hu σ le_rfl short (T.abs_lroot_le σ j 2 hu)).mpr below
  have barrier : ((D' σ j).barrier j T'.w T'.K (atHeight σ u (T.side σ j u))).re = 0 := by
    have h := agree (T.side σ j u) (by linarith) (by linarith)
    have scales (i : Fin m) (hi : j ≤ i) : (D' σ j).scale i (atHeight σ u (T.side σ j u)) =
        (D σ j).scale i (atHeight σ u (T.side σ j u)) := by simp only [BandDetermination.scale, h i hi]
    have sums : ∑ i ∈ Finset.univ.filter (j < ·), (D' σ j).scale i (atHeight σ u (T.side σ j u)) =
        ∑ i ∈ Finset.univ.filter (j < ·), (D σ j).scale i (atHeight σ u (T.side σ j u)) :=
      Finset.sum_congr rfl fun i hi => scales i (Finset.mem_filter.mp hi).2.le
    rw [weight, power, ← zero]
    simp only [BandDetermination.barrier, scales j le_rfl, sums, h j le_rfl]
  have anti := barrier_strictAntiOn (T'.reg hu') T'.hC T'.hP T'.hw T'.hwt (T'.hε j).2 T'.hεh
    (T'.ε_pos j).le σ j T'.hK2 T'.hK4 (fun t ht => T'.window_props σ j hu' ht)
  exact anti.injOn ⟨above'.le, below'.le⟩ ⟨by rw [one]; exact above.le, under.le⟩ (zero'.trans barrier.symm)

#print axioms setup_upper_room
#print axioms contours_congr

end Setups

end Hilbert16.CleanRoom

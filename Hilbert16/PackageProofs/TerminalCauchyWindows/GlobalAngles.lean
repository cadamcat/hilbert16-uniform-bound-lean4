import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalCauchyWindows.CoordinateData
import Hilbert16.PackageProofs.TerminalCauchyWindows.DomainRegularity
/-!
# Angular bounds for the last free logarithm

The last good contours bound the height times the last rate. The common
angular error therefore controls the last logarithm throughout the closed
inner domain, with arbitrarily small slack as the error tends to zero.
Source: 03-separation.tex:1168–1186; 02-flags.tex:581–634.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalCauchyWindows

open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem angle_slack_ratio (δ : ℝ) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 2 ∧
      (Real.pi / 2) * (1 + e) / (1 - e) ≤ Real.pi / 2 + δ := by
  let e := min (1 / 2) (δ / (Real.pi + δ))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdenom : 0 < Real.pi + δ := by linarith
  have hdiv_pos : 0 < δ / (Real.pi + δ) := div_pos hδ hdenom
  have he_pos : 0 < e := lt_min (by norm_num) hdiv_pos
  have he_half : e ≤ 1 / 2 := min_le_left _ _
  have he_bound : e ≤ δ / (Real.pi + δ) := min_le_right _ _
  refine ⟨e, he_pos, he_half, ?_⟩
  have he_sub : 0 < 1 - e := by linarith
  rw [div_le_iff₀ he_sub]
  have h1 : e * (Real.pi + δ) ≤ δ := (le_div_iff₀ hdenom).mp he_bound
  nlinarith

private lemma good_contour_rate_bound {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (s : Bool) (p : Fin m) {u : ℝ}
    (hu : G.commonStart < u) :
    (G.room s p).good u * P.rate p u * (1 - G.error.value u) ≤ Real.pi / 2 := by
  have hu_start : (G.room s p).start < u := by
    rwa [G.common_start]
  have hw : atHeight s u ((G.room s p).good u) ∈ (G.room s p).domain :=
    good_height_mem_band (G.room s p) hu_start
  have hphase := (G.good_phase s p u hu_start).2
  have him := G.angular_imaginary s p p (atHeight s u ((G.room s p).good u)) le_rfl hw
  rw [atHeight_re, atHeight_im] at him
  have hgood_pos := ((G.room s p).collar_small u hu_start).1
  cases s
  · simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, abs_neg,
      abs_of_pos hgood_pos] at him hphase
    have hle := (abs_le.mp him).2
    nlinarith
  · simp only [lateralSign, ↓reduceIte, one_mul, abs_of_pos hgood_pos] at him hphase
    have hle := (abs_le.mp him).1
    nlinarith

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
  {Q : SelectedCoupledPrefix V p ell} {earlier : EarlierTerminalZero Q a}

/-- A closed inner-domain point has last angle bounded by the good-contour
angle and the relative geometry error.
Source: 03-separation.tex:1168–1186; 02-flags.tex:581–634. -/
theorem terminal_inner_angle_bound (I : TerminalIsolation Q a last earlier)
    {left e : ℝ} (hleft : I.left < left) (he_half : e ≤ 1 / 2)
    {z : ℂ} (hz : z ∈ closure (terminalInnerDomain I left))
    (herr_le_e : I.narrowing.geometry.error.value z.re ≤ e) :
    |(I.next.test.path.freeLog z I.lastFree).im| ≤
      (Real.pi / 2) * (1 + e) / (1 - e) := by
  let G := I.narrowing.geometry
  let P := I.next.test.path
  obtain ⟨s, j, hj, hroom, hcoord⟩ := terminal_coordinate_eq_logarithm I hleft hz
  have hu_start : G.commonStart < z.re := by
    have hst := hroom.1
    rwa [G.common_start] at hst
  have hrate_pos : 0 < P.rate p z.re := by
    have hsp : (G.room s p).start < z.re := by
      rw [G.common_start]; exact hu_start
    exact G.rates_positive s p z.re hsp
  have him_coord : |(I.next.test.path.freeLog z I.lastFree).im - z.im * P.rate p z.re| ≤
      G.error.value z.re * |z.im| * P.rate p z.re := by
    rw [hcoord]
    exact G.angular_imaginary s j p z hj hroom
  have hcoord_le : |(I.next.test.path.freeLog z I.lastFree).im| ≤ |z.im| * P.rate p z.re * (1 + G.error.value z.re) := by
    have hsub : (I.next.test.path.freeLog z I.lastFree).im = (z.im * P.rate p z.re) + ((I.next.test.path.freeLog z I.lastFree).im - z.im * P.rate p z.re) := by ring
    rw [hsub]
    have htri' := abs_add_le (z.im * P.rate p z.re) ((I.next.test.path.freeLog z I.lastFree).im - z.im * P.rate p z.re)
    have hmul_abs : |z.im * P.rate p z.re| = |z.im| * P.rate p z.re := by
      rw [abs_mul, abs_of_pos hrate_pos]
    rw [hmul_abs] at htri'
    linarith
  have hgood_T := good_contour_rate_bound G true p hu_start
  have hgood_F := good_contour_rate_bound G false p hu_start
  have him_bound := terminal_inner_im_bound I left hz
  have herr_nonneg : 0 ≤ G.error.value z.re := G.error.nonnegative z.re
  have h1_sub_e : 0 < 1 - e := by linarith
  have hgood_T_pos : 0 < (G.room true p).good z.re :=
    ((G.room true p).collar_small z.re (by rwa [G.common_start])).1
  have hgood_F_pos : 0 < (G.room false p).good z.re :=
    ((G.room false p).collar_small z.re (by rwa [G.common_start])).1
  have hnonneg_T : 0 ≤ (G.room true p).good z.re * P.rate p z.re :=
    mul_nonneg hgood_T_pos.le hrate_pos.le
  have hnonneg_F : 0 ≤ (G.room false p).good z.re * P.rate p z.re :=
    mul_nonneg hgood_F_pos.le hrate_pos.le
  have hT_e : (G.room true p).good z.re * P.rate p z.re * (1 - e) ≤ Real.pi / 2 := by
    nlinarith
  have hF_e : (G.room false p).good z.re * P.rate p z.re * (1 - e) ≤ Real.pi / 2 := by
    nlinarith
  have hpos_factor : 0 ≤ P.rate p z.re * (1 - e) :=
    mul_nonneg hrate_pos.le h1_sub_e.le
  have hmax_e : |z.im| * P.rate p z.re * (1 - e) ≤ Real.pi / 2 := by
    rcases le_total ((G.room true p).good z.re) ((G.room false p).good z.re) with hle | hle
    · rw [max_eq_right hle] at him_bound
      have hmul := mul_le_mul_of_nonneg_right him_bound hpos_factor
      have hring1 : |z.im| * (P.rate p z.re * (1 - e)) = |z.im| * P.rate p z.re * (1 - e) := by ring
      have hring2 : (G.room false p).good z.re * (P.rate p z.re * (1 - e)) =
          (G.room false p).good z.re * P.rate p z.re * (1 - e) := by ring
      rw [hring1, hring2] at hmul
      exact hmul.trans hF_e
    · rw [max_eq_left hle] at him_bound
      have hmul := mul_le_mul_of_nonneg_right him_bound hpos_factor
      have hring1 : |z.im| * (P.rate p z.re * (1 - e)) = |z.im| * P.rate p z.re * (1 - e) := by ring
      have hring2 : (G.room true p).good z.re * (P.rate p z.re * (1 - e)) =
          (G.room true p).good z.re * P.rate p z.re * (1 - e) := by ring
      rw [hring1, hring2] at hmul
      exact hmul.trans hT_e
  have hprod_le : |z.im| * P.rate p z.re * (1 + G.error.value z.re) ≤ (Real.pi / 2) * (1 + e) / (1 - e) := by
    rw [le_div_iff₀ h1_sub_e]
    have h1 : |z.im| * P.rate p z.re * (1 + G.error.value z.re) * (1 - e) =
        (|z.im| * P.rate p z.re * (1 - e)) * (1 + G.error.value z.re) := by ring
    rw [h1]
    have hfac : 1 + G.error.value z.re ≤ 1 + e := by linarith
    have hnonneg_fac : 0 ≤ 1 + G.error.value z.re := by linarith [herr_nonneg]
    have hpi_pos : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have h2 : (|z.im| * P.rate p z.re * (1 - e)) * (1 + G.error.value z.re) ≤
        (Real.pi / 2) * (1 + G.error.value z.re) :=
      mul_le_mul_of_nonneg_right hmax_e hnonneg_fac
    have h3 : (Real.pi / 2) * (1 + G.error.value z.re) ≤ (Real.pi / 2) * (1 + e) :=
      mul_le_mul_of_nonneg_left hfac hpi_pos
    exact h2.trans h3
  exact hcoord_le.trans hprod_le

/-- A vanishing scalar error is uniformly small on fixed windows about
escaping anchors. Source: 03-separation.tex:1168–1186. -/
theorem error_small_on_windows (anchor : ℕ → ℝ) (error : VanishingModulus)
    (hfar : Tendsto anchor atTop atTop) {e : ℝ} (he : 0 < e) :
    ∀ᶠ q in atTop, ∀ u : ℝ, |u - anchor q| ≤ 1 → error.value u ≤ e := by
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (error.tends_zero.eventually (Iio_mem_nhds he))
  have hanchor : ∀ᶠ q in atTop, U + 1 ≤ anchor q :=
    Filter.tendsto_atTop.mp hfar (U + 1)
  filter_upwards [hanchor] with q hq u hu
  have hlow := (abs_le.mp hu).1
  exact (hU u (by linarith)).le

end Hilbert16.PackageProofs.TerminalCauchyWindows

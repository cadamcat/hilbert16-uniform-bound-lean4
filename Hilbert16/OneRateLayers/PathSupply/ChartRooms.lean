import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Slice
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.GoodUnique
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# Heights of chart rooms

On every band room the real part of the band scale is positive (the retained
buffer), so along a vertical segment of the room starting at the good contour
the band phase never reaches `π/2`. With the angular estimates the room heights
are therefore below `π / (2 (1 - ε) Λ_j)`. Far out this places the rooms of a
geometry with one band determination, whose first band reaches below the real
ray only within height `1/Λ_0`, in the chart log region.

Source: `02-flags.tex:581–634,656–657`; `03-separation.tex:114–147`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Positive heights of a band room lie below `π / (2 (1 - ε) Λ_j)`. -/
theorem room_height_lt (G : AngularGeometry P) {D₀ : BandDetermination P}
    (hdet : ∀ sign j, G.determination sign j = D₀) (sign : Bool) (j : Fin m) {u t : ℝ}
    (hu : G.commonStart < u) (he : G.error.value u ≤ 1 / 2) (ht : 0 < t)
    (hz : atHeight sign u t ∈ (G.room sign j).domain) :
    t * P.rate j u * (1 - G.error.value u) < Real.pi / 2 := by
  have hst : (G.room sign j).start < u := by rw [G.common_start]; exact hu
  have hΛ := G.rates_positive sign j u hst
  have hD : ∀ sign j, G.determination sign j = (fun _ _ => D₀) sign j := hdet
  obtain ⟨hg0, -, hgph, hgph2, -⟩ := good_contour_facts G hD sign j hu he
  set g := (G.room sign j).good u with hg
  -- the phase lower bound at any room point of positive height
  have lower_phase : ∀ s, 0 < s → atHeight sign u s ∈ (G.room sign j).domain →
      s * P.rate j u * (1 - G.error.value u) ≤ th D₀ sign j u s := by
    intro s hs hzs
    have him := G.angular_imaginary sign j j (atHeight sign u s) le_rfl hzs
    rw [hdet] at him
    rw [atHeight_re, atHeight_im, abs_mul, abs_lateralSign, one_mul, abs_of_pos hs] at him
    have hsq := lateralSign_sq sign
    have hdiff : th D₀ sign j u s - s * P.rate j u = lateralSign sign *
        ((D₀.logarithm j (atHeight sign u s)).im - lateralSign sign * s * P.rate j u) := by
      change lateralSign sign * (D₀.logarithm j (atHeight sign u s)).im - s * P.rate j u = _
      linear_combination (s * P.rate j u) * hsq
    have habs : |th D₀ sign j u s - s * P.rate j u| ≤ G.error.value u * s * P.rate j u := by
      rw [hdiff, abs_mul, abs_lateralSign, one_mul]; exact him
    have := (abs_le.1 habs).1
    nlinarith
  have he1 : 0 < 1 - G.error.value u := by linarith
  by_cases htg : t ≤ g
  · have h1 := lower_phase g hg0 (by
      have hord := (G.room sign j).ordered u hst
      have hcw := (G.room sign j).collar_positive u hst
      refine ⟨by rw [atHeight_re]; exact hst, ?_, ?_⟩
      · rw [atHeight_re, signedHeight_atHeight]; linarith [hord.1]
      · rw [atHeight_re, signedHeight_atHeight]; linarith [hord.2.1, hord.2.2,
          (G.room sign j).side_positive u hst])
    have h2 : t * P.rate j u * (1 - G.error.value u) ≤ g * P.rate j u * (1 - G.error.value u) := by
      have := mul_pos hΛ he1
      nlinarith
    linarith
  · push_neg at htg
    -- the vertical segment from the good contour to the point lies in the room
    have hseg : ∀ s ∈ Icc g t, atHeight sign u s ∈ (G.room sign j).domain := by
      intro s hs
      have hord := (G.room sign j).ordered u hst
      have hcw := (G.room sign j).collar_positive u hst
      have hzt := hz.2
      rw [atHeight_re, signedHeight_atHeight] at hzt
      refine ⟨by rw [atHeight_re]; exact hst, ?_, ?_⟩
      · rw [atHeight_re, signedHeight_atHeight]; linarith [hord.1, hs.1]
      · rw [atHeight_re, signedHeight_atHeight]; linarith [hzt.2, hs.2]
    have hcont : ContinuousOn (th D₀ sign j u) (Icc g t) := by
      intro s hs
      have hmem : atHeight sign u s ∈ D₀.domain := by
        have := G.domain_inside sign j (hseg s hs)
        rw [hdet] at this
        exact this
      exact (th_hasDerivAt D₀ sign j hmem).continuousAt.continuousWithinAt
    have hlt : th D₀ sign j u t < Real.pi / 2 := by
      by_contra hge
      push_neg at hge
      obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc htg.le hcont ⟨hgph2.le, hge⟩
      have hbuf := G.retained_buffer sign j j (atHeight sign u s) le_rfl (hseg s hs)
      rw [hdet] at hbuf
      have hpos : 0 < P.scale j (atHeight sign u s).re /
          (1 + P.referenceLog j (atHeight sign u s).re) ^ G.bufferPower := by
        have hL := G.reference_positive sign j j u hst
        rw [atHeight_re]
        exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
      have hre : (D₀.scale j (atHeight sign u s)).re = 0 := by
        have hsq := lateralSign_sq sign
        have him : (D₀.logarithm j (atHeight sign u s)).im = lateralSign sign * (Real.pi / 2) := by
          have h : lateralSign sign * (D₀.logarithm j (atHeight sign u s)).im = Real.pi / 2 := hseq
          have : (D₀.logarithm j (atHeight sign u s)).im =
              lateralSign sign * (lateralSign sign * (D₀.logarithm j (atHeight sign u s)).im) := by
            linear_combination (-(D₀.logarithm j (atHeight sign u s)).im) * hsq
          rw [this, h]
        unfold BandDetermination.scale
        rw [Complex.exp_re, him]
        cases sign <;> simp [lateralSign, Real.cos_neg]
      linarith
    have := lower_phase t ht hz
    linarith

/-- The rate of a free path at its smallest node is `exp u`; every rate is at
least that one on a room. -/
theorem exp_le_rate (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u : ℝ}
    (hu : G.commonStart < u) : Real.exp u ≤ P.rate j u := by
  have hst : (G.room sign j).start < u := by rw [G.common_start]; exact hu
  have hpu : P.start < u := lt_of_le_of_lt G.path_start hu
  have hsm : P.rate P.smallestNode u = Real.exp u := by
    unfold FreePath.rate
    have h : P.referenceLog P.smallestNode =ᶠ[𝓝 u] Real.exp :=
      Filter.eventually_of_mem (Ioi_mem_nhds hpu) (fun v hv => P.smallest_log v hv)
    rw [h.deriv_eq, Real.deriv_exp]
  have hjs : j ≤ P.smallestNode := by
    rw [Fin.le_def]; have := P.smallest_last; omega
  rcases hjs.lt_or_eq with hlt | heq
  · rw [← hsm]; exact (G.real_rate_order sign j j P.smallestNode u hst hlt).le
  · rw [heq, hsm]

/-- Beyond a point after the common start where the error is below `1/4` and every
rate is at least `4`, the rooms of a geometry with one band determination whose first
band reaches below the real ray only within height `1/Λ_0` lie in the chart log region.
Source: `02-flags.tex:581–634,656–657`; `03-separation.tex:114–120`. -/
theorem chartRooms_logRegion_of (G : AngularGeometry P) {D₀ : BandDetermination P}
    (hdet : ∀ sign j, G.determination sign j = D₀)
    (hlow : ∀ sign (j : Fin m), j.val = 0 → ∀ u, G.commonStart < u →
      -(1 / P.rate j u) ≤ (G.room sign j).lower u) (S : ℝ)
    (hS : ∀ u, S < u → (G.error.value u < 1 / 4 ∧ ∀ j : Fin m, 4 ≤ P.rate j u) ∧
      G.commonStart < u) :
    ∀ sign j z, z ∈ (G.room sign j).domain → S < z.re → ChartLogRegion P j z := by
  intro sign j z hz hzS
  obtain ⟨⟨he, hΛ4⟩, hu⟩ := hS z.re hzS
  set u := z.re with hu_def
  set t := signedHeight sign z with ht_def
  have hzt : atHeight sign u t = z := atHeight_signedHeight sign z
  have hzt' : atHeight sign u t ∈ (G.room sign j).domain := by rw [hzt]; exact hz
  have hst : (G.room sign j).start < u := by rw [G.common_start]; exact hu
  have he0 := G.error.nonnegative u
  have hΛj : 0 < P.rate j u := G.rates_positive sign j u hst
  have him_abs : |z.im| = |t| := by
    rw [ht_def, signedHeight, abs_mul, abs_lateralSign, one_mul]
  have hheight : 0 < t → t * P.rate j u < 2 * Real.pi / 3 := by
    intro ht
    have h := room_height_lt G hdet sign j hu (by linarith) ht hzt'
    have hpos : 0 < t * P.rate j u := mul_pos ht hΛj
    have hpi := Real.pi_pos
    nlinarith
  refine ⟨fun hj0 l => ?_, fun hj0 => ?_⟩
  · have hzD : z ∈ D₀.domain := by
      have := G.domain_inside sign j hz
      rw [hdet] at this
      exact this
    rw [← D₀.free_identity z hzD l]
    have hji : j ≤ F.freeNode l := by rw [Fin.le_def]; omega
    have him := G.angular_imaginary sign j (F.freeNode l) z hji hz
    rw [hdet] at him
    have hΛi : P.rate (F.freeNode l) u ≤ P.rate j u := by
      rcases hji.lt_or_eq with hlt | heq
      · exact (G.real_rate_order sign j j (F.freeNode l) u hst hlt).le
      · rw [heq]
    have hΛi0 : 0 < P.rate (F.freeNode l) u := G.rates_positive sign (F.freeNode l) u (by
      rw [G.common_start]; exact hu)
    have hbound : |(D₀.logarithm (F.freeNode l) z).im| ≤
        |t| * P.rate j u * (1 + G.error.value u) := by
      have h1 := abs_sub_abs_le_abs_sub (D₀.logarithm (F.freeNode l) z).im
        (z.im * P.rate (F.freeNode l) z.re)
      rw [abs_mul, abs_of_pos hΛi0] at h1
      rw [← hu_def, him_abs] at h1 him
      have h2 : |t| * P.rate (F.freeNode l) u ≤ |t| * P.rate j u :=
        mul_le_mul_of_nonneg_left hΛi (abs_nonneg t)
      nlinarith [abs_nonneg t]
    rcases lt_or_ge 0 t with ht | ht
    · have := hheight ht
      rw [abs_of_pos ht] at hbound
      have hpi := Real.pi_pos
      nlinarith
    · have hlo := hlow sign j hj0 u hu
      have hzl := hz.2.1
      rw [← hu_def, ← ht_def] at hzl
      have h1 : |t| * P.rate j u < 1 := by
        rw [abs_of_nonpos ht]
        have : -(1 / P.rate j u) < t := lt_of_le_of_lt hlo hzl
        have h2 : -(1 / P.rate j u) * P.rate j u = -1 := by field_simp
        nlinarith
      have hpi := Real.pi_gt_three
      nlinarith [abs_nonneg t]
  · have hj : 0 < j.val := Nat.pos_of_ne_zero hj0
    have hprev : (G.room sign ⟨j.val - 1, by omega⟩).start < u := by rw [G.common_start]; exact hu
    have hlowj := G.entering_boundary sign j hj u hu
    have hcs := (G.room sign ⟨j.val - 1, by omega⟩).collar_small u hprev
    have hzl := hz.2.1
    rw [← hu_def, ← ht_def, hlowj] at hzl
    have ht : 0 < t := by linarith [hcs.1, hcs.2]
    have hh := hheight ht
    have h4 := hΛ4 j
    have hpi := Real.pi_gt_three
    have htsmall : t < Real.pi / 2 := by
      have : t * 4 ≤ t * P.rate j u := mul_le_mul_of_nonneg_left h4 ht.le
      nlinarith
    refine ⟨by rw [him_abs, abs_of_pos ht]; exact htsmall, ?_⟩
    rw [Complex.exp_im, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsin : |Real.sin z.im| ≤ t := by
      rw [← abs_of_pos ht, ← him_abs]; exact Real.abs_sin_le_abs
    have hexp := exp_le_rate G sign j hu
    have : Real.exp z.re * |Real.sin z.im| ≤ P.rate j u * t :=
      mul_le_mul hexp hsin (abs_nonneg _) hΛj.le
    nlinarith

/-- Far out, the rooms of a geometry with one band determination whose first band
reaches below the real ray only within height `1/Λ_0` lie in the chart log region.
Source: `02-flags.tex:581–634,656–657`; `03-separation.tex:114–120`. -/
theorem chartRooms_logRegion (G : AngularGeometry P) {D₀ : BandDetermination P}
    (hdet : ∀ sign j, G.determination sign j = D₀)
    (hlow : ∀ sign (j : Fin m), j.val = 0 → ∀ u, G.commonStart < u →
      -(1 / P.rate j u) ≤ (G.room sign j).lower u) :
    ∃ S : ℝ, ∀ sign j z, z ∈ (G.room sign j).domain → S < z.re → ChartLogRegion P j z := by
  have e1 : ∀ᶠ u in atTop, G.error.value u < 1 / 4 :=
    (tendsto_order.1 G.error.tends_zero).2 _ (by norm_num)
  have e2 : ∀ᶠ u in atTop, ∀ j : Fin m, 4 ≤ P.rate j u :=
    eventually_all.2 fun j => (G.rate_diverges j).eventually_ge_atTop 4
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((e1.and e2).and (eventually_gt_atTop G.commonStart))
  exact ⟨S, chartRooms_logRegion_of G hdet hlow S fun u hu => hS u hu.le⟩

end Hilbert16.OneRateLayers.PathSupply

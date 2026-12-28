import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # The rooms lie before the vertical direction

Below its side the room of a band lies before the vertical direction of its own scale: from the good contour, where
the phase of the band is below `π / 2` (`good_phase`), up to the side, the phase stays below `π / 2`. At a first
height where it reached `π / 2` the real part of the band scale would vanish, while the later scales have smaller
nonnegative phases (`angular_imaginary`, `angular_gap`) and so nonnegative real parts, against the inward buffer, which
asks the real part of the band scale to exceed a positive multiple of its path scale (`inward_buffer`). With the phase
`Im f_j = v Λ_j (1 + o (1))` this bounds the height times the rate of the band by `π` once the error is at most `1 / 2`
(`AngularGeometry.signedHeight_mul_rate_lt_pi`): a fixed number, the same for every member of every family. For a
controlled family it holds past one real level read from its common error modulus
(`ControlledPacketTests.exists_below_vertical`), so the width of a rectangle over the targets above a good contour can
be a fixed number rather than one above the family's bound of the angular widths
(`ControlledPacketTests.exists_height_le_fixed`).
Source: `02-flags.tex:581–600,636–655`; `03-separation.tex:959–1058`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem lateralSign_mul_self (sign : Bool) : lateralSign sign * lateralSign sign = 1 := by
  cases sign <;> simp [lateralSign]

private theorem abs_lateralSign (sign : Bool) : |lateralSign sign| = 1 := by
  cases sign <;> simp [lateralSign]

theorem cos_lateralSign_mul (sign : Bool) (x : ℝ) : Real.cos (lateralSign sign * x) = Real.cos x := by
  cases sign <;> simp [lateralSign]

theorem atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

theorem atHeight_im (sign : Bool) (u v : ℝ) : (atHeight sign u v).im = lateralSign sign * v := by
  simp [atHeight]

theorem signedHeight_atHeight (sign : Bool) (u v : ℝ) : signedHeight sign (atHeight sign u v) = v := by
  rw [signedHeight, atHeight_im, ← mul_assoc, lateralSign_mul_self, one_mul]

theorem im_eq_lateralSign_mul_signedHeight (sign : Bool) (z : ℂ) :
    z.im = lateralSign sign * signedHeight sign z := by
  rw [signedHeight, ← mul_assoc, lateralSign_mul_self, one_mul]

theorem atHeight_re_signedHeight (sign : Bool) (z : ℂ) : atHeight sign z.re (signedHeight sign z) = z := by
  apply Complex.ext
  · rw [atHeight_re]
  · rw [atHeight_im, ← im_eq_lateralSign_mul_signedHeight]

theorem abs_sub_lateralSign (sign : Bool) (a v c : ℝ) :
    |a - lateralSign sign * v * c| = |lateralSign sign * a - v * c| := by
  have h : lateralSign sign * a - v * c = lateralSign sign * (a - lateralSign sign * v * c) := by
    linear_combination (v * c) * lateralSign_mul_self sign
  rw [h, abs_mul, abs_lateralSign, one_mul]

/-- Below its side and above its good contour, the height of a point of the room of a band times the rate of the band
is below `π`, where the error of the geometry is at most `1 / 2`: the room lies before the vertical direction of the
band scale. Source: `02-flags.tex:581–600,636–655`. -/
theorem AngularGeometry.signedHeight_mul_rate_lt_pi {P : FreePath F} (Gm : AngularGeometry P) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ (Gm.room sign j).domain)
    (hgood : (Gm.room sign j).good z.re ≤ signedHeight sign z)
    (hside : signedHeight sign z ≤ (Gm.room sign j).side z.re) (herr : Gm.error.value z.re ≤ 1 / 2) :
    signedHeight sign z * P.rate j z.re < Real.pi := by
  have hstart : (Gm.room sign j).start < z.re := hz.1
  have hgood0 : 0 < (Gm.room sign j).good z.re := ((Gm.room sign j).collar_small z.re hstart).1
  have hh0 : 0 < signedHeight sign z := hgood0.trans_le hgood
  have hlower : (Gm.room sign j).lower z.re < (Gm.room sign j).good z.re := by
    have h1 := ((Gm.room sign j).ordered z.re hstart).1
    have h2 := (Gm.room sign j).collar_positive z.re hstart
    linarith
  have hΛ : 0 < P.rate j z.re := Gm.rates_positive sign j z.re hstart
  have mem : ∀ v ∈ Icc ((Gm.room sign j).good z.re) (signedHeight sign z),
      atHeight sign z.re v ∈ (Gm.room sign j).domain := by
    intro v hv
    refine ⟨?_, ?_, ?_⟩
    · rw [atHeight_re]
      exact hstart
    · rw [atHeight_re, signedHeight_atHeight]
      exact hlower.trans_le hv.1
    · rw [atHeight_re, signedHeight_atHeight]
      exact hv.2.trans_lt hz.2.2
  have cont : ContinuousOn
      (fun v : ℝ => lateralSign sign * ((Gm.determination sign j).logarithm j (atHeight sign z.re v)).im)
      (Icc ((Gm.room sign j).good z.re) (signedHeight sign z)) := by
    have hf : ContinuousOn ((Gm.determination sign j).logarithm j) (Gm.room sign j).domain :=
      ((Gm.determination sign j).logarithm_smooth j).continuousOn.mono (Gm.domain_inside sign j)
    have hγ : Continuous fun v : ℝ => atHeight sign z.re v := by
      unfold atHeight
      fun_prop
    exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hf.comp hγ.continuousOn mem))
  have phaseGood := (Gm.good_phase sign j z.re hstart).2
  -- the phase stays below `π / 2` up to the point
  have below : lateralSign sign * ((Gm.determination sign j).logarithm j z).im < Real.pi / 2 := by
    by_contra hge
    push_neg at hge
    have hz' : atHeight sign z.re (signedHeight sign z) = z := atHeight_re_signedHeight sign z
    obtain ⟨v, hv, hφ⟩ : Real.pi / 2 ∈ (fun v : ℝ => lateralSign sign *
        ((Gm.determination sign j).logarithm j (atHeight sign z.re v)).im) ''
        Icc ((Gm.room sign j).good z.re) (signedHeight sign z) := intermediate_value_Icc hgood cont
      ⟨phaseGood.le, by
        show Real.pi / 2 ≤ lateralSign sign *
          ((Gm.determination sign j).logarithm j (atHeight sign z.re (signedHeight sign z))).im
        rw [hz']
        exact hge⟩
    obtain ⟨w, hw⟩ : ∃ w, w = atHeight sign z.re v := ⟨_, rfl⟩
    have hwdom : w ∈ (Gm.room sign j).domain := by rw [hw]; exact mem v hv
    have hwre : w.re = z.re := by rw [hw, atHeight_re]
    have hwim : w.im = lateralSign sign * v := by rw [hw, atHeight_im]
    have hv0 : 0 < v := hgood0.trans_le hv.1
    have hwabs : |w.im| = v := by rw [hwim, abs_mul, abs_lateralSign, one_mul, abs_of_pos hv0]
    have hwside : signedHeight sign w ≤ (Gm.room sign j).side w.re := by
      rw [hw, signedHeight_atHeight, atHeight_re]
      exact hv.2.trans hside
    have hφ' : lateralSign sign * ((Gm.determination sign j).logarithm j w).im = Real.pi / 2 := by
      rw [hw]
      exact hφ
    have herrw : Gm.error.value w.re ≤ 1 / 2 := by rw [hwre]; exact herr
    -- the band scale has real part zero there
    have hphase : ((Gm.determination sign j).logarithm j w).im = lateralSign sign * (Real.pi / 2) := by
      rw [← hφ', ← mul_assoc, lateralSign_mul_self, one_mul]
    have hzero : ((Gm.determination sign j).scale j w).re = 0 := by
      rw [BandDetermination.scale, Complex.exp_re, hphase, cos_lateralSign_mul, Real.cos_pi_div_two, mul_zero]
    -- the later scales have nonnegative real parts there
    have hlater : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·), ((Gm.determination sign j).scale l w).re := by
      refine Finset.sum_nonneg fun l hl => ?_
      have hjl : j < l := (Finset.mem_filter.mp hl).2
      have hstartl : (Gm.room sign l).start < z.re := by
        rw [Gm.common_start sign l, ← Gm.common_start sign j]
        exact hstart
      have hΛl : 0 < P.rate l z.re := Gm.rates_positive sign l z.re hstartl
      have hgap : P.rate l z.re < P.rate j z.re := Gm.real_rate_order sign j j l z.re hstart hjl
      have himag := Gm.angular_imaginary sign j l w hjl.le hwdom
      rw [hwre, hwabs, hwim, abs_sub_lateralSign] at himag
      have hdiff := Gm.angular_gap sign j j l w le_rfl hjl hwdom
      rw [hwre, hwabs, hwim, Complex.sub_im, abs_sub_lateralSign] at hdiff
      have herr' : Gm.error.value z.re ≤ 1 / 2 := herr
      have hlow := (abs_le.mp himag).1
      have hup := (abs_le.mp hdiff).1
      have hvl : 0 < v * P.rate l z.re := mul_pos hv0 hΛl
      have hvg : 0 < v * (P.rate j z.re - P.rate l z.re) := mul_pos hv0 (by linarith)
      have e0 : 0 ≤ Gm.error.value z.re := Gm.error.nonnegative _
      have hlo : 0 ≤ lateralSign sign * ((Gm.determination sign j).logarithm l w).im := by
        nlinarith [mul_nonneg (sub_nonneg.mpr herr') hvl.le]
      have hhi : lateralSign sign * ((Gm.determination sign j).logarithm l w).im ≤ Real.pi / 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr herr') hvg.le, hφ']
      have hcos : 0 ≤ Real.cos ((Gm.determination sign j).logarithm l w).im := by
        rw [show ((Gm.determination sign j).logarithm l w).im =
            lateralSign sign * (lateralSign sign * ((Gm.determination sign j).logarithm l w).im) by
          rw [← mul_assoc, lateralSign_mul_self, one_mul], cos_lateralSign_mul]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhi⟩
      rw [BandDetermination.scale, Complex.exp_re]
      exact mul_nonneg (Real.exp_pos _).le hcos
    have buffer := Gm.inward_buffer sign j w hwdom hwside
    have hpos : 0 < P.scale j w.re /
        (Gm.constant * Real.rpow (P.referenceLog j w.re) (Gm.sidePower + 1)) := by
      have href : 0 < P.referenceLog j w.re := by
        rw [hwre]
        exact lt_trans one_pos (Gm.reference_positive sign j j z.re hstart)
      exact div_pos (Real.exp_pos _) (mul_pos Gm.constant_positive (Real.rpow_pos_of_pos href _))
    have hW := Gm.sideWeight_positive
    rw [hzero] at buffer
    nlinarith [mul_nonneg hW.le hlater, hpos]
  -- the phase is the height times the rate up to the error
  have himag := Gm.angular_imaginary sign j j z le_rfl hz
  have habs : |z.im| = signedHeight sign z := by
    rw [im_eq_lateralSign_mul_signedHeight sign z, abs_mul, abs_lateralSign, one_mul, abs_of_pos hh0]
  rw [habs, im_eq_lateralSign_mul_signedHeight sign z, abs_sub_lateralSign] at himag
  have hlow := (abs_le.mp himag).1
  have hhΛ : 0 < signedHeight sign z * P.rate j z.re := mul_pos hh0 hΛ
  have e0 : 0 ≤ Gm.error.value z.re := Gm.error.nonnegative _
  nlinarith [mul_nonneg (sub_nonneg.mpr herr) hhΛ.le]

/-- At a point of the fringe of a band above the good contour plus collar, where the error of the geometry is at most
`1 / 2`, the absolute height times the rate of the band is below `π`: the form read by the targets of the preceding
fringe. Source: `02-flags.tex:581–600,636–655`; `03-separation.tex:529–534,901–907`. -/
theorem AngularGeometry.abs_im_mul_rate_lt_pi {P : FreePath F} (Gm : AngularGeometry P) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (Gm.room sign j).fringe)
    (habove : (Gm.room sign j).good z.re + (Gm.room sign j).collarWidth z.re < signedHeight sign z)
    (herr : Gm.error.value z.re ≤ 1 / 2) : |z.im| * P.rate j z.re < Real.pi := by
  have hstart : (Gm.room sign j).start < z.re := hz.1.1
  have hc := (Gm.room sign j).collar_positive z.re hstart
  have hgood : (Gm.room sign j).good z.re ≤ signedHeight sign z := by linarith
  have hh0 : 0 < signedHeight sign z := ((Gm.room sign j).collar_small z.re hstart).1.trans_le hgood
  rw [im_eq_lateralSign_mul_signedHeight sign z, abs_mul, abs_lateralSign, one_mul, abs_of_pos hh0]
  exact AngularGeometry.signedHeight_mul_rate_lt_pi Gm hz.1 hgood hz.2.2 herr

/-- A controlled family has one real level past which, at the points of the rooms of its members above a good contour
and below the side, the absolute height times the rate of the band is below `π`: the level is where the common error
modulus is at most `1 / 2`. -/
theorem ControlledPacketTests.exists_below_vertical {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) :
    ∃ U : ℝ, ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ), z ∈ ((A.test i).geometry.room sign j).domain →
      ((A.test i).geometry.room sign j).good z.re ≤ signedHeight sign z →
      signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re → U ≤ z.re →
      |z.im| * (A.test i).path.rate j z.re < Real.pi := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨U, fun i sign j z hz hgood hside hzU => ?_⟩
  have herr : (A.test i).geometry.error.value z.re ≤ 1 / 2 :=
    (A.geometry_error_le_of_mem_room hz).trans (hU z.re hzU)
  have hstart : ((A.test i).geometry.room sign j).start < z.re := hz.1
  have hh0 : 0 < signedHeight sign z :=
    (((A.test i).geometry.room sign j).collar_small z.re hstart).1.trans_le hgood
  have habs : |z.im| = signedHeight sign z := by
    rw [im_eq_lateralSign_mul_signedHeight sign z, abs_mul, abs_lateralSign, one_mul, abs_of_pos hh0]
  rw [habs]
  exact AngularGeometry.signedHeight_mul_rate_lt_pi (A.test i).geometry hz hgood hside herr

/-- The height of a rectangle over the targets above a good contour and below the side can be any fixed `W` with
`π ≤ 2 W`, past the level of the family: `|Im z| ≤ 2 W / Λ_j`. In the dependent preceding-fringe transfer this replaces
the width above the family's bound of the angular widths. Source: `03-separation.tex:959–1058`. -/
theorem ControlledPacketTests.exists_height_le_fixed {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) :
    ∃ U : ℝ, ∀ (W : ℝ), Real.pi ≤ 2 * W → ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((A.test i).geometry.room sign j).fringe →
      ((A.test i).geometry.room sign j).good z.re ≤ signedHeight sign z → U ≤ z.re →
      |z.im| ≤ 2 * W / (A.test i).path.rate j z.re := by
  obtain ⟨U, hU⟩ := ControlledPacketTests.exists_below_vertical A
  refine ⟨U, fun W hW i sign j z hz hgood hzU => ?_⟩
  have hΛ : 0 < (A.test i).path.rate j z.re := (A.test i).geometry.rates_positive sign j z.re hz.1.1
  rw [le_div_iff₀ hΛ]
  exact ((hU i sign j z hz.1 hgood hz.2.2 hzU).trans_le hW).le

#print axioms lateralSign_mul_self
#print axioms abs_sub_lateralSign
#print axioms atHeight_re_signedHeight
#print axioms AngularGeometry.signedHeight_mul_rate_lt_pi
#print axioms AngularGeometry.abs_im_mul_rate_lt_pi
#print axioms ControlledPacketTests.exists_below_vertical
#print axioms ControlledPacketTests.exists_height_le_fixed

end Hilbert16.CleanRoom

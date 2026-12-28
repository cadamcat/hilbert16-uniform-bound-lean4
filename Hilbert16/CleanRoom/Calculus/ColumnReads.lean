import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.TrialPointReads
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.SideDeriv
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Reading the contours of determinations which depend on the band

The readings of a point in the rooms of a geometry, for a geometry whose bands have their own determinations: the
own band is read with its determination, a passed band with the determination of that band.
Source: `02-flags.tex:581–697`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

section Column

variable {P : FreePath F} {D : Bool → Fin m → BandDetermination P} {N : ℕ} {start C w εmin : ℝ} {Pw : ℕ} {u : ℝ}

/-- Above the level of the decreasing window the barrier of a band is large.
Source: `02-flags.tex:597–619`. -/
theorem barrier_large_below_window_bands {H : PathEstimates P D N 4 start}
    (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C) (hP : H.polylogPower ≤ Pw) (hwt : 2 ≤ w)
    {ε : ℝ} (hε : εmin ≤ ε) (hε2 : 4 * ε * εmin ≤ 1) (hεm : 0 < εmin) (sign : Bool) (j : Fin m) {K : ℝ}
    (hK2 : 2 ≤ K) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u)
    (hcos : ε / (2 * P.rate j u) ≤ Real.cos (th (D sign j) sign j u s)) :
    1 ≤ ((D sign j).barrier j w K (atHeight sign u s)).re := by
  have wide : (4 : ℝ) ≤ 4 := le_rfl
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos j
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos j
  have hΛ0 := hR.rate_pos' j
  have hε0 : 0 < ε := hεm.trans_le hε
  have f100 := hR.f_ge j
  set f := P.referenceLog j u with hf
  set c := Real.cos (th (D sign j) sign j u s) with hc
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) hcos
  set X := Real.exp f * c with hX
  have X0 : 0 < X := by positivity
  -- the level is not smaller than a fixed power of the logarithm
  have level : 1000 / f ^ 2 ≤ c := by
    have hΛ := hR.rate_upper hC hP j
    have hQ := (hR.big j).2.1
    have hpl := one_le_plg (Pw := Pw) (show (1 : ℝ) ≤ f by linarith)
    have hΛf : P.rate j u ≤ ε * f ^ 2 / 2000 := by
      have h1 : C * plg Pw f ≤ ε * f / 2000 := by
        have : 1000 * (m : ℝ) * w * (C * plg Pw f) ≤ εmin * f := by linarith
        have h2 : 2000 * (C * plg Pw f) ≤ 1000 * (m : ℝ) * w * (C * plg Pw f) := by
          have hCp : 0 ≤ C * plg Pw f := by nlinarith [H.constant_positive]
          have : (2000 : ℝ) ≤ 1000 * m * w := by nlinarith
          nlinarith
        nlinarith
      calc P.rate j u ≤ C * f * plg Pw f := hΛ
        _ = f * (C * plg Pw f) := by ring
        _ ≤ f * (ε * f / 2000) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = ε * f ^ 2 / 2000 := by ring
    calc 1000 / f ^ 2 = ε / (2 * (ε * f ^ 2 / 2000)) := by field_simp; ring
      _ ≤ ε / (2 * P.rate j u) := by
          apply div_le_div_of_nonneg_left hε0.le (by positivity) (by linarith)
      _ ≤ c := hcos
  have big : 2 ≤ X := by
    have e2 : f ^ 2 / 2 ≤ Real.exp f := by
      have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ f by linarith)
      linarith
    have h1 : 1000 ≤ c * f ^ 2 := by rwa [div_le_iff₀ (by positivity)] at level
    have h2 : c * (f ^ 2 / 2) ≤ c * Real.exp f := mul_le_mul_of_nonneg_left e2 c0.le
    rw [hX]; linarith
  have hown : X * (49 / 50) ≤ ((D sign j).scale j (atHeight sign u s)).re := by
    rw [scale_re_eq]
    have hρ := (rl_bounds hR wide sign (le_refl j) hs).1
    have : Real.exp f * (49 / 50) ≤ Real.exp (rl (D sign j) sign j u s) := by
      calc Real.exp f * (49 / 50) ≤ Real.exp f * Real.exp (-H.error.value u) :=
            mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
        _ = Real.exp (f - H.error.value u) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 hρ
    have h := mul_le_mul_of_nonneg_right this c0.le
    calc X * (49 / 50) = Real.exp f * (49 / 50) * c := by rw [hX]; ring
      _ ≤ _ := h
  have hlater : w * ∑ i ∈ Finset.univ.filter (j < ·), ((D sign j).scale i (atHeight sign u s)).re ≤ X / 50 := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.univ.filter (j < ·), w * ((D sign j).scale i (atHeight sign u s)).re
        ≤ ∑ _i ∈ Finset.univ.filter (j < ·), X / (50 * m) := by
          apply Finset.sum_le_sum
          intro i hi
          exact later_term_small (D := D) hR hC hP wide hwt hε hε2 hεm sign
            (Finset.mem_filter.1 hi).2 hs hcos
      _ = ((Finset.univ.filter (j < ·)).card : ℝ) * (X / (50 * m)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (X / (50 * m)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
      _ = X / 50 := by field_simp
  have hmar := margin_re_small (D := D) hR hC hP wide hwt hε hεm sign j hK2 hs hcos
  rw [margin] at hmar
  rw [barrier_re]
  linarith


/-- A geometry with given determinations of the bands on a column where the contours are read.
Source: `02-flags.tex:581–697`. -/
theorem geometry_reads_point_bands (H : PathEstimates P D N 4 start) (G : AngularGeometry P)
    (determination : G.determination = D) (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hwt : 2 ≤ w) (weight : G.sideWeight = w)
    (hεm : 0 < εmin) (least : εmin ≤ 1 / 2) (levels : ∀ j, εmin ≤ G.epsilon j ∧ 4 * G.epsilon j * εmin ≤ 1) (past : G.commonStart < u)
    (error : G.error.value u ≤ 1 / 2) (sign : Bool) (j : Fin m) {t : ℝ} (t0 : 0 ≤ t)
    (short : t ≤ 2 / P.rate j u) :
    (th (D sign j) sign j u t ≤ Real.pi / 2 → 1 ≤ ((D sign j).barrier j w G.sidePower (atHeight sign u t)).re →
      t ≤ (G.room sign j).side u) ∧
    (Real.cos (th (D sign j) sign j u t) ≤ G.epsilon j / P.rate j u → (G.room sign j).good u ≤ t) := by
  have Λ := hR.rate_pos' j
  have inside : (G.room sign j).start < u := (G.common_start sign j).trans_lt past
  have err1 : H.error.value u < 1 := by linarith [hR.err]
  have mono := th_strictMonoOn H sign (le_refl j) hR.start_lt err1
  have range (s : ℝ) (h0 : 0 ≤ s) (h : s ≤ 2 / P.rate j u) : s ∈ Ioo (-(4 / P.rate j u)) (4 / P.rate j u) := by
    have h1 : 2 / P.rate j u < 4 / P.rate j u := div_lt_div_of_pos_right (by norm_num) Λ
    exact ⟨by linarith [div_pos (show (0 : ℝ) < 4 by norm_num) Λ], by linarith⟩
  have order := (G.room sign j).ordered u inside
  have collar := (G.room sign j).collar_small u inside
  have positiveCollar := (G.room sign j).collar_positive u inside
  have positiveSide := (G.room sign j).side_positive u inside
  constructor
  · intro phase large
    by_contra! below
    set s := (G.room sign j).side u with hs
    have s0 : 0 ≤ s := by linarith
    have sshort : s ≤ 2 / P.rate j u := below.le.trans short
    have sabs : |s| ≤ 2 / P.rate j u := by rw [abs_of_nonneg s0]; exact sshort
    have hit : atHeight sign u s ∈ (G.room sign j).domain := by
      change (G.room sign j).start < (atHeight sign u s).re ∧
        (G.room sign j).lower (atHeight sign u s).re < signedHeight sign (atHeight sign u s) ∧
        signedHeight sign (atHeight sign u s) < (G.room sign j).upper (atHeight sign u s).re
      rw [atHeight_re, signedHeight_atHeight]
      exact ⟨inside, by linarith, by linarith⟩
    have small : ((D sign j).barrier j w G.sidePower (atHeight sign u s)).re ≤ 1 / 2 := by
      have a := G.side_approximation sign j _ hit
      rw [determination, weight, atHeight_re] at a
      have e := G.side_equation sign j u inside
      have r := (abs_le.mp ((Complex.abs_re_le_norm _).trans a)).1
      rw [Complex.sub_re, e] at r
      linarith
    have strict : th (D sign j) sign j u s < th (D sign j) sign j u t :=
      mono (range s s0 sshort) (range t t0 short) below
    by_cases level : G.epsilon j / (2 * P.rate j u) ≤ Real.cos (th (D sign j) sign j u s)
    · have := barrier_large_below_window_bands hR hC hP hwt (levels j).1 (levels j).2 hεm sign j G.sidePower_lower sabs level
      linarith
    · have nonneg (v : ℝ) (v0 : 0 ≤ v) (vs : v ≤ 2 / P.rate j u) : 0 ≤ th (D sign j) sign j u v :=
        (later_phase (D := D) hR le_rfl sign (le_refl j) (by rwa [abs_of_nonneg v0]) v0).1
      have anti := barrier_strictAntiOn (D := D) hR hC hP le_rfl hwt (levels j).2
        least (hεm.le.trans (levels j).1) sign j G.sidePower_lower G.sidePower_upper
        (a := s) (b := t) (fun v hv => by
          have v0 := s0.trans hv.1
          have vs := hv.2.trans short
          have low : th (D sign j) sign j u s ≤ th (D sign j) sign j u v := mono.monotoneOn (range s s0 sshort) (range v v0 vs) hv.1
          have high : th (D sign j) sign j u v ≤ th (D sign j) sign j u t := mono.monotoneOn (range v v0 vs) (range t t0 short) hv.2
          refine ⟨by rwa [abs_of_nonneg v0], v0, high.trans phase, ?_⟩
          have cosine := Real.cos_le_cos_of_nonneg_of_le_pi (nonneg s s0 sshort)
            ((high.trans phase).trans (by linarith [Real.pi_pos])) low
          exact cosine.trans (not_le.mp level).le)
      have := anti (left_mem_Icc.mpr below.le) (right_mem_Icc.mpr below.le) below
      simp only at this
      linarith
  · intro low
    by_contra! above
    set g := (G.room sign j).good u with hg
    have g0 : 0 < g := collar.1
    have hit : atHeight sign u g ∈ (G.room sign j).domain := by
      change (G.room sign j).start < (atHeight sign u g).re ∧
        (G.room sign j).lower (atHeight sign u g).re < signedHeight sign (atHeight sign u g) ∧
        signedHeight sign (atHeight sign u g) < (G.room sign j).upper (atHeight sign u g).re
      rw [atHeight_re, signedHeight_atHeight]
      exact ⟨inside, by linarith, by linarith⟩
    have gp := G.good_phase sign j u inside
    rw [determination] at gp
    change 0 < th (D sign j) sign j u g ∧ th (D sign j) sign j u g < Real.pi / 2 at gp
    have ge := G.good_equation sign j u inside
    rw [determination] at ge
    have gcos : Real.cos (th (D sign j) sign j u g) = G.epsilon j / P.rate j u := by
      rw [← ge]
      change Real.cos (lateralSign sign * ((D sign j).logarithm j (atHeight sign u g)).im) = _
      cases sign <;> simp [lateralSign, Real.cos_neg, hg]
    have im := G.angular_imaginary sign j j _ le_rfl hit
    rw [determination, atHeight_re, abs_atHeight_im, abs_of_pos g0, atHeight_im] at im
    have width : g < 4 / P.rate j u := by
      rw [lt_div_iff₀ Λ]
      have e : |th (D sign j) sign j u g - g * P.rate j u| ≤ G.error.value u * g * P.rate j u := by
        have eq : th (D sign j) sign j u g - g * P.rate j u =
            lateralSign sign * (((D sign j).logarithm j (atHeight sign u g)).im - lateralSign sign * g * P.rate j u) := by
          change lateralSign sign * ((D sign j).logarithm j (atHeight sign u g)).im - _ = _
          have := lateralSign_sq sign
          linear_combination (g * P.rate j u) * this
        rw [eq, abs_mul, abs_lateralSign, one_mul]
        exact im
      have b := (abs_le.mp e).1
      have gΛ : 0 ≤ g * P.rate j u := by positivity
      have half := mul_le_mul_of_nonneg_right error gΛ
      have pi := Real.pi_lt_d2
      nlinarith [gp.2]
    have gin : g ∈ Ioo (-(4 / P.rate j u)) (4 / P.rate j u) :=
      ⟨by linarith [div_pos (show (0 : ℝ) < 4 by norm_num) Λ], width⟩
    have strict : th (D sign j) sign j u t < th (D sign j) sign j u g := mono (range t t0 short) gin above
    have nonneg : 0 ≤ th (D sign j) sign j u t :=
      (later_phase (D := D) hR le_rfl sign (le_refl j) (by rwa [abs_of_nonneg t0]) t0).1
    have cosine := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two nonneg gp.2.le strict
    linarith

end Column

/-- A point with the trial readings of the determinations of its band and of the passed bands is in the room of its band, below the side and above the
collars of the passed bands, for every geometry with this determination, this side weight, this side
power and these join angles. Source: `02-flags.tex:581–697`. -/
theorem TrialReads.usable_bands {Q : FreePath F} {D : Bool → Fin m → BandDetermination Q} {w power : ℝ} {join : Fin m → ℝ}
    {sign : Bool} {j : Fin m} {z : ℂ} {passed : Set (Fin m)} (reads : TrialReads (D sign j) w power join sign j z passed)
    (enter : ∀ p ∈ passed, TrialReads (D sign p) w power join sign j z passed)
    (upward : 0 ≤ signedHeight sign z) {N Pw : ℕ} {start C εmin : ℝ}
    (H : PathEstimates Q D N 4 start) (G : AngularGeometry Q)
    (determination : G.determination = D) (hR : Regime H C Pw w εmin z.re) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hwt : 2 ≤ w) (weight : G.sideWeight = w) (sidePower : G.sidePower = power)
    (hεm : 0 < εmin) (least : εmin ≤ 1 / 2) (levels : ∀ j, εmin ≤ G.epsilon j ∧ 4 * G.epsilon j * εmin ≤ 1) (past : G.commonStart < z.re)
    (error : G.error.value z.re ≤ 1 / 2) (joins : ∀ i, join i ≤ G.epsilon i) :
    (z ∈ (G.room sign j).domain ∧ signedHeight sign z ≤ (G.room sign j).side z.re) ∧
      ∀ p ∈ passed, (G.room sign p).good z.re + (G.room sign p).collarWidth z.re < signedHeight sign z := by
  have back : atHeight sign z.re (signedHeight sign z) = z := atHeight_signedHeight sign z
  have size : |z.im| = signedHeight sign z := by
    have h := abs_atHeight_im sign z.re (signedHeight sign z)
    rw [back, abs_of_nonneg upward] at h
    exact h
  have inside : (G.room sign j).start < z.re := (G.common_start sign j).trans_lt past
  have below : signedHeight sign z ≤ (G.room sign j).side z.re := by
    refine (geometry_reads_point_bands H G determination hR hC hP hwt weight hεm least levels past error sign j upward
      (size ▸ reads.short)).1 ?_ ?_
    · have h := reads.phase.le
      have e : th (D sign j) sign j z.re (signedHeight sign z) = lateralSign sign * ((D sign j).logarithm j z).im := by
        rw [th, lg, back]
      rw [e]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_lateralSign, one_mul]
      exact h
    · rw [back, sidePower]
      exact reads.barrier
  have above (p : Fin m) (hp : p ∈ passed) :
      (G.room sign p).good z.re + (G.room sign p).collarWidth z.re < signedHeight sign z := by
    obtain ⟨t, t0, under, short, cosine⟩ := (enter p hp).entering p hp
    have rate := hR.rate_pos' p
    have paid : join p / (2 * Q.rate p z.re) ≤ G.epsilon p / (2 * Q.rate p z.re) :=
      div_le_div_of_nonneg_right (joins p) (by positivity)
    refine lt_of_le_of_lt (AngularGeometry.good_add_collar_le G sign p past error ?_
      (by rw [determination]; exact cosine.trans paid)) under
    refine (geometry_reads_point_bands H G determination hR hC hP hwt weight hεm least levels past error sign p t0.le short).2 ?_
    have e : Real.cos (th (D sign p) sign p z.re t) = Real.cos ((D sign p).logarithm p (atHeight sign z.re t)).im := by
      rw [th, lg]
      cases sign <;> simp [lateralSign, Real.cos_neg]
    rw [e]
    exact (cosine.trans paid).trans (div_le_div_of_nonneg_left (G.epsilon_positive p).le rate (by linarith))
  refine ⟨⟨⟨inside, ?_, ?_⟩, below⟩, above⟩
  · by_cases root : j.val = 0
    · have h := (G.root_ray j root sign z.re inside).2.1
      have zero : signedHeight sign ((z.re : ℝ) : ℂ) = 0 := by cases sign <;> simp [signedHeight]
      rw [zero, Complex.ofReal_re] at h
      exact h.trans_le upward
    · have h0 : 0 < j.val := Nat.pos_of_ne_zero root
      let p : Fin m := ⟨j.val - 1, by omega⟩
      have good := above p (reads.previous h0)
      have edge := G.entering_boundary sign j h0 z.re past
      have collar := (G.room sign p).collar_positive z.re ((G.common_start sign p).trans_lt past)
      change (G.room sign j).lower z.re = (G.room sign p).good z.re - (G.room sign p).collarWidth z.re at edge
      rw [edge]
      linarith [good]
  · have order := (G.room sign j).ordered z.re inside
    have side := (G.room sign j).side_positive z.re inside
    linarith [order.2.2]

#print axioms barrier_large_below_window_bands
#print axioms geometry_reads_point_bands
#print axioms TrialReads.usable_bands

end Hilbert16.CleanRoom

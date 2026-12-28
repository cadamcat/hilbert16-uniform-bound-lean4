import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSideStability
import Hilbert16.CleanRoom.Calculus.SidePowerReserve
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialContourReads
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
/-! # A trial has its point in its own usable band

The reference member has the point below its side, with a smaller side power and a larger side
weight. The finite common real jets make the logarithms of the trial so close there that its own
barrier is positive at the point. The collar of every band of the trial whose lower collar edge in the
reference member is passed lies below the point, because the join angles of the reference are smaller.
Source: `02-flags.tex:581–634,659–697,729–774`; `04-calculus.tex:795–855,927–939`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The readings of one determination at a point which put the point below the side of its own band
and above the collars of the passed bands, the previous band among them. -/
structure TrialReads {Q : FreePath F} (D : BandDetermination Q) (w power : ℝ) (join : Fin m → ℝ)
    (sign : Bool) (j : Fin m) (z : ℂ) (passed : Set (Fin m)) : Prop where
  short : |z.im| ≤ 2 / Q.rate j z.re
  phase : |(D.logarithm j z).im| < Real.pi / 2
  barrier : 1 ≤ (D.barrier j w power z).re
  previous : ∀ h : 0 < j.val, (⟨j.val - 1, by omega⟩ : Fin m) ∈ passed
  entering : ∀ p ∈ passed, ∃ t : ℝ, 0 < t ∧ t < signedHeight sign z ∧ t ≤ 2 / Q.rate p z.re ∧
    Real.cos (D.logarithm p (atHeight sign z.re t)).im ≤ join p / (2 * Q.rate p z.re)

/-- A height at which the cosine of the phase is at most half of its value on the good contour lies above the
collar of the band. Source: `02-flags.tex:581–597`; `03-separation.tex:36–54`. -/
theorem AngularGeometry.good_add_collar_le {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (p : Fin m) {u t : ℝ}
    (past : G.commonStart < u) (error : G.error.value u ≤ 1 / 2) (over : (G.room sign p).good u ≤ t)
    (cosine : Real.cos ((G.determination sign p).logarithm p (atHeight sign u t)).im ≤ G.epsilon p / (2 * P.rate p u)) :
    (G.room sign p).good u + (G.room sign p).collarWidth u ≤ t := by
  have started : (G.room sign p).start < u := (G.common_start sign p).trans_lt past
  have order := (G.room sign p).ordered u started
  have side := (G.room sign p).side_positive u started
  have collar := (G.room sign p).collar_positive u started
  have rate : 0 < P.rate p u := G.rates_positive sign p u started
  have e0 := G.epsilon_positive p
  rcases le_or_gt ((G.room sign p).upper u) t with high | low
  · linarith [order.2.1, order.2.2]
  let good := (G.room sign p).good u
  let phase := Hilbert16.PackageProofs.WeightedMaximum.signedPhase G sign p p u
  have hit (s : ℝ) (hs : s ∈ Icc good t) : atHeight sign u s ∈ (G.room sign p).domain := by
    change (G.room sign p).start < (atHeight sign u s).re ∧
      (G.room sign p).lower (atHeight sign u s).re < signedHeight sign (atHeight sign u s) ∧
      signedHeight sign (atHeight sign u s) < (G.room sign p).upper (atHeight sign u s).re
    rw [atHeight_re, signedHeight_atHeight]
    exact ⟨started, by linarith [order.1, hs.1], hs.2.trans_lt low⟩
  have cosPhase (s : ℝ) : Real.cos (phase s) = Real.cos ((G.determination sign p).logarithm p (atHeight sign u s)).im := by
    change Real.cos (lateralSign sign * _) = _
    cases sign <;> simp [lateralSign, Real.cos_neg]
  have speed (s : ℝ) (hs : s ∈ Icc good t) : ‖fderiv ℝ (fun q => ((G.determination sign p).logarithm p q).im)
      (atHeight sign u s) Complex.I‖ ≤ 3 / 2 * P.rate p u := by
    have h := G.angular_speed sign p p _ le_rfl (hit s hs)
    rw [atHeight_re] at h
    have pay := mul_le_mul_of_nonneg_right error rate.le
    have h' := abs_le.mp h
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h'.1, h'.2]
  have lipschitz := (convex_Icc good t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (Hilbert16.PackageProofs.WeightedMaximum.hasDerivAt_signedPhase G (l := p) (hit s hs)).hasDerivWithinAt)
    speed (left_mem_Icc.mpr over) (right_mem_Icc.mpr over)
  change ‖phase t - phase good‖ ≤ _ at lipschitz
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr over)] at lipschitz
  have far := (abs_le.mp ((Real.abs_cos_sub_cos_le (phase t) (phase good)).trans lipschitz)).1
  rw [cosPhase, cosPhase, G.good_equation sign p u started] at far
  have half : G.epsilon p / (2 * P.rate p u) = G.epsilon p / P.rate p u / 2 := by field_simp
  have drop : G.epsilon p / P.rate p u / 2 ≤ 3 / 2 * P.rate p u * (t - good) := by linarith
  have width := G.collar_width_quarter sign p u started
  have paid : G.epsilon p / (4 * P.rate p u ^ 2) ≤ t - good := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_div, div_le_iff₀ (by positivity)] at drop
    nlinarith [sq_nonneg (P.rate p u), sub_nonneg.mpr over, mul_nonneg (sub_nonneg.mpr over) (sq_nonneg (P.rate p u))]
  change good + _ ≤ t
  linarith

/-- A point with the trial readings is in the room of its band, below the side and above the
collars of the passed bands, for every geometry with this determination, this side weight, this side
power and these join angles. Source: `02-flags.tex:581–697`. -/
theorem TrialReads.usable {Q : FreePath F} {D : BandDetermination Q} {w power : ℝ} {join : Fin m → ℝ}
    {sign : Bool} {j : Fin m} {z : ℂ} {passed : Set (Fin m)} (reads : TrialReads D w power join sign j z passed)
    (upward : 0 ≤ signedHeight sign z) {N Pw : ℕ} {start C εmin : ℝ}
    (H : PathEstimates Q (fun _ _ => D) N 4 start) (G : AngularGeometry Q)
    (determination : G.determination = fun _ _ => D) (hR : Regime H C Pw w εmin z.re) (hC : H.constant ≤ C)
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
    refine (geometry_reads_point H G determination hR hC hP hwt weight hεm least levels past error sign j upward
      (size ▸ reads.short)).1 ?_ ?_
    · have h := reads.phase.le
      have e : th D sign j z.re (signedHeight sign z) = lateralSign sign * (D.logarithm j z).im := by
        rw [th, lg, back]
      rw [e]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_lateralSign, one_mul]
      exact h
    · rw [back, sidePower]
      exact reads.barrier
  have above (p : Fin m) (hp : p ∈ passed) :
      (G.room sign p).good z.re + (G.room sign p).collarWidth z.re < signedHeight sign z := by
    obtain ⟨t, t0, under, short, cosine⟩ := reads.entering p hp
    have rate := hR.rate_pos' p
    have paid : join p / (2 * Q.rate p z.re) ≤ G.epsilon p / (2 * Q.rate p z.re) :=
      div_le_div_of_nonneg_right (joins p) (by positivity)
    refine lt_of_le_of_lt (AngularGeometry.good_add_collar_le G sign p past error ?_
      (by rw [determination]; exact cosine.trans paid)) under
    refine (geometry_reads_point H G determination hR hC hP hwt weight hεm least levels past error sign p t0.le short).2 ?_
    have e : Real.cos (th D sign p z.re t) = Real.cos (D.logarithm p (atHeight sign z.re t)).im := by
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

variable {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- A room of a band is not higher than twice the angular scale once the angular error is small.
Source: `02-flags.tex:352–364,581–619`. -/
theorem AngularGeometry.room_height_le {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (inside : z ∈ (G.room sign j).domain) (small : G.error.value z.re ≤ 1 / 100) :
    |z.im| ≤ 2 / P.rate j z.re := by
  have started : (G.room sign j).start < z.re := inside.1
  have rate : 0 < P.rate j z.re := G.rates_positive sign j z.re started
  have phase := Hilbert16.PackageProofs.WeightedMaximum.abs_logarithm_im_lt_pi_div_two_on_band G le_rfl inside
    (small.trans (by norm_num))
  have im := G.angular_imaginary sign j j z le_rfl inside
  have product : |z.im * P.rate j z.re| = |z.im| * P.rate j z.re := by rw [abs_mul, abs_of_pos rate]
  have pay := mul_le_mul_of_nonneg_right small (mul_nonneg (abs_nonneg z.im) rate.le)
  rw [← mul_assoc] at pay
  have tri := abs_sub_abs_le_abs_sub (z.im * P.rate j z.re) ((G.determination sign j).logarithm j z).im
  rw [abs_sub_comm (z.im * P.rate j z.re), product] at tri
  rw [le_div_iff₀ rate]
  linarith [Real.pi_lt_d2]

/-- One common threshold gives the readings in the own band at every usable point of the family, for
every determination whose backgrounds agree there with those of the member to the eighth order.
Source: `02-flags.tex:597–634,659–697,729–774`; `04-calculus.tex:795–855,927–939`. -/
theorem controlledFamily_trialOwn_at (A : ControlledPacketTests F b R ι) {L w inner power : ℝ}
    (hL : 0 ≤ L) (hw : 0 ≤ w) (less : inner < power) (top : power ≤ 4) (powerLow : 2 ≤ power) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a sign j z, z ∈ usablePacketBand (A.test a) sign j → H.Ready (A.test a).path z.re →
        w ≤ (A.test a).geometry.sideWeight → (A.test a).geometry.sidePower ≤ inner →
        ∀ (Q : FreePath F) (D : BandDetermination Q), z ∈ D.domain → Q.freeLog z = (A.test a).path.freeLog z →
        (∀ l, j ≤ l → ‖D.background z l - ((A.test a).geometry.determination sign j).background z l‖ ≤ L * |z.im| ^ 8) →
        |z.im| ≤ 2 / (A.test a).path.rate j z.re ∧ |(D.logarithm j z).im| < Real.pi / 2 ∧
          1 ≤ (D.barrier j w power z).re ∧ 1 ≤ (D.logarithm j z).re := by
  let factor : ℝ := 2 + power + w * m
  have factor0 : 0 < factor := by dsimp [factor]; positivity
  let ε : ℝ := min (1 / 32) (1 / (16 * Real.exp 3 * factor))
  have ε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have ε_cost : Real.exp 3 * factor * ε ≤ 1 / 16 := by
    calc _ ≤ Real.exp 3 * factor * (1 / (16 * Real.exp 3 * factor)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  have gap0 : 0 < power - inner := by linarith
  obtain ⟨V, growth⟩ := eventually_atTop.mp (tendsto_atTop.1 (Real.tendsto_exp_div_pow_atTop 5) (32 : ℝ))
  let floor := max 12 (max (V + 1) ((22 : ℝ) ^ (power - inner)⁻¹ + 1))
  have floor12 : 12 ≤ floor := le_max_left _ _
  have floorV : V + 1 ≤ floor := (le_max_left _ _).trans (le_max_right _ _)
  have floorP : (22 : ℝ) ^ (power - inner)⁻¹ + 1 ≤ floor :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨H₀, common₀, late⟩ := controlledFamily_lateFloors A floor (show (0 : ℝ) < 1 / 100 by norm_num)
  choose H₁ common₁ own using fun j : Fin m => controlledFamily_logPerturbation_of_order A j 6 0 hL ε0
  let Hs : RateThreshold m := ⟨(List.finRange m).flatMap fun j => (H₁ j).comparisons⟩
  refine ⟨⟨H₀.comparisons ++ Hs.comparisons⟩, common₀.append (CommonFar.flat _ H₁ fun j _ => common₁ j), ?_⟩
  intro a sign j z usable ready weight sidePower Q D domain free backgrounds
  obtain ⟨ready₀, readyS⟩ := (RateThreshold.ready_append H₀ Hs).mp ready
  let T := A.test a
  let G := T.geometry
  let P := T.path
  obtain ⟨inside, below⟩ := usable
  have started : (G.room sign j).start < z.re := inside.1
  have past : G.commonStart < z.re := (G.common_start sign j) ▸ started
  obtain ⟨familyError, large, gaps⟩ := late a z.re (G.path_start.trans_lt past) ready₀
  have err : G.error.value z.re ≤ 1 / 100 := (A.geometry_error_le_of_mem_room inside).trans familyError
  have err0 := G.error.nonnegative z.re
  have short := AngularGeometry.room_height_le G inside err
  -- the own logarithms
  let E := G.determination sign j
  let f := P.referenceLog j z.re
  let y := (E.logarithm j z).re
  have realError (l : Fin m) (hl : j ≤ l) := abs_le.mp (G.angular_real sign j l z hl inside)
  have f12 : floor ≤ f := (large j).1
  have yLow : f - 1 / 100 ≤ y := by linarith [(realError j le_rfl).1]
  have yHigh : y ≤ f + 1 / 100 := by linarith [(realError j le_rfl).2]
  have y10 : 10 ≤ y := by linarith
  have y0 : 0 < y := by linarith
  have grown : 32 ≤ Real.exp y / y ^ 5 := growth y (by linarith)
  have powerLarge : 22 ≤ y ^ (power - inner) := by
    have h := Real.rpow_le_rpow (by positivity) (show (22 : ℝ) ^ (power - inner)⁻¹ ≤ y by linarith) gap0.le
    rwa [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ gap0.ne', Real.rpow_one] at h
  obtain ⟨reserve, scale⟩ := usableBand_reserve G inside below weight sidePower less top (err.trans (by norm_num))
    y10 powerLarge
  let δ := ε / (1 + f) ^ 6
  have power6 : y ^ 5 ≤ (1 + f) ^ 6 := by
    calc y ^ 5 ≤ (1 + f) ^ 5 := pow_le_pow_left₀ y0.le (by linarith) 5
      _ ≤ (1 + f) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have y5 : 0 < y ^ 5 := pow_pos y0 5
  have δ0 : 0 ≤ δ := div_nonneg ε0.le (pow_nonneg (by linarith) _)
  have δy : δ ≤ ε / y ^ 5 := div_le_div_of_nonneg_left ε0.le y5 power6
  have close (l : Fin m) (hl : j ≤ l) : ‖D.logarithm l z - E.logarithm l z‖ ≤ δ := by
    have h := own j a sign z inside (RateThreshold.ready_flat _ H₁ readyS (List.mem_finRange j)) Q D
      domain free backgrounds l hl
    simpa only [pow_zero, mul_one] using h
  have δ1 : δ ≤ 1 := by
    refine δy.trans ((div_le_self ε0.le (one_le_pow₀ (by linarith))).trans ?_)
    exact (min_le_left _ _).trans (by norm_num)
  have realClose (l : Fin m) (hl : j ≤ l) : |(D.logarithm l z).re - (E.logarithm l z).re| ≤ δ := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (D.logarithm l z - E.logarithm l z)).trans (close l hl)
  have upper (l : Fin m) (hl : j ≤ l) : (E.logarithm l z).re ≤ y + 3 ∧ (D.logarithm l z).re ≤ y + 3 := by
    have order : P.referenceLog l z.re ≤ f := by
      rcases hl.lt_or_eq with after | same
      · linarith [gaps j l after]
      · rw [← same]
    have h1 := (realError l hl).2
    have h2 := (abs_le.mp (realClose l hl)).2
    constructor <;> linarith
  have grownHalf : 2 ≤ Real.exp y / (16 * y ^ 5) := by
    rw [show Real.exp y / (16 * y ^ 5) = (Real.exp y / y ^ 5) / 16 by field_simp]
    linarith
  have half : Real.exp y / (8 * y ^ 5) = 2 * (Real.exp y / (16 * y ^ 5)) := by field_simp; norm_num
  have ownLog : 1 ≤ (D.logarithm j z).re := by
    have h := (abs_le.mp (realClose j le_rfl)).1
    change -δ ≤ _ - y at h
    linarith
  refine ⟨short, ?_, ?_, ownLog⟩
  · -- the own phase stays below the vertical
    have cosine : 1 / (16 * y ^ 5) ≤ Real.cos (E.logarithm j z).im := by
      have e : (E.scale j z).re = Real.exp y * Real.cos (E.logarithm j z).im := by
        rw [BandDetermination.scale, Complex.exp_re]
      change Real.exp y / (8 * y ^ 5) ≤ (E.scale j z).re + _ at scale
      rw [e, half] at scale
      have h : Real.exp y * (1 / (16 * y ^ 5)) ≤ Real.exp y * Real.cos (E.logarithm j z).im := by
        rw [mul_one_div]; linarith
      exact le_of_mul_le_mul_left h (Real.exp_pos y)
    have phaseClose : |(D.logarithm j z).im - (E.logarithm j z).im| ≤ δ := by
      simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (D.logarithm j z - E.logarithm j z)).trans (close j le_rfl)
    have small : δ ≤ 1 / (32 * y ^ 5) := by
      refine δy.trans ?_
      calc ε / y ^ 5 ≤ (1 / 32) / y ^ 5 := div_le_div_of_nonneg_right (min_le_left _ _) y5.le
        _ = _ := by field_simp
    have cosD : 0 < Real.cos (D.logarithm j z).im := by
      have h := (abs_le.mp ((Real.abs_cos_sub_cos_le (D.logarithm j z).im (E.logarithm j z).im).trans phaseClose)).1
      have e : 1 / (16 * y ^ 5) = 2 * (1 / (32 * y ^ 5)) := by field_simp; norm_num
      have : 0 < 1 / (32 * y ^ 5) := by positivity
      linarith
    have phase := Hilbert16.PackageProofs.WeightedMaximum.abs_logarithm_im_lt_pi_div_two_on_band G le_rfl inside
      (err.trans (by norm_num))
    change |(E.logarithm j z).im| < _ at phase
    by_contra! beyond
    have upperPhase : |(D.logarithm j z).im| ≤ Real.pi / 2 + 1 := by
      have := abs_sub_abs_le_abs_sub (D.logarithm j z).im (E.logarithm j z).im
      linarith
    have := Real.cos_nonpos_of_pi_div_two_le_of_le beyond (by linarith [Real.pi_gt_three])
    rw [Real.cos_abs] at this
    linarith
  · -- the own barrier
    have own0 : 1 ≤ (E.logarithm j z).re := by change 1 ≤ y; linarith
    have ownD : 1 ≤ (D.logarithm j z).re := by
      have h := (abs_le.mp (realClose j le_rfl)).1
      change -δ ≤ _ - y at h
      linarith
    have change0 := angularBarrier_difference_le E D j z (A := w) (K := power) (M := y + 3)
      (by linarith) δ0 own0 ownD upper close
    have count : |w| * ((Finset.univ.filter (j < ·)).card : ℝ) ≤ w * m := by
      rw [abs_of_nonneg hw]
      apply mul_le_mul_of_nonneg_left _ hw
      have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have total : ‖D.barrier j w power z - E.barrier j w power z‖ ≤ Real.exp y / (16 * y ^ 5) := by
      refine change0.trans ?_
      calc _ ≤ Real.exp (y + 3) * factor * (ε / y ^ 5) := by
            apply mul_le_mul _ δy δ0 (by positivity)
            exact mul_le_mul_of_nonneg_left (by dsimp only [factor]; linarith) (Real.exp_pos _).le
        _ = Real.exp y / y ^ 5 * (Real.exp 3 * factor * ε) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp y / y ^ 5 * (1 / 16) := mul_le_mul_of_nonneg_left ε_cost (by positivity)
        _ = _ := by field_simp
    have real := (abs_le.mp ((Complex.abs_re_le_norm _).trans total)).1
    rw [Complex.sub_re] at real
    change Real.exp y / (8 * y ^ 5) ≤ (E.barrier j w power z).re + _ at reserve
    rw [half] at reserve
    linarith

/-- The same readings for determinations on a strip, whose backgrounds agree with those of the member on the
whole column. Source: `02-flags.tex:597–634,659–697,729–774`; `04-calculus.tex:795–855,927–939`. -/
theorem controlledFamily_trialOwn (A : ControlledPacketTests F b R ι) {L w inner power width : ℝ}
    (hL : 0 ≤ L) (hw : 0 ≤ w) (less : inner < power) (top : power ≤ 4) (powerLow : 2 ≤ power)
    (positive : 0 < width) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a sign j z, z ∈ usablePacketBand (A.test a) sign j → H.Ready (A.test a).path z.re →
        w ≤ (A.test a).geometry.sideWeight → (A.test a).geometry.sidePower ≤ inner →
        ∀ (Q : FreePath F) (D : BandDetermination Q), (∀ x : ℂ, |x.im| < width → x ∈ D.domain) →
        Q.freeLog = (A.test a).path.freeLog →
        (∀ band x, x.re = z.re → x ∈ ((A.test a).geometry.room sign band).domain → |x.im| < width →
          ∀ l, band ≤ l → ‖D.background x l - ((A.test a).geometry.determination sign band).background x l‖ ≤
            L * |x.im| ^ 8) →
        |z.im| ≤ 2 / (A.test a).path.rate j z.re ∧ |(D.logarithm j z).im| < Real.pi / 2 ∧
          1 ≤ (D.barrier j w power z).re := by
  obtain ⟨H₀, common₀, late⟩ := controlledFamily_lateFloors A (2 / width + 1) (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨H₁, common₁, reads⟩ := controlledFamily_trialOwn_at A hL hw less top powerLow
  refine ⟨⟨H₀.comparisons ++ H₁.comparisons⟩, common₀.append common₁, ?_⟩
  intro a sign j z usable ready weight sidePower Q D domain free backgrounds
  obtain ⟨ready₀, ready₁⟩ := (RateThreshold.ready_append H₀ H₁).mp ready
  let G := (A.test a).geometry
  have inside := usable.1
  obtain ⟨familyError, large, _⟩ := late a z.re (G.path_start.trans_lt ((G.common_start sign j) ▸ inside.1)) ready₀
  have short := AngularGeometry.room_height_le G inside ((A.geometry_error_le_of_mem_room inside).trans familyError)
  have thin : |z.im| < width := by
    have r : 2 / width < (A.test a).path.rate j z.re := by linarith [(large j).2]
    have r0 : 0 < (A.test a).path.rate j z.re := lt_trans (by positivity) r
    refine short.trans_lt ?_
    rw [div_lt_iff₀ r0]
    rw [div_lt_iff₀ positive] at r
    linarith
  obtain ⟨h₁, h₂, h₃, _⟩ := reads a sign j z usable ready₁ weight sidePower Q D (domain z thin) (congrFun free z)
    (backgrounds j z rfl inside thin)
  exact ⟨h₁, h₂, h₃⟩

/-- One common threshold puts the collar of a band of the trial below every usable point of the
family that lies above the lower edge of the collar of this band. Source: `02-flags.tex:581–597,659–697,729–774`; `04-calculus.tex:795–855`. -/
theorem controlledFamily_trialEntering (A : ControlledPacketTests F b R ι) {L width : ℝ}
    (hL : 0 ≤ L) (positive : 0 < width) (join : Fin m → ℝ) (joins : ∀ i, 0 < join i) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a sign j z, z ∈ usablePacketBand (A.test a) sign j → H.Ready (A.test a).path z.re →
        (∀ i, (A.test a).geometry.epsilon i ≤ join i / 4) →
        ∀ (Q : FreePath F) (D : BandDetermination Q), (∀ x : ℂ, |x.im| < width → x ∈ D.domain) →
        Q.freeLog = (A.test a).path.freeLog →
        (∀ band x, x.re = z.re → x ∈ ((A.test a).geometry.room sign band).domain → |x.im| < width →
          ∀ l, band ≤ l → ‖D.background x l - ((A.test a).geometry.determination sign band).background x l‖ ≤
            L * |x.im| ^ 8) →
        ∀ p : Fin m, ((A.test a).geometry.room sign p).good z.re - ((A.test a).geometry.room sign p).collarWidth z.re <
          signedHeight sign z → ∃ t : ℝ, 0 < t ∧ t < signedHeight sign z ∧ t ≤ 2 / (A.test a).path.rate p z.re ∧
          Real.cos (D.logarithm p (atHeight sign z.re t)).im ≤ join p / (2 * (A.test a).path.rate p z.re) := by
  let floor := max 12 (2 / width + 1)
  have floor12 : 12 ≤ floor := le_max_left _ _
  have floorW : 2 / width + 1 ≤ floor := le_max_right _ _
  obtain ⟨H₀, common₀, late⟩ := controlledFamily_lateFloors A floor (show (0 : ℝ) < 1 / 100 by norm_num)
  choose H₂ common₂ entering using fun p : Fin m =>
    controlledFamily_logPerturbation_of_order A p 4 2 hL (show 0 < join p / 8 by linarith [joins p])
  let Ht : RateThreshold m := ⟨(List.finRange m).flatMap fun j => (H₂ j).comparisons⟩
  refine ⟨⟨H₀.comparisons ++ Ht.comparisons⟩, common₀.append (CommonFar.flat _ H₂ fun j _ => common₂ j), ?_⟩
  intro a sign j z usable ready angles Q D domain free backgrounds p over
  obtain ⟨ready₀, readyT⟩ := (RateThreshold.ready_append H₀ Ht).mp ready
  let T := A.test a
  let G := T.geometry
  let P := T.path
  obtain ⟨inside, below⟩ := usable
  have started : (G.room sign j).start < z.re := inside.1
  have past : G.commonStart < z.re := (G.common_start sign j) ▸ started
  obtain ⟨familyError, large, -⟩ := late a z.re (G.path_start.trans_lt past) ready₀
  have err : G.error.value z.re ≤ 1 / 100 := (A.geometry_error_le_of_mem_room inside).trans familyError
  have inWidth (i : Fin m) {x : ℂ} (hx : |x.im| ≤ 2 / P.rate i z.re) : |x.im| < width := by
    have r : 2 / width < P.rate i z.re := by linarith [(large i).2]
    have r0 : 0 < P.rate i z.re := lt_trans (by positivity) r
    refine hx.trans_lt ?_
    rw [div_lt_iff₀ r0]
    rw [div_lt_iff₀ positive] at r
    linarith
  let room := G.room sign p
  let good := room.good z.re
  let collar := room.collarWidth z.re
  have startedP : room.start < z.re := (G.common_start sign p).trans_lt past
  have order := room.ordered z.re startedP
  have small := room.collar_small z.re startedP
  have collar0 : 0 < collar := room.collar_positive z.re startedP
  have side0 := room.side_positive z.re startedP
  let t := good - collar
  have t0 : 0 < t := by have := small.1; have := small.2; change 0 < good - collar; linarith
  have hit (s : ℝ) (low : t ≤ s) (high : s ≤ good) : atHeight sign z.re s ∈ room.domain := by
    change room.start < (atHeight sign z.re s).re ∧ room.lower (atHeight sign z.re s).re < signedHeight sign (atHeight sign z.re s) ∧
      signedHeight sign (atHeight sign z.re s) < room.upper (atHeight sign z.re s).re
    rw [atHeight_re, signedHeight_atHeight]
    exact ⟨startedP, order.1.trans_le low, by linarith [order.2.1, order.2.2]⟩
  have under : t < signedHeight sign z := over
  let Λ := P.rate p z.re
  have Λ12 : 12 ≤ Λ := floor12.trans (large p).2
  have Λ0 : 0 < Λ := by linarith
  let x := atHeight sign z.re t
  have xre : x.re = z.re := atHeight_re _ _ _
  have xin : x ∈ room.domain := hit t le_rfl (by change good - collar ≤ good; linarith)
  have xshort : |x.im| ≤ 2 / P.rate p z.re := by
    have h := AngularGeometry.room_height_le G xin (by rw [xre]; exact err)
    rwa [xre] at h
  refine ⟨t, t0, under, ?_, ?_⟩
  · have h := xshort
    rwa [show |x.im| = |t| from abs_atHeight_im _ _ _, abs_of_pos t0] at h
  -- the cosine of the member at the edge
  let phase := Hilbert16.PackageProofs.WeightedMaximum.signedPhase G sign p p z.re
  have cosPhase (s : ℝ) : Real.cos (phase s) = Real.cos ((G.determination sign p).logarithm p (atHeight sign z.re s)).im := by
    change Real.cos (lateralSign sign * _) = _
    cases sign <;> simp [lateralSign, Real.cos_neg]
  have derivative (s : ℝ) (hs : s ∈ Icc t good) :=
    Hilbert16.PackageProofs.WeightedMaximum.hasDerivAt_signedPhase G (l := p) (hit s hs.1 hs.2)
  have lipschitz : |phase t - phase good| ≤ 2 * Λ * collar := by
    have bound : ∀ s ∈ Icc t good, ‖fderiv ℝ (fun q => ((G.determination sign p).logarithm p q).im)
        (atHeight sign z.re s) Complex.I‖ ≤ 2 * Λ := by
      intro s hs
      have speed := G.angular_speed sign p p _ le_rfl (hit s hs.1 hs.2)
      rw [atHeight_re] at speed
      have pay := mul_le_mul_of_nonneg_right err Λ0.le
      have h := abs_le.mp speed
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h.1, h.2]
    have h := (convex_Icc t good).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (derivative s hs).hasDerivWithinAt) bound
      (right_mem_Icc.mpr (by change good - collar ≤ good; linarith))
      (left_mem_Icc.mpr (by change good - collar ≤ good; linarith))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    have e : |t - good| = collar := by
      rw [show t - good = -collar by change good - collar - good = _; ring, abs_neg, abs_of_pos collar0]
    rwa [e] at h
  have e0 := G.epsilon_positive p
  have collarSmall : 2 * Λ * collar ≤ G.epsilon p / (2 * Λ) := by
    have h := G.collar_width_quarter sign p z.re startedP
    calc 2 * Λ * collar ≤ 2 * Λ * (G.epsilon p / (4 * Λ ^ 2)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp; norm_num
  have member : Real.cos ((G.determination sign p).logarithm p x).im ≤ 3 * G.epsilon p / (2 * Λ) := by
    have h := (abs_le.mp ((Real.abs_cos_sub_cos_le (phase t) (phase good)).trans lipschitz)).2
    rw [cosPhase, cosPhase, G.good_equation sign p z.re startedP] at h
    have e : 3 * G.epsilon p / (2 * Λ) = G.epsilon p / Λ + G.epsilon p / (2 * Λ) := by field_simp; norm_num
    rw [e]
    change Real.cos ((G.determination sign p).logarithm p x).im - G.epsilon p / Λ ≤ _ at h
    linarith
  have near := entering p a sign x xin
    (by rw [xre]; exact RateThreshold.ready_flat _ H₂ readyT (List.mem_finRange p)) Q D
    (domain x (inWidth p xshort)) (congrFun free x) (backgrounds p x xre xin (inWidth p xshort)) p le_rfl
  rw [xre] at near
  have cheap : join p / 8 / ((1 + P.referenceLog p z.re) ^ 4 * Λ ^ 2) ≤ join p / (8 * Λ) := by
    have q0 := joins p
    rw [div_div]
    apply div_le_div_of_nonneg_left q0.le (by positivity)
    have one : 1 ≤ (1 + P.referenceLog p z.re) ^ 4 := one_le_pow₀ (by linarith [(large p).1])
    have sq : Λ ≤ Λ ^ 2 := by nlinarith
    have := mul_le_mul one sq Λ0.le (zero_le_one.trans one)
    linarith
  have phaseNear := (Complex.abs_im_le_norm _).trans (near.trans cheap)
  rw [Complex.sub_im] at phaseNear
  have h := (abs_le.mp ((Real.abs_cos_sub_cos_le (D.logarithm p x).im
    ((G.determination sign p).logarithm p x).im).trans phaseNear)).2
  change Real.cos (D.logarithm p x).im ≤ join p / (2 * Λ)
  have angle := angles p
  have s1 : 3 * G.epsilon p / (2 * Λ) ≤ 3 * (join p / 4) / (2 * Λ) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have s2 : 3 * (join p / 4) / (2 * Λ) + join p / (8 * Λ) = (join p / Λ) / 2 := by field_simp; ring
  have s3 : join p / (2 * Λ) = (join p / Λ) / 2 := by field_simp
  linarith

/-- One common threshold gives the trial readings at every usable point of the family, for every
determination whose backgrounds agree there with those of the member to the eighth order.
Source: `02-flags.tex:581–634,659–697,729–774`; `04-calculus.tex:795–855,927–939`. -/
theorem controlledFamily_trialReads (A : ControlledPacketTests F b R ι) {L w inner power width : ℝ}
    (hL : 0 ≤ L) (hw : 0 ≤ w) (less : inner < power) (top : power ≤ 4) (powerLow : 2 ≤ power)
    (positive : 0 < width) (join : Fin m → ℝ) (joins : ∀ i, 0 < join i) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a sign j z, z ∈ usablePacketBand (A.test a) sign j → H.Ready (A.test a).path z.re →
        w ≤ (A.test a).geometry.sideWeight → (A.test a).geometry.sidePower ≤ inner →
        (∀ i, (A.test a).geometry.epsilon i ≤ join i / 4) →
        ∀ (Q : FreePath F) (D : BandDetermination Q), (∀ x : ℂ, |x.im| < width → x ∈ D.domain) →
        Q.freeLog = (A.test a).path.freeLog → (∀ l, Q.rate l z.re = (A.test a).path.rate l z.re) →
        (∀ band x, x.re = z.re → x ∈ ((A.test a).geometry.room sign band).domain → |x.im| < width →
          ∀ l, band ≤ l → ‖D.background x l - ((A.test a).geometry.determination sign band).background x l‖ ≤
            L * |x.im| ^ 8) →
        TrialReads D w power join sign j z {p | ((A.test a).geometry.room sign p).good z.re -
          ((A.test a).geometry.room sign p).collarWidth z.re < signedHeight sign z} := by
  obtain ⟨H₁, common₁, own⟩ := controlledFamily_trialOwn A hL hw less top powerLow positive
  obtain ⟨H₂, common₂, entering⟩ := controlledFamily_trialEntering A hL positive join joins
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, common₁.append common₂, ?_⟩
  intro a sign j z usable ready weight sidePower angles Q D domain free rates backgrounds
  obtain ⟨ready₁, ready₂⟩ := (RateThreshold.ready_append H₁ H₂).mp ready
  obtain ⟨short, phase, barrier⟩ := own a sign j z usable ready₁ weight sidePower Q D domain free backgrounds
  refine ⟨(rates j).symm ▸ short, phase, barrier, fun h => ?_, fun p over => ?_⟩
  · have inside := usable.1.2.1
    rw [(A.test a).geometry.entering_boundary sign j h z.re
      (((A.test a).geometry.common_start sign j) ▸ usable.1.1)] at inside
    exact inside
  · rw [rates]
    exact entering a sign j z usable ready₂ angles Q D domain free backgrounds p over

#print axioms AngularGeometry.good_add_collar_le
#print axioms TrialReads.usable
#print axioms controlledFamily_trialReads

end Hilbert16.CleanRoom

import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideProfile
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideThreshold
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideContinuous
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideInwardBuffer
import Hilbert16.CleanRoom.Tools.JointLawRaisedSidePhase
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSlope
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagContours.Trig
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
import Hilbert16.Separation.InnerBarrierAngle
/-! # The distance between the sides of two powers

A side of a smaller power lies below the side of a larger power by a fixed power of the real logarithm over the angular
speed. So the whole room below the new side, with twice its side width, lies below the old side.
Source: `02-flags.tex:581–634,659–697`; `03-separation.tex:43–54,142–147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.FlagContours Set
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

private theorem correction_drop_of_im_nonneg {z : ℂ} (real : 10 ≤ z.re) (logLarge : Real.exp 12 ≤ z.re) (im : 0 ≤ z.im)
    (phase : z.im ≤ Real.pi / 2) {K L : ℝ} (hK : K ∈ Icc (2 : ℝ) 4) (hL : L ∈ Icc (2 : ℝ) 4) (ordered : K ≤ L) :
    Real.exp z.re * ((L - K) * (3 / z.re * Real.exp (-(4 * Real.log ‖z‖)))) ≤
      (Complex.exp z / Complex.exp ((K : ℂ) * Complex.log z)).re -
        (Complex.exp z / Complex.exp ((L : ℂ) * Complex.log z)).re := by
  let a := Complex.arg z
  let l := Real.log ‖z‖
  have realPos : 0 < z.re := by linarith
  have normLower : z.re ≤ ‖z‖ := le_abs_self _ |>.trans (Complex.abs_re_le_norm z)
  have normPos := realPos.trans_le normLower
  have ne : z ≠ 0 := norm_pos_iff.mp normPos
  have logLower : 12 ≤ l := (Real.le_log_iff_exp_le normPos).mpr (logLarge.trans normLower)
  have argNonnegative : 0 ≤ a := Complex.arg_nonneg_iff.mpr im
  have argUpper : a ≤ 3 / z.re := by
    have raw := (arg_bounds realPos im).2
    rw [Complex.re_add_im] at raw
    calc
      _ ≤ Real.pi / 2 * (z.im / ‖z‖) := raw
      _ ≤ Real.pi / 2 * (Real.pi / 2 / z.re) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (div_le_div_of_nonneg_right phase normPos.le).trans
          (div_le_div_of_nonneg_left (by positivity) realPos normLower)
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ realPos.le
        nlinarith [Real.pi_pos, Real.pi_lt_d2]
  let q := 3 / z.re * Real.exp (-(4 * l))
  have qPos : 0 < q := by positivity
  let f := fun K : ℝ => Real.exp (-(K * l)) * Real.cos (z.im - K * a)
  let g := fun K : ℝ => f K + q * K
  have df (K : ℝ) : HasDerivAt f
      (Real.exp (-(K * l)) * (a * Real.sin (z.im - K * a) - l * Real.cos (z.im - K * a))) K := by
    have amplitude := ((hasDerivAt_id K).mul_const l).neg.exp
    have angle := ((hasDerivAt_const K z.im).sub ((hasDerivAt_id K).mul_const a)).cos
    convert amplitude.mul angle using 1 <;> first | rfl | (dsimp [id]; ring)
  have dg (K : ℝ) : HasDerivAt g
      (Real.exp (-(K * l)) * (a * Real.sin (z.im - K * a) - l * Real.cos (z.im - K * a)) + q) K := by
    have linear : HasDerivAt (fun v => q * v) q K := by simpa only [id, mul_one] using (hasDerivAt_id K).const_mul q
    exact (df K).add linear
  have anti : AntitoneOn g (Icc 2 4) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 2 4)
      (fun K _ => (dg K).continuousAt.continuousWithinAt)
      (fun K _ => (dg K).differentiableAt.differentiableWithinAt)
    intro K near
    have Kbounds : K ∈ Icc (2 : ℝ) 4 := interior_subset near
    have cosLower := margin_cos_lower real im phase (by linarith [Kbounds.1]) Kbounds.2 Kbounds.1
    rw [Complex.re_add_im] at cosLower
    have cosine : 6 / z.re ≤ l * Real.cos (z.im - K * a) := by
      calc
        _ = 12 * (1 / (2 * z.re)) := by ring
        _ ≤ _ := mul_le_mul logLower cosLower (by positivity) (by linarith)
    have sine : a * Real.sin (z.im - K * a) ≤ 3 / z.re :=
      (mul_le_of_le_one_right argNonnegative (Real.sin_le_one _)).trans argUpper
    have inner : a * Real.sin (z.im - K * a) - l * Real.cos (z.im - K * a) ≤ -(3 / z.re) := by
      have : 6 / z.re = 3 / z.re + 3 / z.re := by ring
      linarith
    have size : Real.exp (-(4 * l)) ≤ Real.exp (-(K * l)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right Kbounds.2 (by linarith : 0 ≤ l)
      linarith
    rw [(dg K).deriv]
    have first := mul_le_mul_of_nonneg_left inner (Real.exp_pos (-(K * l))).le
    have second := mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ 3 / z.re)
    dsimp only [q]
    linarith
  have expression (p : ℝ) : (Complex.exp z / Complex.exp ((p : ℂ) * Complex.log z)).re = Real.exp z.re * f p := by
    rw [re_exp_div_cpowK z p ne, Real.rpow_def_of_pos normPos]
    dsimp [f, a, l]
    rw [mul_neg, mul_comm (Real.log ‖z‖) p]
    ring
  rw [expression K, expression L, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have step := anti hK hL ordered
  dsimp only [g] at step
  change (L - K) * q ≤ f K - f L
  linarith

/-- Lowering the power increases the correction of a side barrier by a fixed power of the logarithm.
Source: `02-flags.tex:602–630`; `03-separation.tex:43–54`. -/
theorem sideCorrection_drop {z : ℂ} (real : 10 ≤ z.re) (logLarge : Real.exp 12 ≤ z.re) (phase : |z.im| ≤ Real.pi / 2)
    {K L : ℝ} (hK : K ∈ Icc (2 : ℝ) 4) (hL : L ∈ Icc (2 : ℝ) 4) (ordered : K ≤ L) :
    Real.exp z.re * ((L - K) * (3 / z.re * Real.exp (-(4 * Real.log ‖z‖)))) ≤
      (Complex.exp z / Complex.exp ((K : ℂ) * Complex.log z)).re -
        (Complex.exp z / Complex.exp ((L : ℂ) * Complex.log z)).re := by
  rcases le_or_gt 0 z.im with nonnegative | negative
  · exact correction_drop_of_im_nonneg real logLarge nonnegative ((abs_of_nonneg nonnegative) ▸ phase) hK hL ordered
  let w : ℂ := (z.re : ℂ) + (-z.im : ℝ) * Complex.I
  have realPart : w.re = z.re := by simp [w]
  have imaginary : w.im = -z.im := by simp [w]
  have size : ‖w‖ = ‖z‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, realPart, imaginary, neg_sq]
  have drop := correction_drop_of_im_nonneg (z := w) (realPart.symm ▸ real) (realPart.symm ▸ logLarge)
    (imaginary.symm ▸ neg_nonneg.mpr negative.le) (imaginary.symm ▸ ((abs_of_neg negative) ▸ phase)) hK hL ordered
  have flip : z = (z.re : ℂ) + (-(-z.im) : ℝ) * Complex.I := by rw [neg_neg, Complex.re_add_im]
  have copy (K : ℝ) : (Complex.exp z / Complex.exp ((K : ℂ) * Complex.log z)).re =
      (Complex.exp w / Complex.exp ((K : ℂ) * Complex.log w)).re := by
    have h := margin_re_neg (ρ := z.re) (t := -z.im) (K := K) (by linarith)
    rw [← flip] at h
    exact h
  rw [realPart, size] at drop
  rw [copy K, copy L]
  exact drop

set_option maxHeartbeats 1500000 in
/-- Far out a side of a smaller power, with twice its side width, lies below the side of the larger power. The column
depends on the difference of the powers alone.
Source: `02-flags.tex:581–634,659–697`; `03-separation.tex:43–54,142–147`. -/
theorem side_margin_of_lowerPower {κ : ℝ} (gap : 0 < κ) :
    ∃ floor : ℝ, ∀ {m k : ℕ} {F : FlagSignature m k} {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m)
      (u h w c c' K ratio : ℝ) (power : ℕ), (G.room sign j).start < u → floor ≤ P.referenceLog j u → 2 ≤ K →
      K + κ ≤ G.sidePower → G.sideWeight ≤ w → 1 ≤ c → 6 ≤ power → 0 ≤ ratio → w * m * ratio ≤ 1 / 32 →
      LoweredSideControls G sign j w c' K ratio u → h ∈ Icc ((G.room sign j).good u) ((G.room sign j).side u) →
      -G.error.value u ≤ ((G.determination sign j).barrier j w K (atHeight sign u h)).re →
      h + 2 * (1 / (c * P.rate j u * (1 + P.referenceLog j u) ^ power)) ≤ (G.room sign j).side u := by
  let e₂ := Real.exp 2
  have e₂pos : 0 < e₂ := Real.exp_pos 2
  obtain ⟨x₀, grows⟩ := eventually_atTop.mp
    (Hilbert16.Separation.eventually_mul_one_add_pow_le_exp (max (400 * e₂ / κ) 1) 5)
  refine ⟨max x₀ (max (Real.exp 12 + 1) (400 * e₂ / κ)), ?_⟩
  intro m k F P G sign j u h w c c' K ratio power past far low higher weight cLarge powerLarge ratioNonneg small controls
    between barrierLower
  let B := G.determination sign j
  let L := P.referenceLog j u
  let r := P.rate j u
  let s := (G.room sign j).side u
  let z := atHeight sign u s
  have farX : x₀ ≤ L := (le_max_left _ _).trans far
  have farE : Real.exp 12 + 1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans far)
  have farK : 400 * e₂ / κ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans far)
  have twelve : 13 ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12 : ℝ)]
  have rPos : 0 < r := G.rates_positive sign j u past
  have error := controls.error
  have errorNonneg := G.error.nonnegative u
  have inside : z ∈ (G.room sign j).domain := ec_side_height_mem_band (G.room sign j) past
  have column : z.re = u := atHeight_re sign u s
  have ref := G.angular_real sign j j z le_rfl inside
  rw [column] at ref
  let x := (B.logarithm j z).re
  have xLower : L - 1 ≤ x := by have := (abs_le.mp ref).1; dsimp only [x, L, B]; linarith
  have xUpper : x ≤ L + 1 := by have := (abs_le.mp ref).2; dsimp only [x, L, B]; linarith
  have xPos : 0 < x := by linarith
  have sideNonneg : 0 ≤ s := by
    let R := G.room sign j
    linarith [(R.collar_small u past).1, (R.ordered u past).2.1, R.collar_positive u past, R.side_positive u past]
  have phase : |(B.logarithm j z).im| ≤ Real.pi / 2 := inwardSide_abs_phase G inside error
    ((neg_nonpos.mpr (one_div_pos.mpr rPos).le).trans sideNonneg)
  have sideEquation : (B.barrier j G.sideWeight G.sidePower z).re ≤ G.error.value u := by
    have h := (Complex.abs_re_le_norm _).trans (G.side_approximation sign j z inside)
    rw [Complex.sub_re, G.side_equation sign j u past, zero_sub, abs_neg, column] at h
    exact (abs_le.mp h).2
  have later : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·), (B.scale l z).re := by
    apply Finset.sum_nonneg
    intro l mem
    have order := (Finset.mem_filter.mp mem).2.le
    have log := G.reference_positive sign j l z.re inside.1
    exact (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)).trans (G.retained_buffer sign j l z order inside)
  -- the smaller power leaves a definite margin at the old side
  have drop := sideCorrection_drop (z := B.logarithm j z) (by change 10 ≤ x; linarith) (by change _ ≤ x; linarith) phase
    (K := K) (L := G.sidePower) ⟨low, by linarith [G.sidePower_upper]⟩ ⟨G.sidePower_lower, G.sidePower_upper⟩ (by linarith)
  have norm : ‖B.logarithm j z‖ ≤ L + 3 := by
    have n := Complex.norm_le_abs_re_add_abs_im (B.logarithm j z)
    have : |(B.logarithm j z).re| = x := abs_of_pos xPos
    have := Real.pi_lt_d2
    linarith
  have normPos : 0 < ‖B.logarithm j z‖ := xPos.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  let y := 1 + L
  have yPos : 0 < y := by dsimp only [y]; linarith
  have amount : Real.exp L * (κ / (3 * y ^ 5)) ≤ 8 * Real.exp 1 * (Real.exp x * ((G.sidePower - K) *
      (3 / x * Real.exp (-(4 * Real.log ‖B.logarithm j z‖))))) := by
    have fourth : Real.exp (-(4 * Real.log ‖B.logarithm j z‖)) = 1 / ‖B.logarithm j z‖ ^ 4 := by
      rw [Real.exp_neg, show (4 : ℝ) * Real.log ‖B.logarithm j z‖ = ((4 : ℕ) : ℝ) * Real.log ‖B.logarithm j z‖ by norm_num,
        Real.exp_nat_mul, Real.exp_log normPos, one_div]
    have n4 : ‖B.logarithm j z‖ ^ 4 ≤ (3 / 2 * y) ^ 4 := pow_le_pow_left₀ normPos.le (by dsimp only [y]; linarith) 4
    have reciprocal : 1 / (3 / 2 * y) ^ 4 ≤ 1 / ‖B.logarithm j z‖ ^ 4 :=
      one_div_le_one_div_of_le (pow_pos normPos 4) n4
    have inverse : 3 / y ≤ 3 / x := div_le_div_of_nonneg_left (by norm_num) xPos (by dsimp only [y]; linarith)
    have exponent : Real.exp L ≤ Real.exp 1 * Real.exp x := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have product : κ * (3 / y * (1 / (3 / 2 * y) ^ 4)) ≤
        (G.sidePower - K) * (3 / x * Real.exp (-(4 * Real.log ‖B.logarithm j z‖))) := by
      rw [fourth]
      exact mul_le_mul (by linarith) (mul_le_mul inverse reciprocal (by positivity) (by positivity)) (by positivity)
        (by linarith)
    have value : κ / (3 * y ^ 5) ≤ 8 * (κ * (3 / y * (1 / (3 / 2 * y) ^ 4))) := by
      have : 8 * (κ * (3 / y * (1 / (3 / 2 * y) ^ 4))) = κ * (384 / 81) / y ^ 5 := by field_simp; ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 < κ * y ^ 5 := by positivity
      nlinarith
    calc
      _ ≤ (Real.exp 1 * Real.exp x) * (8 * (κ * (3 / y * (1 / (3 / 2 * y) ^ 4)))) :=
        mul_le_mul exponent value (by positivity) (by positivity)
      _ ≤ (Real.exp 1 * Real.exp x) * (8 * ((G.sidePower - K) *
          (3 / x * Real.exp (-(4 * Real.log ‖B.logarithm j z‖))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left product (by norm_num)) (by positivity)
      _ = _ := by ring
  let D := Real.exp L * (κ / (3 * y ^ 5)) / (8 * Real.exp 1)
  have margin : (B.barrier j w K z).re ≤ G.error.value u - D := by
    have dropD : D ≤ (Complex.exp (B.logarithm j z) / Complex.exp ((K : ℂ) * Complex.log (B.logarithm j z))).re -
        (Complex.exp (B.logarithm j z) / Complex.exp ((G.sidePower : ℂ) * Complex.log (B.logarithm j z))).re := by
      refine le_trans ?_ drop
      dsimp only [D]
      rw [div_le_iff₀ (by positivity)]
      linarith [amount]
    have split (A p : ℝ) : (B.barrier j A p z).re = (B.scale j z).re -
        A * (∑ l ∈ Finset.univ.filter (j < ·), (B.scale l z).re) -
          (Complex.exp (B.logarithm j z) / Complex.exp ((p : ℂ) * Complex.log (B.logarithm j z))).re := by
      simp only [BandDetermination.barrier, BandDetermination.scale, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
    rw [split] at sideEquation ⊢
    have := mul_le_mul_of_nonneg_right weight later
    linarith
  -- the barrier decreases at most with the angular speed
  let speed := 3 * Real.exp (L + 1) * r
  have slope (t : ℝ) (held : t ∈ Icc h s) :
      ∃ d, HasDerivAt (fun v => (B.barrier j w K (atHeight sign u v)).re) d t ∧ -speed ≤ d := by
    have segment : t ∈ Icc ((G.room sign j).good u) ((G.room sign j).side u) := ⟨between.1.trans held.1, held.2⟩
    have room := goodSideSegment_inside G sign j u past segment
    obtain ⟨d, derivative, lower, _⟩ := raisedSide_barrier_derivative_bounds_at_power G low
      (by linarith [G.sidePower_upper]) past (G.sideWeight_positive.le.trans weight) ratioNonneg small error
      (by change 11 ≤ L; linarith) room (raisedSide_phase_on_goodSide G sign j u past (by linarith) controls.cosine t segment).2
      (controls.later t room)
    refine ⟨d, derivative, le_trans ?_ lower⟩
    have ref := (abs_le.mp (G.angular_real sign j j (atHeight sign u t) le_rfl room)).2
    rw [atHeight_re] at ref
    have size : Real.exp (rl B sign j u t) ≤ Real.exp (L + 1) := by
      apply Real.exp_le_exp.mpr
      change (B.logarithm j (atHeight sign u t)).re ≤ _
      dsimp only [L]
      linarith
    have := mul_le_mul_of_nonneg_right size rPos.le
    dsimp only [speed]
    linarith
  have monotone : MonotoneOn (fun t => (B.barrier j w K (atHeight sign u t)).re + speed * t) (Icc h s) := by
    have total (t : ℝ) (held : t ∈ Icc h s) : ∃ d, 0 ≤ d ∧
        HasDerivAt (fun t => (B.barrier j w K (atHeight sign u t)).re + speed * t) d t := by
      obtain ⟨d, derivative, lower⟩ := slope t held
      have linear : HasDerivAt (fun v => speed * v) speed t := by
        simpa only [id, mul_one] using (hasDerivAt_id t).const_mul speed
      exact ⟨d + speed, by linarith, derivative.add linear⟩
    apply monotoneOn_of_deriv_nonneg (convex_Icc h s)
    · intro t held
      obtain ⟨_, _, derivative⟩ := total t held
      exact derivative.continuousAt.continuousWithinAt
    · intro t held
      obtain ⟨_, _, derivative⟩ := total t (interior_subset held)
      exact derivative.differentiableAt.differentiableWithinAt
    · intro t held
      obtain ⟨_, nonnegative, derivative⟩ := total t (interior_subset held)
      rwa [derivative.deriv]
  have step := monotone (left_mem_Icc.mpr between.2) (right_mem_Icc.mpr between.2) between.2
  change (B.barrier j w K (atHeight sign u h)).re + speed * h ≤ (B.barrier j w K z).re + speed * s at step
  have speedPos : 0 < speed := by positivity
  have distance : D - 2 * G.error.value u ≤ speed * (s - h) := by linarith [barrierLower]
  -- numerical payments
  have exponential : max (400 * e₂ / κ) 1 * y ^ 5 ≤ Real.exp L := grows L farX
  have oneE : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have squareE : Real.exp 1 * Real.exp 1 = e₂ := by rw [← Real.exp_add]; norm_num [e₂]
  have half : 2 * G.error.value u ≤ D / 2 := by
    have paid : 400 * e₂ / κ * y ^ 5 ≤ Real.exp L :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans exponential
    have : 1 / 10 ≤ D := by
      dsimp only [D]
      rw [le_div_iff₀ (by positivity), ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have h1 : 400 * e₂ * y ^ 5 ≤ Real.exp L * κ := by
        have := mul_le_mul_of_nonneg_right paid gap.le
        calc
          _ = 400 * e₂ / κ * y ^ 5 * κ := by field_simp
          _ ≤ _ := this
      have h2 : Real.exp 1 ≤ e₂ := by rw [← squareE]; nlinarith
      have five : 0 < y ^ 5 := by positivity
      calc
        _ = 24 / 10 * Real.exp 1 * y ^ 5 := by ring
        _ ≤ 400 * e₂ * y ^ 5 := mul_le_mul_of_nonneg_right (by linarith) five.le
        _ ≤ _ := h1
    linarith
  have final : 2 * (1 / (c * r * y ^ power)) ≤ s - h := by
    have need : speed * (2 * (1 / (c * r * y ^ power))) ≤ D / 2 := by
      have yOne : 1 ≤ y := by dsimp only [y]; linarith
      have powers : y ^ 6 ≤ y ^ power := pow_le_pow_right₀ yOne powerLarge
      have left : speed * (2 * (1 / (c * r * y ^ power))) ≤ 6 * Real.exp (L + 1) / y ^ 6 := by
        have : speed * (2 * (1 / (c * r * y ^ power))) = 6 * Real.exp (L + 1) / (c * y ^ power) := by
          dsimp only [speed]; field_simp; ring
        rw [this]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact powers.trans (le_mul_of_one_le_left (by positivity) cLarge)
      refine left.trans ?_
      have wide : 400 * e₂ ≤ κ * y := by
        have := (div_le_iff₀ gap).mp farK
        dsimp only [y]
        nlinarith
      dsimp only [D]
      rw [Real.exp_add, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : Real.exp L * (κ / (3 * y ^ 5)) * y ^ 6 = Real.exp L * (κ * y / 3) := by field_simp
      rw [this]
      have eL : 0 < Real.exp L := Real.exp_pos L
      have : 6 * (Real.exp L * Real.exp 1) * (8 * Real.exp 1 * 2) = Real.exp L * (96 * e₂) := by
        rw [← squareE]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) eL.le
    have := need.trans (by linarith : D / 2 ≤ speed * (s - h))
    exact le_of_mul_le_mul_left this speedPos
  change h + 2 * (1 / (c * r * y ^ power)) ≤ s
  linarith

#print axioms sideCorrection_drop
#print axioms side_margin_of_lowerPower

end Hilbert16.CleanRoom.JointGrowth

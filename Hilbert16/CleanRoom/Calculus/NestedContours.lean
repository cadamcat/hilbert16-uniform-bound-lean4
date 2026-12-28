import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.AngularSideStability
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.SmallerSideRooms
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Nested contours of close determinations

At a far column the good contour with a smaller join angle lies above the good contour with a larger one, and the side
with a smaller power lies below the side with a larger one. Both comparisons survive a small difference of the
determinations at the contour points of the larger geometry.
Source: `02-flags.tex:581–634,659–697,729–774`; `03-separation.tex:114–147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open Hilbert16.FramePolynomial.ChartRoomAssembly
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A good contour whose join angle is at most half of that of a geometry has its lower collar edge above the good
contour of this geometry. Source: `02-flags.tex:581–597,659–697`. -/
theorem good_nested (G : AngularGeometry P) {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H) {u : ℝ} (lateG : G.commonStart < u) (hu : T.S0 < u)
    (small : G.error.value u ≤ 1 / 100) (s : Bool) (p : Fin m) (join : 2 * T.ε p ≤ G.epsilon p)
    (close : ‖(D s p).logarithm p (atHeight s u ((G.room s p).good u)) -
      (G.determination s p).logarithm p (atHeight s u ((G.room s p).good u))‖ ≤ G.epsilon p / (8 * P.rate p u)) :
    (G.room s p).good u ≤ T.good s p u - T.cw p u := by
  set g := (G.room s p).good u with hg
  have hR := T.reg hu
  set Λ := P.rate p u with hΛ
  have Λ0 : 0 < Λ := hR.rate_pos' p
  have started : (G.room s p).start < u := by rw [G.common_start]; exact lateG
  have order := (G.room s p).ordered u started
  have collar := (G.room s p).collar_positive u started
  have side := (G.room s p).side_positive u started
  have g0 : 0 < g := ((G.room s p).collar_small u started).1
  have e0 := G.epsilon_positive p
  have hit : atHeight s u g ∈ (G.room s p).domain := by
    change (G.room s p).start < (atHeight s u g).re ∧ (G.room s p).lower (atHeight s u g).re <
      signedHeight s (atHeight s u g) ∧ signedHeight s (atHeight s u g) < (G.room s p).upper (atHeight s u g).re
    rw [atHeight_re, signedHeight_atHeight]
    exact ⟨started, by linarith [order.1], by linarith [order.2.1, order.2.2]⟩
  have phase : 0 < th (G.determination s p) s p u g ∧ th (G.determination s p) s p u g < Real.pi / 2 :=
    G.good_phase s p u started
  have cosine : Real.cos (th (G.determination s p) s p u g) = G.epsilon p / Λ := by
    rw [← G.good_equation s p u started]
    change Real.cos (lateralSign s * ((G.determination s p).logarithm p (atHeight s u g)).im) = _
    cases s <;> simp [lateralSign, Real.cos_neg, hg]
  have gΛ : 0 < g * Λ := mul_pos g0 Λ0
  have short : |g| ≤ 2 / Λ := by
    have im := G.angular_imaginary s p p _ le_rfl hit
    rw [atHeight_re, abs_atHeight_im, abs_of_pos g0, atHeight_im] at im
    have e : |th (G.determination s p) s p u g - g * Λ| ≤ G.error.value u * g * Λ := by
      have eq : th (G.determination s p) s p u g - g * Λ =
          lateralSign s * (((G.determination s p).logarithm p (atHeight s u g)).im - lateralSign s * g * Λ) := by
        change lateralSign s * ((G.determination s p).logarithm p (atHeight s u g)).im - _ = _
        have := lateralSign_sq s
        linear_combination (g * Λ) * this
      rw [eq, abs_mul, abs_lateralSign, one_mul]
      exact im
    have b := (abs_le.mp e).1
    have pay := mul_le_mul_of_nonneg_right small gΛ.le
    rw [abs_of_pos g0, le_div_iff₀ Λ0]
    linarith [phase.2, Real.pi_lt_d2]
  have near : |th (D s p) s p u g - th (G.determination s p) s p u g| ≤ G.epsilon p / (8 * Λ) := by
    refine le_trans ?_ close
    simp only [th, lg]
    rw [← mul_sub, abs_mul, abs_lateralSign, one_mul, ← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  by_contra! above
  set t := T.good s p u - T.cw p u with ht
  have cwSmall := T.cw_small s p hu
  have goodPos := T.good_pos s p hu
  have goodShort := T.abs_lroot_le s p 0 hu
  have t0 : 0 < t := by linarith
  have tshort : |t| ≤ 2 / Λ := by
    rw [abs_of_pos t0]
    have h : T.good s p u ≤ 2 / Λ := (le_abs_self _).trans goodShort
    linarith [T.cw_pos p hu]
  have strict : th (D s p) s p u t < th (D s p) s p u g := (T.th_lt_iff hu s le_rfl tshort short).mpr above
  have nonneg : 0 ≤ th (D s p) s p u t := (later_phase hR T.hw s le_rfl tshort t0.le).1
  have unit : G.epsilon p / Λ ≤ 1 := by rw [← cosine]; exact Real.cos_le_one _
  have eighth : G.epsilon p / (8 * Λ) = G.epsilon p / Λ / 8 := by rw [div_div]; ring_nf
  have positive : 0 < G.epsilon p / Λ := div_pos e0 Λ0
  rw [eighth] at near
  have upper := Real.cos_le_cos_of_nonneg_of_le_pi nonneg
    (by linarith [(abs_le.mp near).2, phase.2, Real.pi_gt_three]) strict.le
  have atG := (abs_le.mp ((Real.abs_cos_sub_cos_le (th (D s p) s p u g) (th (G.determination s p) s p u g)).trans near)).1
  rw [cosine] at atG
  have root : Real.cos (th (D s p) s p u (T.good s p u)) = T.ε p / Λ := by
    have h := (T.lroot_spec s p 0 hu).2.2
    change th (D s p) s p u (T.good s p u) = _ at h
    rw [h, Real.cos_arccos (by linarith [T.level_pos hu p 0]) (by linarith [T.level_le hu p 0])]
    rfl
  have moved := (th_diff_bounds hR T.hw s (le_refl p) (show t ≤ T.good s p u by linarith [T.cw_pos p hu]) tshort goodShort).2
  have difference : T.good s p u - t = T.cw p u := by rw [ht]; ring
  have width : (1 + H.error.value u) * P.rate p u * (T.good s p u - t) ≤ 101 / 400 * (T.ε p / Λ) := by
    rw [difference]
    have e : (1 + H.error.value u) * P.rate p u * T.cw p u = (1 + H.error.value u) / 4 * (T.ε p / Λ) := by
      unfold Setup.cw
      rw [← hΛ]
      field_simp
    rw [e]
    have := T.err_le hu
    exact mul_le_mul_of_nonneg_right (by linarith) (div_pos (T.ε_pos p) Λ0).le
  have rising : t ≤ T.good s p u := by linarith [T.cw_pos p hu]
  have grows : th (D s p) s p u t ≤ th (D s p) s p u (T.good s p u) :=
    (T.th_le_iff hu s le_rfl tshort goodShort).mpr rising
  have gap : |th (D s p) s p u t - th (D s p) s p u (T.good s p u)| ≤ 101 / 400 * (T.ε p / Λ) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr grows)]
    exact moved.trans width
  have atT := (abs_le.mp ((Real.abs_cos_sub_cos_le (th (D s p) s p u t) (th (D s p) s p u (T.good s p u))).trans gap)).2
  rw [root] at atT
  have half : T.ε p / Λ ≤ G.epsilon p / Λ / 2 := by
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith) Λ0.le
  linarith

/-- The allowed difference of the logarithms at a side contour. -/
def sideTolerance (m : ℕ) (w : ℝ) : ℝ := 1 / (16 * Real.exp 3 * (6 + w * m))

theorem sideTolerance_pos {w : ℝ} (w0 : 0 ≤ w) (m : ℕ) : 0 < sideTolerance m w := by
  unfold sideTolerance
  positivity

/-- The floor of the logarithms of a column at which two sides with different powers are compared. -/
def sideFloor (m : ℕ) (w lower upper : ℝ) : ℝ :=
  max (max 110 (800 * (3 + w * m))) ((22 : ℝ) ^ (upper - lower)⁻¹ + 1)

/-- The rooms of a smaller side power, up to twice their side width above the side, end below the side of a larger
power, when the determinations are close at the sides of the larger power.
Source: `02-flags.tex:581–634,659–697,729–774`; `03-separation.tex:114–147`. -/
theorem AngularGeometry.sides_nested (G N : AngularGeometry P) {u w lower upper : ℝ} (lateG : G.commonStart < u)
    (lateN : N.commonStart < u) (errG : G.error.value u ≤ 1 / 100) (errN : N.error.value u ≤ 1 / 100) (w0 : 0 ≤ w)
    (weight : N.sideWeight = G.sideWeight) (weightLe : G.sideWeight ≤ w) (powerN : N.sidePower = lower)
    (powerG : upper ≤ G.sidePower) (less : lower < upper) (constant : 1 ≤ N.constant) (buffer : N.bufferPower = 8)
    (thin : ∀ s l, (N.room s l).sideWidth u ≤ 2 / (N.constant * P.rate l u * (1 + P.referenceLog l u) ^ N.bufferPower))
    (room : ∀ s l, (N.room s l).side u + 2 * (N.room s l).sideWidth u < (N.room s l).upper u)
    (large : ∀ l, sideFloor m w lower upper ≤ P.referenceLog l u)
    (ordered : ∀ l r, l ≤ r → P.referenceLog r u ≤ P.referenceLog l u)
    (close : ∀ s l i, l ≤ i → ‖(N.determination s l).logarithm i (atHeight s u ((G.room s l).side u)) -
      (G.determination s l).logarithm i (atHeight s u ((G.room s l).side u))‖ ≤
        sideTolerance m w / (1 + P.referenceLog l u) ^ 6) :
    ∀ s l, (N.room s l).side u + 2 * (N.room s l).sideWidth u ≤ (G.room s l).side u := by
  classical
  have startG (s : Bool) (l : Fin m) : (G.room s l).start < u := by rw [G.common_start]; exact lateG
  have startN (s : Bool) (l : Fin m) : (N.room s l).start < u := by rw [N.common_start]; exact lateN
  have lower2 : 2 ≤ lower := powerN ▸ N.sidePower_lower
  have upper4 : upper ≤ 4 := powerG.trans G.sidePower_upper
  let ε := sideTolerance m w
  have ε0 : 0 < ε := sideTolerance_pos w0 m
  have ε_cost : Real.exp 3 * (6 + w * m) * ε = 1 / 16 := by
    dsimp only [ε, sideTolerance]
    field_simp
  have ε1 : ε ≤ 1 := by
    dsimp only [ε, sideTolerance]
    have h : (1 : ℝ) ≤ 16 * Real.exp 3 * (6 + w * m) := by
      have h₁ : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
      have h₂ : (0 : ℝ) ≤ w * m := by positivity
      nlinarith
    exact div_le_one_of_le₀ h (by positivity)
  have clash (s : Bool) (l : Fin m) (enter : (N.room s l).lower u < (G.room s l).side u)
      (leave : (G.room s l).side u < (N.room s l).side u + 2 * (N.room s l).sideWidth u) : False := by
    have floors := large l
    have L110 : 110 ≤ P.referenceLog l u := ((le_max_left _ _).trans (le_max_left _ _)).trans floors
    have LW : 800 * (3 + w * m) ≤ P.referenceLog l u := ((le_max_right _ _).trans (le_max_left _ _)).trans floors
    have LP : (22 : ℝ) ^ (upper - lower)⁻¹ + 1 ≤ P.referenceLog l u := (le_max_right _ _).trans floors
    set a := (G.room s l).side u with ha
    let p := atHeight s u a
    have orderG := (G.room s l).ordered u (startG s l)
    have collarG := (G.room s l).collar_positive u (startG s l)
    have widthG := (G.room s l).side_positive u (startG s l)
    have insideG : p ∈ (G.room s l).domain := by
      change (G.room s l).start < (atHeight s u a).re ∧ (G.room s l).lower (atHeight s u a).re <
        signedHeight s (atHeight s u a) ∧ signedHeight s (atHeight s u a) < (G.room s l).upper (atHeight s u a).re
      rw [atHeight_re, signedHeight_atHeight]
      exact ⟨startG s l, by linarith [orderG.1, orderG.2.1], by linarith [orderG.2.2]⟩
    have pre : p.re = u := atHeight_re _ _ _
    let L := P.referenceLog l u
    let D := G.determination s l
    let D' := N.determination s l
    let y := (D.logarithm l p).re
    have real (r : Fin m) (hr : l ≤ r) : |(D.logarithm r p).re - P.referenceLog r u| ≤ 1 / 100 := by
      have h := G.angular_real s l r p hr insideG
      rw [pre] at h
      exact h.trans errG
    have yL := abs_le.mp (real l le_rfl)
    change -(1 / 100) ≤ y - L ∧ y - L ≤ 1 / 100 at yL
    have y100 : 100 ≤ y := by
      have : 110 ≤ L := L110
      linarith
    have y0 : 0 < y := by linarith
    have powerLarge : 22 ≤ y ^ (G.sidePower - lower) := by
      have base : (22 : ℝ) ^ (upper - lower)⁻¹ ≤ y := by
        have : (22 : ℝ) ^ (upper - lower)⁻¹ + 1 ≤ L := LP
        linarith
      have h := Real.rpow_le_rpow (by positivity) base (by linarith : 0 ≤ upper - lower)
      rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by linarith : upper - lower ≠ 0), Real.rpow_one] at h
      exact h.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    have old := AngularGeometry.barrier_at_larger_side G s l lateG (errG.trans (by norm_num)) (by change 10 ≤ y; linarith)
      lower2 (less.trans_le powerG) powerLarge
    change (D.barrier l G.sideWeight lower p).re ≤ G.error.value u - Real.exp y / (8 * y ^ 5) at old
    have L1 : 1 ≤ 1 + L := by have : 110 ≤ L := L110; linarith
    have δ0 : 0 ≤ ε / (1 + L) ^ 6 := by positivity
    have δ1 : ε / (1 + L) ^ 6 ≤ 1 := (div_le_self ε0.le (one_le_pow₀ L1)).trans ε1
    have δy : ε / (1 + L) ^ 6 ≤ ε / y ^ 5 := by
      refine div_le_div_of_nonneg_left ε0.le (by positivity) ?_
      calc y ^ 5 ≤ (1 + L) ^ 5 := pow_le_pow_left₀ y0.le (by linarith) 5
        _ ≤ (1 + L) ^ 6 := pow_le_pow_right₀ L1 (by norm_num)
    have near (r : Fin m) (hr : l ≤ r) : ‖D'.logarithm r p - D.logarithm r p‖ ≤ ε / (1 + L) ^ 6 := close s l r hr
    have realClose (r : Fin m) (hr : l ≤ r) : |(D'.logarithm r p).re - (D.logarithm r p).re| ≤ 1 := by
      have h := (Complex.abs_re_le_norm (D'.logarithm r p - D.logarithm r p)).trans ((near r hr).trans δ1)
      rwa [Complex.sub_re] at h
    have above (r : Fin m) (hr : l ≤ r) : (D.logarithm r p).re ≤ y + 3 ∧ (D'.logarithm r p).re ≤ y + 3 := by
      have h₁ := (abs_le.mp (real r hr)).2
      have h₂ : P.referenceLog r u ≤ L := ordered l r hr
      have h₄ := (abs_le.mp (realClose r hr)).2
      constructor <;> linarith
    have difference := angularBarrier_difference_le D D' l p (A := G.sideWeight) (K := lower) (M := y + 3) (by linarith) δ0
      (by change 1 ≤ y; linarith) (by have := (abs_le.mp (realClose l le_rfl)).1; change -1 ≤ _ - y at this; linarith) above near
    have count : |G.sideWeight| * ((Finset.univ.filter (l < ·)).card : ℝ) ≤ w * m := by
      rw [abs_of_pos G.sideWeight_positive]
      have h := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (l < ·)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact mul_le_mul weightLe (by exact_mod_cast h) (by positivity) w0
    let E := Real.exp y / y ^ 5
    have E0 : 0 < E := by positivity
    have total : ‖D'.barrier l G.sideWeight lower p - D.barrier l G.sideWeight lower p‖ ≤ E / 16 := by
      refine difference.trans ?_
      calc _ ≤ Real.exp (y + 3) * (6 + w * m) * (ε / y ^ 5) := by
            refine mul_le_mul ?_ δy δ0 (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = E * (Real.exp 3 * (6 + w * m) * ε) := by dsimp only [E]; rw [Real.exp_add]; ring
        _ = _ := by rw [ε_cost]; ring
    have grown : 64 ≤ E := by
      have h := Real.pow_div_factorial_le_exp y y0.le 9
      have f : ((9 : ℕ).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
      rw [f] at h
      dsimp only [E]
      rw [le_div_iff₀ (by positivity)]
      have fourth : (100 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) y100 4
      have fifth : 0 < y ^ 5 := pow_pos y0 5
      have paid := mul_le_mul_of_nonneg_left (show (64 * 362880 : ℝ) ≤ y ^ 4 by linarith) fifth.le
      refine le_trans ?_ h
      rw [le_div_iff₀ (by norm_num), show y ^ 9 = y ^ 5 * y ^ 4 by ring]
      linarith
    have low := AngularGeometry.barrier_lower_near_side N s l lateN errN w0 (weight ▸ weightLe) constant buffer (thin s l)
      (real l le_rfl) y100 LW (fun r hr => ordered l r hr) enter (leave.trans (room s l)) leave.le
    rw [powerN, weight] at low
    change -(1 / 100) - E / 32 ≤ (D'.barrier l G.sideWeight lower p).re at low
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans total)).2
    rw [Complex.sub_re] at h
    have e : Real.exp y / (8 * y ^ 5) = E / 8 := by dsimp only [E]; rw [div_div]; congr 1; ring
    rw [e] at old
    linarith
  intro s l
  obtain ⟨d, hd⟩ : ∃ d, d = l.val := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing l with
  | h d ih =>
    by_contra! over
    by_cases enter : (N.room s l).lower u < (G.room s l).side u
    · exact clash s l enter over
    · push Not at enter
      have orderG := (G.room s l).ordered u (startG s l)
      have collarG := (G.room s l).collar_positive u (startG s l)
      have widthG := (G.room s l).side_positive u (startG s l)
      have goodG := ((G.room s l).collar_small u (startG s l)).1
      rcases Nat.eq_zero_or_pos l.val with zero | positive
      · have real := (N.root_ray l zero s u (startN s l)).2.1
        rw [Complex.ofReal_re] at real
        have h0 : signedHeight s (u : ℂ) = 0 := by simp [signedHeight]
        rw [h0] at real
        linarith [orderG.2.1]
      · let r : Fin m := ⟨l.val - 1, by omega⟩
        have boundary := N.entering_boundary s l positive u lateN
        change (N.room s l).lower u = (N.room s r).good u - (N.room s r).collarWidth u at boundary
        have orderN := (N.room s r).ordered u (startN s r)
        have collarN := (N.room s r).collar_positive u (startN s r)
        have widthN := (N.room s r).side_positive u (startN s r)
        have previous := ih r.val (by rw [hd]; dsimp only [r]; omega) r rfl
        have nested := G.contours_nested s r (by dsimp only [r]; omega) u lateG
        have next : (⟨r.val + 1, by dsimp only [r]; omega⟩ : Fin m) = l := Fin.ext (by dsimp only [r]; omega)
        rw [next] at nested
        have widthR := (G.room s r).side_positive u (startG s r)
        linarith [orderG.2.1, orderN.2.1, orderN.2.2]

#print axioms good_nested
#print axioms AngularGeometry.sides_nested

end Hilbert16.CleanRoom

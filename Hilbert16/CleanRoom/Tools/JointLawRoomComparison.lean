import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.AngularSideStability
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideInwardBuffer
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSlope
import Hilbert16.CleanRoom.Tools.JointLawSideMargin
import Hilbert16.FlagContours.Slice
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
/-! # The rooms of two angular geometries with close logarithms

Two finite requests are served on two free paths with the same reference data at one column. Their determinations differ
there by a small amount. When the first request has the smaller join angles, the larger side weight, the smaller side
power and thin rooms, each of its rooms lies at this column in the room of the second request.

The good contour is the level set of the band phase, so a smaller angle moves it outward by more than the difference of
the logarithms. The side is the zero of the barrier, and the barrier falls beyond the side by a fixed amount within half
of the side width.
Source: `02-flags.tex:581–634,659–697,745–774`; `03-separation.tex:91–112,142–147,191–205`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FlagContours
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open scoped BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

/-- Two geometries at one column: the same reference data, close logarithms at the common heights, and the parameters of
the first geometry on the safe side of those of the second.
Source: `02-flags.tex:581–634,659–697,745–774`. -/
structure CloseRoomsAt (old : AngularGeometry P) (new : AngularGeometry Q) (sign : Bool) (u : ℝ) (δ : Fin m → ℝ) : Prop where
  old_start : old.commonStart < u
  new_start : new.commonStart < u
  old_error : old.error.value u ≤ 1 / 100
  new_error : new.error.value u ≤ 1 / 100
  rate : ∀ j, Q.rate j u = P.rate j u
  reference : ∀ j, Q.referenceLog j u = P.referenceLog j u
  nonneg : ∀ j, 0 ≤ δ j
  close : ∀ (j l : Fin m) (v : ℝ), j ≤ l → atHeight sign u v ∈ (old.room sign j).domain →
    atHeight sign u v ∈ (new.room sign j).domain →
    ‖(new.determination sign j).logarithm l (atHeight sign u v) -
      (old.determination sign j).logarithm l (atHeight sign u v)‖ ≤ δ j
  /-- The first geometry has the smaller join angles, and the logarithms are closer than these angles. -/
  joins : ∀ j, 2 * old.epsilon j ≤ new.epsilon j
  joins_small : ∀ j, new.epsilon j / P.rate j u ≤ 1 / 2
  close_joins : ∀ j, δ j ≤ old.epsilon j / (2 * P.rate j u)
  /-- The barrier of the first geometry is the stronger one. -/
  weight : new.sideWeight ≤ old.sideWeight
  power : old.sidePower ≤ new.sidePower
  large : ∀ j, Real.exp 12 + 1 ≤ P.referenceLog j u
  gap : ∀ j l : Fin m, j < l →
    32 * new.sideWeight * (m + 1) * Real.exp (P.referenceLog l u + 1) ≤ Real.exp (P.referenceLog j u)
  /-- The logarithms are closer than the polynomial margin of the new side. -/
  close_sides : ∀ j, δ j * (6 + new.sideWeight * m) *
    (40 * (new.constant * (1 + P.referenceLog j u) ^ new.bufferPower)) ≤ 1
  deep : ∀ j, new.constant * (1 + P.referenceLog j u) ^ new.bufferPower ≤ Real.exp (P.referenceLog j u)
  /-- The rooms of the first geometry are thin over its sides, and do not reach below the new rooms. -/
  thin : ∀ j, (old.room sign j).upper u ≤ (old.room sign j).side u +
    1 / (2 * (new.constant * (1 + P.referenceLog j u) ^ new.bufferPower) * P.rate j u)
  first_lower : ∀ j : Fin m, j.val = 0 → (new.room sign j).lower u ≤ (old.room sign j).lower u

namespace CloseRoomsAt

variable {old : AngularGeometry P} {new : AngularGeometry Q} {sign : Bool} {u : ℝ} {δ : Fin m → ℝ}

private theorem began {R : FreePath F} {G : AngularGeometry R} (start : G.commonStart < u) (i : Fin m) :
    (G.room sign i).start < u := (G.common_start sign i).trans_lt start

/-- The first room begins below the real ray. -/
private theorem first_neg {R : FreePath F} {G : AngularGeometry R} (start : G.commonStart < u) {j : Fin m}
    (first : j.val = 0) : (G.room sign j).lower u < 0 := by
  have low := (G.root_ray j first sign u (began start j)).2.1
  have zero : signedHeight sign (u : ℂ) = 0 := by cases sign <;> simp [signedHeight, lateralSign]
  rwa [zero, Complex.ofReal_re] at low

/-- The entering boundary of a later room is the lower edge of the preceding good collar. -/
private theorem lower_eq {R : FreePath F} {G : AngularGeometry R} (start : G.commonStart < u) {i j : Fin m}
    (next : i.val + 1 = j.val) :
    (G.room sign j).lower u = (G.room sign i).good u - (G.room sign i).collarWidth u := by
  rw [G.entering_boundary sign j (by omega) u start]
  have same : (⟨j.val - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp only; omega)
  rw [same]

private theorem nested {R : FreePath F} (G : AngularGeometry R) (start : G.commonStart < u) {i j : Fin m}
    (next : i.val + 1 = j.val) : (G.room sign i).side u + (G.room sign i).sideWidth u <
      (G.room sign j).good u - (G.room sign j).collarWidth u := by
  have h := G.contours_nested sign i (by omega) u start
  have same : (⟨i.val + 1, by omega⟩ : Fin m) = j := Fin.ext next
  rwa [same] at h

/-- The new good contour lies below the good collar of the first geometry.
Source: `02-flags.tex:581–597`; `03-separation.tex:106–112,191–205`. -/
theorem good_le (h : CloseRoomsAt old new sign u δ) (j : Fin m) :
    (new.room sign j).good u ≤ (old.room sign j).good u - (old.room sign j).collarWidth u := by
  obtain ⟨i, hi⟩ := j
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    set j : Fin m := ⟨i, hi⟩
    by_contra! farther
    have oldBegan := began (sign := sign) h.old_start j
    have newBegan := began (sign := sign) h.new_start j
    let g := (old.room sign j).good u
    let c := (old.room sign j).collarWidth u
    let y := g - c
    have cPos : 0 < c := (old.room sign j).collar_positive u oldBegan
    have small := (old.room sign j).collar_small u oldBegan
    have yPos : 0 < y := by dsimp only [y, g, c]; linarith [small.1, small.2]
    have order := (old.room sign j).ordered u oldBegan
    have oldWidth := (old.room sign j).side_positive u oldBegan
    have goodInside := ec_good_height_mem_band (old.room sign j) oldBegan
    have gUpper := ((ec_atHeight_mem_band_iff _ _ _).mp goodInside).2.2
    have newGood := ec_good_height_mem_band (new.room sign j) newBegan
    have newUpper := ((ec_atHeight_mem_band_iff _ _ _).mp newGood).2.2
    have oldRange (v : ℝ) (hv : v ∈ Icc y g) : atHeight sign u v ∈ (old.room sign j).domain :=
      (ec_atHeight_mem_band_iff _ _ _).mpr ⟨oldBegan, order.1.trans_le hv.1, hv.2.trans_lt gUpper⟩
    have oldY := oldRange y ⟨le_rfl, by dsimp only [y]; linarith⟩
    have newY : atHeight sign u y ∈ (new.room sign j).domain := by
      refine (ec_atHeight_mem_band_iff _ _ _).mpr ⟨newBegan, ?_, farther.trans newUpper⟩
      by_cases first : j.val = 0
      · exact (first_neg h.new_start first).trans yPos
      · have before : i - 1 < i := by have : i ≠ 0 := first; omega
        let p : Fin m := ⟨i - 1, by omega⟩
        have next : p.val + 1 = j.val := by change i - 1 + 1 = i; omega
        rw [lower_eq h.new_start next]
        have bound := ih (i - 1) before (by omega)
        have w := (new.room sign p).collar_positive u (began h.new_start p)
        have w' := (old.room sign p).collar_positive u (began h.old_start p)
        have s := ec_good_lt_side (old.room sign p) (began h.old_start p)
        have n := nested old h.old_start (sign := sign) next
        have sw := (old.room sign p).side_positive u (began h.old_start p)
        change (new.room sign p).good u ≤ (old.room sign p).good u - (old.room sign p).collarWidth u at bound
        change (new.room sign p).good u - (new.room sign p).collarWidth u < g - c
        dsimp only [g, c]
        linarith
    have ratePos : 0 < P.rate j u := old.rates_positive sign j u oldBegan
    -- the phase of the first geometry across half of its collar
    have speed : ecPhase old sign j j u g - ecPhase old sign j j u y ≤ 101 / 100 * P.rate j u * c := by
      have bound := (convex_Icc y g).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 101 / 100 * P.rate j u)
        (fun v hv => (ec_hasDerivAt_phase old (l := j) (oldRange v hv)).hasDerivWithinAt)
        (fun v hv => by
          have s := old.angular_speed sign j j _ le_rfl (oldRange v hv)
          rw [ec_atHeight_re] at s
          have pay := mul_le_mul_of_nonneg_right h.old_error ratePos.le
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [(abs_le.mp s).1, (abs_le.mp s).2])
        (left_mem_Icc.mpr (by dsimp only [y]; linarith)) (right_mem_Icc.mpr (by dsimp only [y]; linarith))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show g - y = c by dsimp only [y]; ring, abs_of_pos cPos] at bound
      exact (le_abs_self _).trans bound
    have climbs := ec_phase_strictMonoOn new (sign := sign) (j := j) (l := j) newBegan le_rfl
      (h.new_error.trans_lt (by norm_num)) ((ec_atHeight_mem_band_iff _ _ _).mp newY).2
      ((ec_atHeight_mem_band_iff _ _ _).mp newGood).2 farther
    have near := (phase_distance_le new old sign j j u y).trans (h.close j j y le_rfl oldY newY)
    have cosOld : Real.cos (ecPhase old sign j j u g) = old.epsilon j / P.rate j u := by
      rw [ec_cos_phase]; exact old.good_equation sign j u oldBegan
    have cosNew : Real.cos (ecPhase new sign j j u ((new.room sign j).good u)) = new.epsilon j / P.rate j u := by
      rw [ec_cos_phase, new.good_equation sign j u newBegan, h.rate j]
    have lipschitz := Real.abs_cos_sub_cos_le (ecPhase new sign j j u ((new.room sign j).good u)) (ecPhase old sign j j u g)
    rw [cosOld, cosNew] at lipschitz
    have quarter : 101 / 100 * P.rate j u * c ≤ 101 / 400 * (old.epsilon j / P.rate j u) := by
      have q := old.collar_width_quarter sign j u oldBegan
      calc
        _ ≤ 101 / 100 * P.rate j u * (old.epsilon j / (4 * P.rate j u ^ 2)) :=
          mul_le_mul_of_nonneg_left q (by positivity)
        _ = _ := by field_simp; ring
    have angle : 0 < old.epsilon j / P.rate j u := div_pos (old.epsilon_positive j) ratePos
    have doubled : 2 * (old.epsilon j / P.rate j u) ≤ new.epsilon j / P.rate j u := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h.joins j) ratePos.le
    have delta : δ j ≤ (old.epsilon j / P.rate j u) / 2 := by
      have d := h.close_joins j
      rwa [show old.epsilon j / (2 * P.rate j u) = (old.epsilon j / P.rate j u) / 2 by field_simp] at d
    -- the smaller angle is reached later
    have later : ecPhase new sign j j u ((new.room sign j).good u) ≤ ecPhase old sign j j u g := by
      rw [ec_good_phase_eq_arccos new newBegan, ec_good_phase_eq_arccos old oldBegan, h.rate j]
      exact Real.arccos_le_arccos (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at lipschitz
    have two := (abs_le.mp near).2
    have one := (abs_le.mp near).1
    linarith

/-- The barrier of the first geometry at one of its points is at most the barrier with the weaker parameters.
Source: `02-flags.tex:602–630,659–697`. -/
private theorem barrier_le (h : CloseRoomsAt old new sign u δ) (j : Fin m) {v : ℝ}
    (inside : atHeight sign u v ∈ (old.room sign j).domain) (phase : |((old.determination sign j).logarithm j
      (atHeight sign u v)).im| ≤ Real.pi / 2) :
    ((old.determination sign j).barrier j old.sideWeight old.sidePower (atHeight sign u v)).re ≤
      ((old.determination sign j).barrier j new.sideWeight new.sidePower (atHeight sign u v)).re := by
  let B := old.determination sign j
  let z := atHeight sign u v
  have ref := old.angular_real sign j j z le_rfl inside
  rw [show z.re = u from atHeight_re sign u v] at ref
  have far : Real.exp 12 ≤ (B.logarithm j z).re := by
    linarith [(abs_le.mp ref).1, h.old_error, h.large j]
  have thirteen : 13 ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12 : ℝ)]
  have drop := sideCorrection_drop (z := B.logarithm j z) (by linarith) far phase
    ⟨old.sidePower_lower, old.sidePower_upper⟩ ⟨new.sidePower_lower, new.sidePower_upper⟩ h.power
  have dropNonneg : 0 ≤ Real.exp (B.logarithm j z).re * ((new.sidePower - old.sidePower) *
      (3 / (B.logarithm j z).re * Real.exp (-(4 * Real.log ‖B.logarithm j z‖)))) := by
    have : 0 ≤ new.sidePower - old.sidePower := sub_nonneg.mpr h.power
    have : 0 < (B.logarithm j z).re := by linarith
    positivity
  have later : 0 ≤ ∑ l ∈ Finset.univ.filter (j < ·), (B.scale l z).re := by
    apply Finset.sum_nonneg
    intro l mem
    have order := (Finset.mem_filter.mp mem).2.le
    have log := old.reference_positive sign j l z.re inside.1
    exact (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)).trans (old.retained_buffer sign j l z order inside)
  have weights := mul_le_mul_of_nonneg_right h.weight later
  change (B.scale j z - (old.sideWeight : ℂ) * ∑ l ∈ Finset.univ.filter (j < ·), B.scale l z -
      Complex.exp (B.logarithm j z) / Complex.exp ((old.sidePower : ℂ) * Complex.log (B.logarithm j z))).re ≤
    (B.scale j z - (new.sideWeight : ℂ) * ∑ l ∈ Finset.univ.filter (j < ·), B.scale l z -
      Complex.exp (B.logarithm j z) / Complex.exp ((new.sidePower : ℂ) * Complex.log (B.logarithm j z))).re
  simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum] at drop ⊢
  linarith

/-- The side of the first geometry lies within half a side width over the new side.
Source: `02-flags.tex:352–364,581–634,659–697,745–774`. -/
theorem side_le (h : CloseRoomsAt old new sign u δ) (j : Fin m) :
    (old.room sign j).side u ≤ (new.room sign j).side u +
      1 / (2 * (new.constant * (1 + P.referenceLog j u) ^ new.bufferPower) * P.rate j u) := by
  obtain ⟨i, hi⟩ := j
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    set j : Fin m := ⟨i, hi⟩
    by_contra! farther
    have oldBegan := began (sign := sign) h.old_start j
    have newBegan := began (sign := sign) h.new_start j
    let L := P.referenceLog j u
    let r := P.rate j u
    let W := new.constant * (1 + L) ^ new.bufferPower
    let s := (new.room sign j).side u
    let step := 1 / (2 * W * r)
    let y := s + step
    have thirteen : 13 ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12 : ℝ)]
    have LLarge : 14 ≤ L := by linarith [h.large j]
    have rPos : 0 < r := old.rates_positive sign j u oldBegan
    have WPos : 0 < W := mul_pos new.constant_positive (pow_pos (by linarith) _)
    have stepPos : 0 < step := by positivity
    have width : 2 * step ≤ (new.room sign j).sideWidth u := by
      have w := new.side_width_lower sign j u newBegan
      rw [h.rate j, h.reference j] at w
      refine le_of_eq_of_le ?_ w
      change 2 * (1 / (2 * W * r)) = 1 / (new.constant * r * (1 + L) ^ new.bufferPower)
      dsimp only [W]
      field_simp
    have newOrder := (new.room sign j).ordered u newBegan
    have newCollar := (new.room sign j).collar_positive u newBegan
    have newGoodSide := ec_good_lt_side (new.room sign j) newBegan
    have oldUpper := ec_side_lt_upper (old.room sign j) oldBegan
    change y < (old.room sign j).side u at farther
    have newRange (v : ℝ) (hv : v ∈ Icc s y) : atHeight sign u v ∈ (new.room sign j).domain := by
      refine (ec_atHeight_mem_band_iff _ _ _).mpr ⟨newBegan, ?_, ?_⟩
      · linarith [hv.1, newOrder.1]
      · have := hv.2
        dsimp only [y, s] at this
        linarith [newOrder.2.2]
    have newY := newRange y ⟨by dsimp only [y]; linarith, le_rfl⟩
    have oldY : atHeight sign u y ∈ (old.room sign j).domain := by
      refine (ec_atHeight_mem_band_iff _ _ _).mpr ⟨oldBegan, ?_, farther.trans oldUpper⟩
      have sPos : 0 < s := ec_side_pos (new.room sign j) newBegan
      by_cases first : j.val = 0
      · have := first_neg (sign := sign) h.old_start first
        dsimp only [y]
        linarith
      · let p : Fin m := ⟨i - 1, by omega⟩
        have before : i - 1 < i := by have : i ≠ 0 := first; omega
        have next : p.val + 1 = j.val := by change i - 1 + 1 = i; omega
        have bound := ih (i - 1) before (by omega)
        change (old.room sign p).side u ≤ (new.room sign p).side u +
          1 / (2 * (new.constant * (1 + P.referenceLog p u) ^ new.bufferPower) * P.rate p u) at bound
        have pBegan := began (sign := sign) h.new_start p
        have pRate : 0 < P.rate p u := old.rates_positive sign p u (began h.old_start p)
        have pLog : 14 ≤ P.referenceLog p u := by linarith [h.large p]
        have pPos : 0 < new.constant * (1 + P.referenceLog p u) ^ new.bufferPower :=
          mul_pos new.constant_positive (pow_pos (by linarith) _)
        have pWidth : 1 / (2 * (new.constant * (1 + P.referenceLog p u) ^ new.bufferPower) * P.rate p u) ≤
            (new.room sign p).sideWidth u := by
          have w := new.side_width_lower sign p u pBegan
          rw [h.rate p, h.reference p] at w
          refine le_trans ?_ w
          apply one_div_le_one_div_of_le (mul_pos (mul_pos new.constant_positive pRate) (pow_pos (by linarith) _))
          have : 0 < new.constant * (1 + P.referenceLog p u) ^ new.bufferPower * P.rate p u := mul_pos pPos pRate
          linarith
        have n := nested new h.new_start (sign := sign) next
        have oldGoodSide := ec_good_sub_collar_lt_side (old.room sign p) (began h.old_start p)
        rw [lower_eq h.old_start next]
        dsimp only [y, s]
        linarith
    -- the barrier of the first geometry is not negative below its side
    have oldBarrier : -(1 / 100) ≤
        ((old.determination sign j).barrier j old.sideWeight old.sidePower (atHeight sign u y)).re := by
      have positive := old.inward_positive sign j _ oldY (by
        rw [ec_signedHeight_atHeight, ec_atHeight_re]
        exact farther)
      have approx := (Complex.abs_re_le_norm _).trans (old.side_approximation sign j _ oldY)
      rw [Complex.sub_re, ec_atHeight_re] at approx
      linarith [(abs_le.mp approx).2, h.old_error]
    -- the new barrier at its own side
    have newBarrier : ((new.determination sign j).barrier j new.sideWeight new.sidePower (atHeight sign u s)).re ≤
        1 / 100 := by
      have inside := newRange s ⟨le_rfl, by dsimp only [y]; linarith⟩
      have approx := (Complex.abs_re_le_norm _).trans (new.side_approximation sign j _ inside)
      rw [Complex.sub_re, new.side_equation sign j u newBegan, zero_sub, abs_neg, ec_atHeight_re] at approx
      linarith [(abs_le.mp approx).2, h.new_error]
    let ratio := 1 / (32 * new.sideWeight * (m + 1))
    have weightPos := new.sideWeight_positive
    have ratioPos : 0 < ratio := by dsimp only [ratio]; positivity
    have ratioSmall : new.sideWeight * m * ratio ≤ 1 / 32 := by
      have : new.sideWeight * m * ratio = (m / (m + 1 : ℝ)) * (1 / 32) := by dsimp only [ratio]; field_simp
      rw [this]
      have : (m : ℝ) / (m + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have reals (v : ℝ) (hv : v ∈ Icc s y) (l : Fin m) (jl : j ≤ l) :
        |rl (new.determination sign j) sign l u v - P.referenceLog l u| ≤ 1 / 100 := by
      have a := new.angular_real sign j l _ jl (newRange v hv)
      rw [ec_atHeight_re, h.reference l] at a
      exact a.trans h.new_error
    -- beyond its side the new barrier falls with the angular speed
    have slopes (v : ℝ) (hv : v ∈ Icc s y) : ∃ d, HasDerivAt (fun t =>
        ((new.determination sign j).barrier j new.sideWeight new.sidePower (atHeight sign u t)).re) d v ∧
        d ≤ -(1 / 8) * (Real.exp (L - 1 / 100) * r) := by
      have sine : 1 / 2 ≤ Real.sin (th (new.determination sign j) sign j u v) := by
        have here := newRange v hv
        have half := ec_phase_lt_pi_div_two new here (le_refl j) (h.new_error.trans_lt (by norm_num))
        have above : (new.room sign j).good u ≤ v := newGoodSide.le.trans hv.1
        have climbs := (ec_phase_strictMonoOn new (sign := sign) (j := j) (l := j) newBegan le_rfl
          (h.new_error.trans_lt (by norm_num))).monotoneOn
          ((ec_atHeight_mem_band_iff _ _ _).mp (ec_good_height_mem_band (new.room sign j) newBegan)).2
          ((ec_atHeight_mem_band_iff _ _ _).mp here).2 above
        have goodCos : Real.cos (ecPhase new sign j j u ((new.room sign j).good u)) ≤ 1 / 2 := by
          rw [ec_cos_phase, new.good_equation sign j u newBegan, h.rate j]
          exact h.joins_small j
        have goodPos : 0 < ecPhase new sign j j u ((new.room sign j).good u) := (new.good_phase sign j u newBegan).1
        change 1 / 2 ≤ Real.sin (ecPhase new sign j j u v)
        have cosUpper : Real.cos (ecPhase new sign j j u v) ≤ 1 / 2 :=
          (Real.cos_le_cos_of_nonneg_of_le_pi goodPos.le (by linarith [Real.pi_pos]) climbs).trans goodCos
        have cosLower : 0 ≤ Real.cos (ecPhase new sign j j u v) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], half.le⟩
        have sinNonneg : 0 ≤ Real.sin (ecPhase new sign j j u v) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (goodPos.le.trans climbs) (by linarith [Real.pi_pos])
        nlinarith [Real.sin_sq_add_cos_sq (ecPhase new sign j j u v)]
      obtain ⟨d, derivative, -, upper⟩ := raisedSide_barrier_derivative_bounds_at_power new (sign := sign) (j := j) (u := u)
        (t := v) (w := new.sideWeight) (ratio := ratio) (K := new.sidePower) new.sidePower_lower new.sidePower_upper
        newBegan weightPos.le ratioPos.le ratioSmall h.new_error (by rw [h.reference j]; change 11 ≤ L; linarith)
        (newRange v hv) sine (by
          intro l jl
          have gap := h.gap j l jl
          have a := (abs_le.mp (reals v hv l jl.le)).2
          have b := (abs_le.mp (reals v hv j le_rfl)).1
          have bound : Real.exp (P.referenceLog l u + 1) ≤ ratio * Real.exp (P.referenceLog j u) := by
            dsimp only [ratio]
            rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
            linarith
          calc
            _ ≤ Real.exp (P.referenceLog l u + 1) * Real.exp (-(1 / 2)) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith)
            _ ≤ (ratio * Real.exp (P.referenceLog j u)) * Real.exp (-(1 / 2)) :=
              mul_le_mul_of_nonneg_right bound (Real.exp_pos _).le
            _ = ratio * Real.exp (P.referenceLog j u + -(1 / 2)) := by rw [Real.exp_add]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ratioPos.le)
      refine ⟨d, derivative, upper.trans ?_⟩
      rw [h.rate j]
      have b := (abs_le.mp (reals v hv j le_rfl)).1
      have grows : Real.exp (L - 1 / 100) ≤ Real.exp (rl (new.determination sign j) sign j u v) :=
        Real.exp_le_exp.mpr (by change P.referenceLog j u - 1 / 100 ≤ _; linarith)
      have := mul_le_mul_of_nonneg_right grows rPos.le
      linarith
    let b := fun t => ((new.determination sign j).barrier j new.sideWeight new.sidePower (atHeight sign u t)).re
    have sy : s ≤ y := by dsimp only [y]; linarith
    have fall : b y - b s ≤ -(1 / 8) * (Real.exp (L - 1 / 100) * r) * (y - s) := by
      apply (convex_Icc s y).image_sub_le_mul_sub_of_deriv_le
      · intro v hv
        obtain ⟨d, derivative, -⟩ := slopes v hv
        exact derivative.continuousAt.continuousWithinAt
      · intro v hv
        obtain ⟨d, derivative, -⟩ := slopes v (interior_subset hv)
        exact derivative.differentiableAt.differentiableWithinAt
      · intro v hv
        obtain ⟨d, derivative, upper⟩ := slopes v (interior_subset hv)
        rw [derivative.deriv]
        exact upper
      · exact left_mem_Icc.mpr sy
      · exact right_mem_Icc.mpr sy
      · exact sy
    -- the two determinations
    have order (l : Fin m) (jl : j ≤ l) : P.referenceLog l u ≤ L := by
      rcases jl.eq_or_lt with rfl | jl
      · exact le_rfl
      · have gap := h.gap j l jl
        have one : 1 ≤ 32 * new.sideWeight * (m + 1) := by
          have := new.sideWeight_large
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          nlinarith
        have := (le_mul_of_one_le_left (Real.exp_pos _).le one).trans gap
        have := Real.exp_le_exp.mp this
        change P.referenceLog l u ≤ P.referenceLog j u
        linarith
    have oldReal (l : Fin m) (jl : j ≤ l) :
        |((old.determination sign j).logarithm l (atHeight sign u y)).re - P.referenceLog l u| ≤ 1 / 100 := by
      have a := old.angular_real sign j l _ jl oldY
      rw [ec_atHeight_re] at a
      exact a.trans h.old_error
    have newReal (l : Fin m) (jl : j ≤ l) :
        |((new.determination sign j).logarithm l (atHeight sign u y)).re - P.referenceLog l u| ≤ 1 / 100 :=
      reals y (right_mem_Icc.mpr sy) l jl
    have difference := angularBarrier_difference_le (new.determination sign j) (old.determination sign j) j
      (atHeight sign u y) (A := new.sideWeight) (K := new.sidePower) (M := L + 1 / 100) (δ := δ j)
      (by linarith [new.sidePower_lower]) (h.nonneg j)
      (by have := (abs_le.mp (newReal j le_rfl)).1; change 1 ≤ _; change -(1 / 100) ≤ _ - L at this; linarith)
      (by have := (abs_le.mp (oldReal j le_rfl)).1; change 1 ≤ _; change -(1 / 100) ≤ _ - L at this; linarith)
      (fun l jl => ⟨by linarith [(abs_le.mp (newReal l jl)).2, order l jl],
        by linarith [(abs_le.mp (oldReal l jl)).2, order l jl]⟩)
      (fun l jl => by rw [norm_sub_rev]; exact h.close j l y jl oldY newY)
    have factor : (2 + new.sidePower + |new.sideWeight| * ((Finset.univ.filter (j < ·)).card : ℝ)) * δ j ≤
        1 / (40 * W) := by
      have card : ((Finset.univ.filter (j < ·)).card : ℝ) ≤ m := by
        have h := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
        rw [Finset.card_univ, Fintype.card_fin] at h
        exact_mod_cast h
      rw [abs_of_pos weightPos]
      have first : 2 + new.sidePower + new.sideWeight * ((Finset.univ.filter (j < ·)).card : ℝ) ≤
          6 + new.sideWeight * m := by
        have := mul_le_mul_of_nonneg_left card weightPos.le
        linarith [new.sidePower_upper]
      refine (mul_le_mul_of_nonneg_right first (h.nonneg j)).trans ?_
      rw [le_div_iff₀ (by positivity)]
      have := h.close_sides j
      change δ j * (6 + new.sideWeight * m) * (40 * W) ≤ 1 at this
      linarith
    have perturbed := (Complex.abs_re_le_norm _).trans difference
    rw [Complex.sub_re] at perturbed
    have phase : |((old.determination sign j).logarithm j (atHeight sign u y)).im| ≤ Real.pi / 2 := by
      have yPos : 0 ≤ y := ((ec_side_pos (new.room sign j) newBegan).le.trans sy)
      refine inwardSide_abs_phase old oldY h.old_error (le_trans ?_ yPos)
      exact neg_nonpos.mpr (one_div_pos.mpr rPos).le
    have parameters := h.barrier_le j oldY phase
    have up : Real.exp (L + 1 / 100) ≤ 102 / 100 * Real.exp L := by
      rw [Real.exp_add, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have e := Real.abs_exp_sub_one_sub_id_le (x := 1 / 100) (by norm_num [abs_of_pos])
      have := (abs_le.mp e).2
      norm_num at this ⊢
      linarith
    have down : 99 / 100 * Real.exp L ≤ Real.exp (L - 1 / 100) := by
      rw [sub_eq_add_neg, Real.exp_add, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have := Real.add_one_le_exp (-(1 / 100) : ℝ)
      linarith
    let E := Real.exp L / W
    have EOne : 1 ≤ E := (one_le_div WPos).mpr (h.deep j)
    have change₁ : Real.exp (L + 1 / 100) * (2 + new.sidePower +
        |new.sideWeight| * ((Finset.univ.filter (j < ·)).card : ℝ)) * δ j ≤ 102 / 4000 * E := by
      calc
        _ = Real.exp (L + 1 / 100) * ((2 + new.sidePower +
            |new.sideWeight| * ((Finset.univ.filter (j < ·)).card : ℝ)) * δ j) := by ring
        _ ≤ (102 / 100 * Real.exp L) * (1 / (40 * W)) :=
          mul_le_mul up factor (by have := new.sidePower_lower; have := h.nonneg j; positivity) (by positivity)
        _ = _ := by dsimp only [E]; field_simp; ring
    have change₂ : -(1 / 8) * (Real.exp (L - 1 / 100) * r) * (y - s) ≤ -(99 / 1600) * E := by
      have value : y - s = 1 / (2 * W * r) := by dsimp only [y, step]; ring
      rw [value]
      have : -(1 / 8) * (Real.exp (L - 1 / 100) * r) * (1 / (2 * W * r)) = -(1 / 16) * (Real.exp (L - 1 / 100) / W) := by
        field_simp; ring
      rw [this]
      have : 99 / 100 * E ≤ Real.exp (L - 1 / 100) / W := by
        dsimp only [E]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right down WPos.le
      linarith
    have final := (abs_le.mp perturbed).2
    change ((old.determination sign j).barrier j new.sideWeight new.sidePower (atHeight sign u y)).re - b y ≤ _ at final
    change b s ≤ 1 / 100 at newBarrier
    linarith

/-- At this column each room of the first geometry lies in the room of the second.
Source: `02-flags.tex:581–634,745–774`; `03-separation.tex:91–112,191–205`. -/
theorem room_subset (h : CloseRoomsAt old new sign u δ) (j : Fin m) {v : ℝ}
    (inside : atHeight sign u v ∈ (old.room sign j).domain) : atHeight sign u v ∈ (new.room sign j).domain := by
  obtain ⟨oldBegan, low, high⟩ := (ec_atHeight_mem_band_iff _ _ _).mp inside
  have newBegan := began (sign := sign) h.new_start j
  refine (ec_atHeight_mem_band_iff _ _ _).mpr ⟨newBegan, ?_, ?_⟩
  · by_cases first : j.val = 0
    · exact (h.first_lower j first).trans_lt low
    · let p : Fin m := ⟨j.val - 1, by omega⟩
      have next : p.val + 1 = j.val := by change j.val - 1 + 1 = j.val; omega
      rw [lower_eq h.old_start next] at low
      rw [lower_eq h.new_start next]
      have := h.good_le p
      have := (new.room sign p).collar_positive u (began h.new_start p)
      linarith
  · have side := h.side_le j
    have thin := h.thin j
    have order := ((new.room sign j).ordered u newBegan).2.2
    have width := new.side_width_lower sign j u newBegan
    rw [h.rate j, h.reference j] at width
    have rPos : 0 < P.rate j u := old.rates_positive sign j u oldBegan
    have thirteen : 13 ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12 : ℝ)]
    have LPos : 0 < 1 + P.referenceLog j u := by linarith [h.large j]
    have cPos := new.constant_positive
    have halves : 1 / (2 * (new.constant * (1 + P.referenceLog j u) ^ new.bufferPower) * P.rate j u) +
        1 / (2 * (new.constant * (1 + P.referenceLog j u) ^ new.bufferPower) * P.rate j u) =
        1 / (new.constant * P.rate j u * (1 + P.referenceLog j u) ^ new.bufferPower) := by
      have : 0 < (1 + P.referenceLog j u) ^ new.bufferPower := pow_pos LPos _
      field_simp
      ring
    linarith

end CloseRoomsAt

#print axioms CloseRoomsAt.good_le
#print axioms CloseRoomsAt.side_le
#print axioms CloseRoomsAt.room_subset

end Hilbert16.CleanRoom.JointGrowth

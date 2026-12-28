import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialOldBarrierSlope
import Hilbert16.CleanRoom.Calculus.AngularSideStability
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.SidePowerReserve
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.TrialPointReads
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.Trig
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
import Hilbert16.Separation.GoodPhase
/-! # Rooms with a smaller side power

The side contour with power two lies below the side contour of a larger power at the same side weight. The rooms of
a member with a larger side power therefore contain the rooms of power two for the Taylor extension of its real
background, at every far column.
Source: `02-flags.tex:581–634,659–697,729–774`; `03-separation.tex:114–147`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open Hilbert16.FramePolynomial.ChartRoomAssembly
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The rooms of the bands cover a column from the real point up to each side.
Source: `02-flags.tex:581–634`; `03-separation.tex:114–147`. -/
theorem AngularGeometry.exists_room_below {P : FreePath F} (G : AngularGeometry P) (sign : Bool) {u v : ℝ}
    (late : G.commonStart < u) (up : 0 ≤ v) (j : Fin m) (le : v ≤ (G.room sign j).side u) :
    ∃ i, atHeight sign u v ∈ (G.room sign i).domain := by
  obtain ⟨d, hd⟩ : ∃ d, d = j.val := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing j with
  | h d ih =>
    have started (i : Fin m) : (G.room sign i).start < u := by rw [G.common_start]; exact late
    by_cases enter : (G.room sign j).lower u < v
    · refine ⟨j, ?_⟩
      have order := (G.room sign j).ordered u (started j)
      have width := (G.room sign j).side_positive u (started j)
      change (G.room sign j).start < (atHeight sign u v).re ∧ (G.room sign j).lower (atHeight sign u v).re <
        signedHeight sign (atHeight sign u v) ∧ signedHeight sign (atHeight sign u v) < (G.room sign j).upper (atHeight sign u v).re
      rw [atHeight_re, signedHeight_atHeight]
      exact ⟨started j, enter, by linarith [order.2.2]⟩
    · push Not at enter
      rcases Nat.eq_zero_or_pos j.val with zero | positive
      · have real := (G.root_ray j zero sign u (started j)).2.1
        rw [Complex.ofReal_re] at real
        have h0 : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
        rw [h0] at real
        exact absurd (up.trans enter) (not_le.mpr real)
      · let i : Fin m := ⟨j.val - 1, by omega⟩
        have boundary := G.entering_boundary sign j positive u late
        have order := (G.room sign i).ordered u (started i)
        have collar := (G.room sign i).collar_positive u (started i)
        have width := (G.room sign i).side_positive u (started i)
        refine ih i.val (by rw [hd]; dsimp only [i]; omega) i ?_ rfl
        rw [boundary] at enter
        change v ≤ (G.room sign i).good u - (G.room sign i).collarWidth u at enter
        linarith [order.2.1]

/-- The good contour lies above the reciprocal of the rate.
Source: `02-flags.tex:581–597`. -/
theorem AngularGeometry.rate_inv_le_good {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u : ℝ}
    (late : G.commonStart < u) (small : G.error.value u ≤ 1 / 100) (fast : 2 ≤ P.rate j u)
    (join : 4 * G.epsilon j ≤ P.rate j u) :
    1 / P.rate j u ≤ (G.room sign j).good u := by
  by_contra! low
  have started : (G.room sign j).start < u := by rw [G.common_start]; exact late
  have rate : 0 < P.rate j u := by linarith
  have order := (G.room sign j).ordered u started
  have collar := (G.room sign j).collar_positive u started
  have width := (G.room sign j).side_positive u started
  have good0 := ((G.room sign j).collar_small u started).1
  have inside : atHeight sign u ((G.room sign j).good u) ∈ (G.room sign j).domain := by
    change (G.room sign j).start < (atHeight sign u _).re ∧ _ < signedHeight sign (atHeight sign u _) ∧ _ < _
    rw [atHeight_re, signedHeight_atHeight]
    exact ⟨started, by linarith [order.1], by linarith [order.2.1, order.2.2]⟩
  have im := G.angular_imaginary sign j j _ le_rfl inside
  have height : |(atHeight sign u ((G.room sign j).good u)).im| = (G.room sign j).good u := by
    rw [abs_atHeight_im, abs_of_pos good0]
  rw [atHeight_re, height] at im
  set θ := ((G.determination sign j).logarithm j (atHeight sign u ((G.room sign j).good u))).im with hθ
  have product : (G.room sign j).good u * P.rate j u < 1 := by
    rw [lt_div_iff₀ rate] at low
    exact low
  have product0 : 0 ≤ (G.room sign j).good u * P.rate j u := by positivity
  have size : |θ| ≤ 101 / 100 := by
    have h₁ := abs_sub_abs_le_abs_sub θ ((atHeight sign u ((G.room sign j).good u)).im * P.rate j u)
    rw [abs_mul, height, abs_of_pos rate] at h₁
    have h₂ : G.error.value u * (G.room sign j).good u * P.rate j u ≤ 1 / 100 * 1 := by
      rw [mul_assoc]
      exact mul_le_mul small product.le product0 (by norm_num)
    linarith
  have cosine := G.good_equation sign j u started
  have lower := Real.one_sub_sq_div_two_le_cos (x := θ)
  have square : θ ^ 2 ≤ (101 / 100) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) size 2
  have bound : G.epsilon j / P.rate j u ≤ 1 / 4 := by
    rw [div_le_iff₀ rate]
    linarith
  rw [← hθ] at cosine
  linarith

/-- At the side contour of a larger power the barrier with a smaller power is very negative.
Source: `02-flags.tex:597–634,659–697`. -/
theorem AngularGeometry.barrier_at_larger_side {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u K : ℝ}
    (late : G.commonStart < u) (small : G.error.value u ≤ 1)
    (own : 10 ≤ ((G.determination sign j).logarithm j (atHeight sign u ((G.room sign j).side u))).re)
    (K2 : 2 ≤ K) (power : K < G.sidePower)
    (large : 22 ≤ ((G.determination sign j).logarithm j (atHeight sign u ((G.room sign j).side u))).re ^ (G.sidePower - K)) :
    let y := ((G.determination sign j).logarithm j (atHeight sign u ((G.room sign j).side u))).re
    ((G.determination sign j).barrier j G.sideWeight K (atHeight sign u ((G.room sign j).side u))).re ≤
      G.error.value u - Real.exp y / (8 * y ^ 5) := by
  intro y
  let p := atHeight sign u ((G.room sign j).side u)
  let X := (G.determination sign j).logarithm j p
  have started : (G.room sign j).start < u := by rw [G.common_start]; exact late
  have order := (G.room sign j).ordered u started
  have collar := (G.room sign j).collar_positive u started
  have width := (G.room sign j).side_positive u started
  have inside : p ∈ (G.room sign j).domain := by
    change (G.room sign j).start < (atHeight sign u _).re ∧ _ < signedHeight sign (atHeight sign u _) ∧ _ < _
    rw [atHeight_re, signedHeight_atHeight]
    exact ⟨started, by linarith [order.1, order.2.1], by linarith [order.2.2]⟩
  have pre : p.re = u := atHeight_re _ _ _
  have phase : |X.im| ≤ Real.pi / 2 :=
    (Hilbert16.PackageProofs.WeightedMaximum.abs_logarithm_im_lt_pi_div_two_on_band G le_rfl inside (by rw [pre]; exact small)).le
  have near := (abs_le.mp ((Complex.abs_re_le_norm _).trans (G.side_approximation sign j p inside))).1
  rw [Complex.sub_re, G.side_equation sign j u started, pre] at near
  have K4 : K ≤ 4 := power.le.trans G.sidePower_upper
  have gain := sidePower_reserve own phase K2 power G.sidePower_upper large
  have lower := margin_re_lower own phase K2 K4
  have positive : 0 < X.re := by linarith [show 10 ≤ X.re from own]
  have exponent : X.re ^ (K + 1) ≤ X.re ^ 5 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [show 10 ≤ X.re from own]) (by push_cast; linarith)
  have cheap : Real.exp X.re / (4 * X.re ^ 5) ≤ Real.exp X.re / (4 * X.re ^ (K + 1)) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)
  have half : Real.exp y / (8 * y ^ 5) = Real.exp X.re / (4 * X.re ^ 5) / 2 := by
    rw [div_div]; congr 1; ring
  rw [barrier_re] at near ⊢
  change _ ≤ 0 - (((G.determination sign j).scale j p).re - G.sideWeight * _ -
    (Complex.exp X / Complex.exp ((G.sidePower : ℂ) * Complex.log X)).re) at near
  change ((G.determination sign j).scale j p).re - G.sideWeight * _ -
    (Complex.exp X / Complex.exp ((K : ℂ) * Complex.log X)).re ≤ _
  rw [half]
  linarith

/-- One common threshold gives, at the side of a member with a larger side power, the sign of the barrier with
power two for the Taylor extension of the real background.
Source: `02-flags.tex:581–634,659–697,729–774`; `04-calculus.tex:46–77`. -/
theorem controlledFamily_barrierTwo (A : ControlledPacketTests F b R ι) (taylor : 7 ≤ R.taylorOrder) {w outer : ℝ}
    (w0 : 0 ≤ w) (outer2 : 2 < outer) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i u, (A.test i).geometry.commonStart < u → H.Ready (A.test i).path u →
      (A.test i).geometry.sideWeight ≤ w → outer < (A.test i).geometry.sidePower → ∀ s l,
        ∃ y : ℝ, |y - (A.test i).path.referenceLog l u| ≤ 1 / 100 ∧ 100 ≤ y ∧ 64 ≤ Real.exp y / y ^ 5 ∧
          ((taylorDetermination A i).barrier l (A.test i).geometry.sideWeight 2
            (atHeight s u (((A.test i).geometry.room s l).side u))).re ≤ 1 / 100 - Real.exp y / y ^ 5 / 16 := by
  classical
  let factor : ℝ := 4 + w * m
  have factor0 : 0 < factor := by dsimp only [factor]; positivity
  let ε : ℝ := 1 / (16 * Real.exp 3 * factor)
  have ε0 : 0 < ε := by positivity
  have ε_cost : Real.exp 3 * factor * ε = 1 / 16 := by dsimp only [ε]; field_simp
  have ε1 : ε ≤ 1 := by
    have h : (1 : ℝ) ≤ 16 * Real.exp 3 * factor := by
      have h₁ : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
      have h₂ : (4 : ℝ) ≤ factor := by dsimp only [factor]; have : 0 ≤ w * m := by positivity
                                       linarith
      nlinarith
    exact div_le_one_of_le₀ h (by positivity)
  let floor := max 110 ((22 : ℝ) ^ (outer - 2)⁻¹ + 1)
  have floor110 : 110 ≤ floor := le_max_left _ _
  have floorP : (22 : ℝ) ^ (outer - 2)⁻¹ + 1 ≤ floor := le_max_right _ _
  obtain ⟨H₀, common₀, late⟩ := controlledFamily_lateFloors A floor (show (0 : ℝ) < 1 / 100 by norm_num)
  choose H₁ common₁ own using fun j : Fin m =>
    controlledFamily_logPerturbation_of_order A j 6 0 A.commonBound_positive.le ε0
  let Hs : RateThreshold m := ⟨(List.finRange m).flatMap fun j => (H₁ j).comparisons⟩
  refine ⟨⟨H₀.comparisons ++ Hs.comparisons⟩, common₀.append (CommonFar.flat _ H₁ fun j _ => common₁ j), ?_⟩
  intro i u startedG ready weightLe larger s l
  obtain ⟨ready₀, readyS⟩ := (RateThreshold.ready_append H₀ Hs).mp ready
  let G := (A.test i).geometry
  let P := (A.test i).path
  have startG (s : Bool) (l : Fin m) : (G.room s l).start < u := by rw [G.common_start]; exact startedG
  have cut : (A.test i).workingAnchor - R.backstep < u := by
    have := (A.test i).geometry_backstep
    linarith
  obtain ⟨familyError, large, gaps⟩ := late i u (G.path_start.trans_lt startedG) ready₀
  have err : G.error.value u ≤ 1 / 100 := (A.geometry_error_bound i u cut.le).trans familyError
  have ordered (l r : Fin m) (h : l ≤ r) : P.referenceLog r u ≤ P.referenceLog l u := by
    rcases h.lt_or_eq with lt | eq
    · have := gaps l r lt
      change floor ≤ P.referenceLog l u - P.referenceLog r u at this
      linarith
    · rw [eq]
  let a := (G.room s l).side u
  let p := atHeight s u a
  have pre : p.re = u := atHeight_re _ _ _
  have height : signedHeight s p = a := signedHeight_atHeight _ _ _
  have orderG := (G.room s l).ordered u (startG s l)
  have collarG := (G.room s l).collar_positive u (startG s l)
  have widthG := (G.room s l).side_positive u (startG s l)
  have insideG : p ∈ (G.room s l).domain := by
    change (G.room s l).start < p.re ∧ (G.room s l).lower p.re < signedHeight s p ∧ signedHeight s p < (G.room s l).upper p.re
    rw [pre, height]
    exact ⟨startG s l, by linarith [orderG.1, orderG.2.1], by linarith [orderG.2.2]⟩
  let D := G.determination s l
  let D' := taylorDetermination A i
  let L := P.referenceLog l u
  let y := (D.logarithm l p).re
  have L110 : 110 ≤ L := floor110.trans (large l).1
  have real (r : Fin m) (hr : l ≤ r) : |(D.logarithm r p).re - P.referenceLog r u| ≤ 1 / 100 := by
    have h := G.angular_real s l r p hr insideG
    rw [pre] at h
    exact h.trans err
  have yL := abs_le.mp (real l le_rfl)
  have y100 : 100 ≤ y := by
    have := yL.1
    change -(1 / 100) ≤ y - L at this
    linarith
  have y0 : 0 < y := by linarith
  have yUp : y ≤ 1 + L := by
    have := yL.2
    change y - L ≤ 1 / 100 at this
    linarith
  have powerLarge : 22 ≤ y ^ (G.sidePower - 2) := by
    have base : (22 : ℝ) ^ (outer - 2)⁻¹ ≤ y := by
      have := yL.1
      change -(1 / 100) ≤ y - L at this
      have := floorP.trans (large l).1
      change _ ≤ L at this
      linarith
    have h := Real.rpow_le_rpow (by positivity) base (by linarith : 0 ≤ outer - 2)
    rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by linarith : outer - 2 ≠ 0), Real.rpow_one] at h
    exact h.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have old := AngularGeometry.barrier_at_larger_side G s l startedG (err.trans (by norm_num)) (by change 10 ≤ y; linarith)
    le_rfl (outer2.trans larger) powerLarge
  change (D.barrier l G.sideWeight 2 p).re ≤ G.error.value u - Real.exp y / (8 * y ^ 5) at old
  -- the Taylor extension has nearly the same logarithms
  have short : |p.im| ≤ 1 := by
    have h := AngularGeometry.room_height_le G insideG (by rw [pre]; exact err)
    rw [pre] at h
    have fast : 110 ≤ P.rate l u := floor110.trans (large l).2
    refine h.trans ?_
    rw [div_le_one (by linarith)]
    linarith
  have backgrounds (r : Fin m) : ‖D'.background p r - D.background p r‖ ≤ A.commonBound * |p.im| ^ (6 + 0 + 2) := by
    let B := A.backgroundControl i s l r
    have onB : p ∈ B.domain := A.background_domain i s l r ⟨insideG, by rw [pre]; exact cut.le⟩
    have identity : p = ((p.re : ℝ) : ℂ) + Complex.I * ((p.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    have h := B.comparison 0 (Nat.zero_le _) p.re p.im (identity ▸ onB)
    simp only [realJet, Function.iterate_zero, id_eq, Nat.sub_zero] at h
    rw [← identity] at h
    have value : B.value p = D.background p r := A.background_value i s l r insideG
    have reference : B.reference = fun t => ((A.test i).path.referenceBackground t r : ℂ) :=
      funext (A.background_reference i s l r)
    rw [value, reference, norm_sub_rev] at h
    rw [show D'.background p r = realTaylor R.taylorOrder (fun t => ((A.test i).path.referenceBackground t r : ℂ)) p.re p.im
      from taylorDetermination_background A i p r]
    refine h.trans (mul_le_mul (A.background_bound i s l r) ?_ (by positivity) A.commonBound_positive.le)
    exact pow_le_pow_of_le_one (abs_nonneg _) short (by omega)
  have close (r : Fin m) (hr : l ≤ r) : ‖D'.logarithm r p - D.logarithm r p‖ ≤ ε / (1 + L) ^ 6 := by
    have h := own l i s p insideG (by rw [pre]; exact RateThreshold.ready_flat _ H₁ readyS (List.mem_finRange l))
      (wholePath A i) D' (mem_univ _) rfl (fun r _ => backgrounds r) r hr
    rw [pre] at h
    simpa only [pow_zero, mul_one] using h
  have L1 : 1 ≤ 1 + L := by linarith
  have δ0 : 0 ≤ ε / (1 + L) ^ 6 := by positivity
  have δ1 : ε / (1 + L) ^ 6 ≤ 1 := (div_le_self ε0.le (one_le_pow₀ L1)).trans ε1
  have δy : ε / (1 + L) ^ 6 ≤ ε / y ^ 5 := by
    refine div_le_div_of_nonneg_left ε0.le (by positivity) ?_
    calc y ^ 5 ≤ (1 + L) ^ 5 := pow_le_pow_left₀ y0.le yUp 5
      _ ≤ (1 + L) ^ 6 := pow_le_pow_right₀ L1 (by norm_num)
  have realClose (r : Fin m) (hr : l ≤ r) : |(D'.logarithm r p).re - (D.logarithm r p).re| ≤ 1 := by
    have h := (Complex.abs_re_le_norm (D'.logarithm r p - D.logarithm r p)).trans ((close r hr).trans δ1)
    rwa [Complex.sub_re] at h
  have upper (r : Fin m) (hr : l ≤ r) : (D.logarithm r p).re ≤ y + 3 ∧ (D'.logarithm r p).re ≤ y + 3 := by
    have h₁ := (abs_le.mp (real r hr)).2
    have h₂ := ordered l r hr
    have h₃ := yL.1
    change -(1 / 100) ≤ y - L at h₃
    change P.referenceLog r u ≤ L at h₂
    have h₄ := (abs_le.mp (realClose r hr)).2
    constructor <;> linarith
  have difference := angularBarrier_difference_le D D' l p (A := G.sideWeight) (K := 2) (M := y + 3) (by norm_num) δ0
    (by change 1 ≤ y; linarith) (by have := (abs_le.mp (realClose l le_rfl)).1; change -1 ≤ _ - y at this; linarith) upper close
  have count : |G.sideWeight| * ((Finset.univ.filter (l < ·)).card : ℝ) ≤ w * m := by
    rw [abs_of_pos G.sideWeight_positive]
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (l < ·)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact mul_le_mul weightLe (by exact_mod_cast h) (by positivity) w0
  let E := Real.exp y / y ^ 5
  have E0 : 0 < E := by positivity
  have total : ‖D'.barrier l G.sideWeight 2 p - D.barrier l G.sideWeight 2 p‖ ≤ E / 16 := by
    refine difference.trans ?_
    calc _ ≤ Real.exp (y + 3) * factor * (ε / y ^ 5) := by
          refine mul_le_mul ?_ δy δ0 (by positivity)
          exact mul_le_mul_of_nonneg_left (by dsimp only [factor]; linarith) (Real.exp_pos _).le
      _ = E * (Real.exp 3 * factor * ε) := by dsimp only [E]; rw [Real.exp_add]; ring
      _ = _ := by rw [ε_cost]; ring
  have grown : 64 ≤ E := by
    have h := Real.pow_div_factorial_le_exp y y0.le 9
    have f : ((9 : ℕ).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
    rw [f] at h
    dsimp only [E]
    rw [le_div_iff₀ (by positivity)]
    have sq : (100 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) y100 4
    have fifth : 0 < y ^ 5 := pow_pos y0 5
    have paid := mul_le_mul_of_nonneg_left (show (64 * 362880 : ℝ) ≤ y ^ 4 by linarith) fifth.le
    refine le_trans ?_ h
    rw [le_div_iff₀ (by norm_num), show y ^ 9 = y ^ 5 * y ^ 4 by ring]
    linarith
  have newUp : (D'.barrier l G.sideWeight 2 p).re ≤ 1 / 100 - E / 16 := by
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans total)).2
    rw [Complex.sub_re] at h
    have e : Real.exp y / (8 * y ^ 5) = E / 8 := by dsimp only [E]; rw [div_div]; congr 1; ring
    rw [e] at old
    linarith
  exact ⟨y, real l le_rfl, y100, grown, newUp⟩

/-- The barrier of rooms with buffer power eight is hardly negative up to twice the side width above their side.
Source: `02-flags.tex:597–634,659–697`. -/
theorem AngularGeometry.barrier_lower_near_side {P : FreePath F} (N : AngularGeometry P) (s : Bool) (l : Fin m) {u a y w : ℝ}
    (startedN : N.commonStart < u) (error : N.error.value u ≤ 1 / 100) (w0 : 0 ≤ w) (weightLe : N.sideWeight ≤ w)
    (constant : 1 ≤ N.constant) (buffer : N.bufferPower = 8)
    (thin : (N.room s l).sideWidth u ≤ 2 / (N.constant * P.rate l u * (1 + P.referenceLog l u) ^ N.bufferPower))
    (yL' : |y - P.referenceLog l u| ≤ 1 / 100) (y100 : 100 ≤ y) (floorW : 800 * (3 + w * m) ≤ P.referenceLog l u)
    (ordered : ∀ r, l ≤ r → P.referenceLog r u ≤ P.referenceLog l u)
    (enter : (N.room s l).lower u < a) (leave : a < (N.room s l).upper u)
    (close : a ≤ (N.room s l).side u + 2 * (N.room s l).sideWidth u) :
    -(1 / 100) - Real.exp y / y ^ 5 / 32 ≤
      ((N.determination s l).barrier l N.sideWeight N.sidePower (atHeight s u a)).re := by
  have startN (s : Bool) (l : Fin m) : (N.room s l).start < u := by rw [N.common_start]; exact startedN
  let L := P.referenceLog l u
  have yL := abs_le.mp yL'
  have y0 : 0 < y := by linarith
  have yUp : y ≤ 1 + L := by
    have := yL.2
    change y - L ≤ 1 / 100 at this
    linarith
  have L99 : 99 ≤ L := by linarith
  have L1 : 1 ≤ 1 + L := by linarith
  let E := Real.exp y / y ^ 5
  have E0 : 0 < E := by positivity
  have hitN (v : ℝ) (low : (N.room s l).lower u < v) (high : v < (N.room s l).upper u) :
      atHeight s u v ∈ (N.room s l).domain := by
    change (N.room s l).start < (atHeight s u v).re ∧ (N.room s l).lower (atHeight s u v).re < signedHeight s (atHeight s u v) ∧
      signedHeight s (atHeight s u v) < (N.room s l).upper (atHeight s u v).re
    rw [atHeight_re, signedHeight_atHeight]
    exact ⟨startN s l, low, high⟩
  let Hn (v : ℝ) := ((N.determination s l).barrier l N.sideWeight N.sidePower (atHeight s u v)).re
  have defining (v : ℝ) (inside : atHeight s u v ∈ (N.room s l).domain) (positive : 0 ≤ (N.sideDefining s l (atHeight s u v)).re) :
      -(1 / 100) ≤ Hn v := by
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans (N.side_approximation s l _ inside))).2
    rw [Complex.sub_re, atHeight_re] at h
    change (N.sideDefining s l (atHeight s u v)).re - Hn v ≤ _ at h
    linarith
  have newLow : -(1 / 100) - E / 32 ≤ Hn a := by
    rcases le_or_gt a ((N.room s l).side u) with below | above
    · have h : -(1 / 100) ≤ Hn a := by
        refine defining a (hitN a enter leave) ?_
        rcases below.lt_or_eq with strict | equal
        · exact (N.inward_positive s l _ (hitN a enter leave) (by rw [signedHeight_atHeight, atHeight_re]; exact strict)).le
        · rw [equal]
          exact (N.side_equation s l u (startN s l)).ge
      linarith
    · set c := (N.room s l).side u with hc
      have orderN := (N.room s l).ordered u (startN s l)
      have collarN := (N.room s l).collar_positive u (startN s l)
      have widthN := (N.room s l).side_positive u (startN s l)
      have hitC : atHeight s u c ∈ (N.room s l).domain := hitN c (by linarith [orderN.1, orderN.2.1]) (by linarith [orderN.2.2])
      have atC : -(1 / 100) ≤ Hn c := defining c hitC (N.side_equation s l u (startN s l)).ge
      let Λ := P.rate l u
      have Λ0 : 0 < Λ := N.rates_positive s l u (startN s l)
      let bound := (3 + N.sideWeight * (m : ℝ)) * (Real.exp (L + N.error.value u) * ((1 + 2 * N.error.value u) * Λ))
      have slope : ∀ v ∈ Icc c a, ∃ d, HasDerivAt Hn d v ∧ |d| ≤ bound := fun v hv =>
        initialOldRoom_barrier_derivative_bound N (hitN v (by linarith [orderN.1, orderN.2.1, hv.1]) (hv.2.trans_lt leave))
          error (by change 5 ≤ L; linarith) (fun r hr => ordered r hr)
      choose! d derivative size using slope
      have moved := (convex_Icc c a).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun v hv => (derivative v hv).hasDerivWithinAt) (fun v hv => by rw [Real.norm_eq_abs]; exact size v hv)
        (left_mem_Icc.mpr above.le) (right_mem_Icc.mpr above.le)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr above)] at moved
      have thin' : (N.room s l).sideWidth u ≤ 2 / (Λ * (1 + L) ^ 8) := by
        refine thin.trans ?_
        rw [buffer]
        change 2 / (N.constant * Λ * (1 + L) ^ 8) ≤ _
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        have : 0 ≤ Λ * (1 + L) ^ 8 := by positivity
        nlinarith
      have step : a - c ≤ 4 / (Λ * (1 + L) ^ 8) := by
        have e : 4 / (Λ * (1 + L) ^ 8) = 2 * (2 / (Λ * (1 + L) ^ 8)) := by ring
        rw [e]
        linarith
      have e0 := N.error.nonnegative u
      have W0 : 0 ≤ 3 + w * m := by positivity
      have boundLe : bound ≤ (3 + w * m) * (3 * Real.exp y * (2 * Λ)) := by
        have h₁ : 3 + N.sideWeight * (m : ℝ) ≤ 3 + w * m :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right weightLe (Nat.cast_nonneg _))
        have h₂ : Real.exp (L + N.error.value u) ≤ 3 * Real.exp y := by
          have low := yL.1
          change -(1 / 100) ≤ y - L at low
          calc Real.exp (L + N.error.value u) ≤ Real.exp (1 + y) := Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp 1 * Real.exp y := Real.exp_add _ _
            _ ≤ 3 * Real.exp y := mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le
        have h₃ : (1 + 2 * N.error.value u) * Λ ≤ 2 * Λ := mul_le_mul_of_nonneg_right (by linarith) Λ0.le
        refine mul_le_mul h₁ (mul_le_mul h₂ h₃ (by positivity) (by positivity)) (by positivity) W0
      have change0 : bound * (a - c) ≤ E / 32 := by
        have power8 : 800 * (3 + w * m) * y ^ 5 ≤ (1 + L) ^ 8 := by
          have h₁ : 800 * (3 + w * m) ≤ 1 + L := by
            have := floorW
            change _ ≤ L at this
            linarith
          calc 800 * (3 + w * m) * y ^ 5 ≤ (1 + L) * (1 + L) ^ 5 :=
                mul_le_mul h₁ (pow_le_pow_left₀ y0.le yUp 5) (by positivity) (by positivity)
            _ = (1 + L) ^ 6 := by ring
            _ ≤ (1 + L) ^ 8 := pow_le_pow_right₀ L1 (by norm_num)
        calc bound * (a - c) ≤ (3 + w * m) * (3 * Real.exp y * (2 * Λ)) * (4 / (Λ * (1 + L) ^ 8)) :=
              mul_le_mul boundLe step (sub_nonneg.mpr above.le) (by positivity)
          _ = 24 * (3 + w * m) * Real.exp y / (1 + L) ^ 8 := by field_simp; ring
          _ ≤ E / 32 := by
            dsimp only [E]
            rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have := mul_le_mul_of_nonneg_left power8 (Real.exp_pos y).le
            have extra : 0 ≤ (3 + w * m) * Real.exp y * y ^ 5 := by positivity
            calc 24 * (3 + w * m) * Real.exp y * (y ^ 5 * 32) = 768 * ((3 + w * m) * Real.exp y * y ^ 5) := by ring
              _ ≤ 800 * ((3 + w * m) * Real.exp y * y ^ 5) := by linarith
              _ = Real.exp y * (800 * (3 + w * m) * y ^ 5) := by ring
              _ ≤ _ := this
      have h := (abs_le.mp (moved.trans change0)).1
      linarith
  exact newLow

/-- One common threshold puts the rooms of side power two over the Taylor extension of the real background of a
member inside the rooms of this member, when the member has a larger side power.
Source: `02-flags.tex:581–634,659–697,729–774`; `04-calculus.tex:46–77`. -/
theorem controlledFamily_smallerRooms_onRay (A : ControlledPacketTests F b R ι) (taylor : 7 ≤ R.taylorOrder) {w outer : ℝ}
    (w0 : 0 ≤ w) (outer2 : 2 < outer) (join : Fin m → ℝ) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i {path : FreePath F} (N : AngularGeometry path),
      (∀ j u, (A.test i).geometry.commonStart < u → path.referenceLog j u = (A.test i).path.referenceLog j u) →
      (∀ j u, (A.test i).geometry.commonStart < u → path.rate j u = (A.test i).path.rate j u) →
      (∀ sign j u, (A.test i).geometry.commonStart < u →
        let z := atHeight sign u (((A.test i).geometry.room sign j).side u)
        z ∈ (N.room sign j).domain →
          (N.determination sign j).barrier j (A.test i).geometry.sideWeight 2 z =
            (taylorDetermination A i).barrier j (A.test i).geometry.sideWeight 2 z) →
      (A.test i).geometry.sideWeight ≤ N.sideWeight →
      N.sideWeight ≤ w → N.sidePower = 2 → outer < (A.test i).geometry.sidePower → 1 ≤ N.constant →
      N.bufferPower = 8 → (∀ j, (A.test i).geometry.epsilon j ≤ join j) →
      (A.test i).geometry.commonStart ≤ N.commonStart →
      (∀ sign j u, N.commonStart < u →
        (N.room sign j).upper u ≤ (N.room sign j).side u + 2 * (N.room sign j).sideWidth u ∧
        (N.room sign j).sideWidth u ≤
          2 / (N.constant * path.rate j u * (1 + path.referenceLog j u) ^ N.bufferPower)) →
      (∀ sign (j : Fin m), j.val = 0 → ∀ u, N.commonStart < u →
        -(1 / path.rate j u) ≤ (N.room sign j).lower u) →
      ∀ sign j z, z ∈ (N.room sign j).domain → H.Ready (A.test i).path z.re → N.error.value z.re ≤ 1 / 100 →
        ∃ sign' j', z ∈ ((A.test i).geometry.room sign' j').domain := by
  classical
  let floor := max (max 110 (800 * (3 + w * m))) (∑ j, |4 * join j|)
  have floor110 : 110 ≤ floor := (le_max_left _ _).trans (le_max_left _ _)
  have floorW : 800 * (3 + w * m) ≤ floor := (le_max_right _ _).trans (le_max_left _ _)
  have floorJ (j : Fin m) : 4 * join j ≤ floor :=
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |4 * join j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j))).trans (le_max_right _ _)
  obtain ⟨H₀, common₀, late⟩ := controlledFamily_lateFloors A floor (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨H₁, common₁, old⟩ := controlledFamily_barrierTwo A taylor w0 outer2
  refine ⟨⟨H₀.comparisons ++ H₁.comparisons⟩, common₀.append common₁, ?_⟩
  intro i path N log rate barrier weight weightLe power larger constant buffer joins later widths lowest sign j z hz ready error
  obtain ⟨ready₀, ready₁⟩ := (RateThreshold.ready_append H₀ H₁).mp ready
  let G := (A.test i).geometry
  let P := (A.test i).path
  set u := z.re with hu
  have startedN : N.commonStart < u := by rw [← N.common_start sign j]; exact hz.1
  have startedG : G.commonStart < u := later.trans_lt startedN
  have startN (s : Bool) (l : Fin m) : (N.room s l).start < u := by rw [N.common_start]; exact startedN
  have startG (s : Bool) (l : Fin m) : (G.room s l).start < u := by rw [G.common_start]; exact startedG
  have cut : (A.test i).workingAnchor - R.backstep < u := by
    have := (A.test i).geometry_backstep
    linarith
  obtain ⟨familyError, large, gaps⟩ := late i u (G.path_start.trans_lt startedG) ready₀
  have err : G.error.value u ≤ 1 / 100 := (A.geometry_error_bound i u cut.le).trans familyError
  have ordered (l r : Fin m) (h : l ≤ r) : P.referenceLog r u ≤ P.referenceLog l u := by
    rcases h.lt_or_eq with lt | eq
    · have := gaps l r lt
      change floor ≤ P.referenceLog l u - P.referenceLog r u at this
      linarith
    · rw [eq]
  have orderedN (l r : Fin m) (h : l ≤ r) : path.referenceLog r u ≤ path.referenceLog l u := by
    rw [log r u startedG, log l u startedG]
    exact ordered l r h
  have clash (s : Bool) (l : Fin m) (enter : (N.room s l).lower u < (G.room s l).side u)
      (leave : (G.room s l).side u < (N.room s l).upper u) : False := by
    obtain ⟨y, near, y100, grown, up⟩ :=
      old i u startedG ready₁ (weight.trans weightLe) larger s l
    obtain ⟨top, thin⟩ := widths s l u startedN
    have low := AngularGeometry.barrier_lower_near_side N s l startedN error w0 weightLe constant buffer thin
      (by rw [log l u startedG]; exact near) y100
      (by rw [log l u startedG]; exact floorW.trans (large l).1)
      (fun r hr => orderedN l r hr) enter leave (leave.le.trans top)
    let w := atHeight s u ((G.room s l).side u)
    have inside : w ∈ (N.room s l).domain :=
      (Hilbert16.Separation.atHeight_mem_band_iff _ _ _).mpr ⟨startN s l, enter, leave⟩
    have positive (r : Fin m) (h : r ∈ Finset.univ.filter (l < ·)) :
        0 ≤ ((N.determination s l).scale r w).re := by
      have lower := N.retained_buffer s l r w (Finset.mem_filter.mp h).2.le inside
      have log0 := N.reference_positive s l r w.re inside.1
      exact (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)).trans lower
    have largerWeight :
        ((N.determination s l).barrier l N.sideWeight 2 w).re ≤
          ((N.determination s l).barrier l G.sideWeight 2 w).re := by
      unfold BandDetermination.barrier
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      linarith only [mul_le_mul_of_nonneg_right weight (Finset.sum_nonneg positive)]
    rw [power] at low
    change -(1 / 100) - Real.exp y / y ^ 5 / 32 ≤ ((N.determination s l).barrier l N.sideWeight 2 w).re at low
    have paid := low.trans largerWeight
    rw [barrier s l u startedG inside] at paid
    linarith
  have below (s : Bool) (l : Fin m) : (N.room s l).upper u ≤ (G.room s l).side u := by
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
          have boundary := N.entering_boundary s l positive u startedN
          change (N.room s l).lower u = (N.room s r).good u - (N.room s r).collarWidth u at boundary
          have orderN := (N.room s r).ordered u (startN s r)
          have collarN := (N.room s r).collar_positive u (startN s r)
          have widthN := (N.room s r).side_positive u (startN s r)
          have previous := ih r.val (by rw [hd]; dsimp only [r]; omega) r rfl
          have nested := G.contours_nested s r (by dsimp only [r]; omega) u startedG
          have next : (⟨r.val + 1, by dsimp only [r]; omega⟩ : Fin m) = l := Fin.ext (by dsimp only [r]; omega)
          rw [next] at nested
          have widthR := (G.room s r).side_positive u (startG s r)
          linarith [orderG.2.1, orderN.2.1, orderN.2.2]
  let v := signedHeight sign z
  have place : atHeight sign u v = z := atHeight_signedHeight _ _
  rcases le_or_gt 0 v with up | down
  · obtain ⟨l, hl⟩ := AngularGeometry.exists_room_below G sign startedG up j (hz.2.2.le.trans (below sign j))
    exact ⟨sign, l, by rwa [place] at hl⟩
  · have zero : j.val = 0 := by
      by_contra nonzero
      have positive : 0 < j.val := Nat.pos_of_ne_zero nonzero
      have boundary := N.entering_boundary sign j positive u startedN
      have small := (N.room sign ⟨j.val - 1, by omega⟩).collar_small u (startN _ _)
      have low := hz.2.1
      change (N.room sign j).lower u < v at low
      rw [boundary] at low
      linarith
    have low := (lowest sign j zero u startedN).trans hz.2.1.le
    rw [rate j u startedG] at low
    change -(1 / P.rate j u) ≤ v at low
    have good := AngularGeometry.rate_inv_le_good G (!sign) j startedG err
      ((by norm_num : (2 : ℝ) ≤ 110).trans (floor110.trans (large j).2))
      ((mul_le_mul_of_nonneg_left (joins j) four_pos.le).trans ((floorJ j).trans (large j).2))
    have orderG := (G.room (!sign) j).ordered u (startG _ j)
    have collarG := (G.room (!sign) j).collar_positive u (startG _ j)
    have widthG := (G.room (!sign) j).side_positive u (startG _ j)
    obtain ⟨l, hl⟩ := AngularGeometry.exists_room_below G (!sign) startedG (neg_nonneg.mpr down.le) j
      (by change 1 / P.rate j u ≤ _ at good; linarith [orderG.2.1])
    refine ⟨!sign, l, ?_⟩
    have flip : signedHeight (!sign) z = -v := by
      dsimp only [v]
      cases sign <;> simp [signedHeight, lateralSign]
    rw [← flip] at hl
    rwa [show atHeight (!sign) u (signedHeight (!sign) z) = z from atHeight_signedHeight _ _] at hl

/-- The containment theorem for the member's own Taylor determination. -/
theorem controlledFamily_smallerRooms (A : ControlledPacketTests F b R ι) (taylor : 7 ≤ R.taylorOrder) {w outer : ℝ}
    (w0 : 0 ≤ w) (outer2 : 2 < outer) (join : Fin m → ℝ) :
    ∃ H : RateThreshold m, CommonFar A H ∧ ∀ i (N : AngularGeometry (wholePath A i)),
      N.determination = (fun _ _ => taylorDetermination A i) → N.sideWeight = (A.test i).geometry.sideWeight →
      N.sideWeight ≤ w → N.sidePower = 2 → outer < (A.test i).geometry.sidePower → 1 ≤ N.constant →
      N.bufferPower = 8 → (∀ j, (A.test i).geometry.epsilon j ≤ join j) →
      (A.test i).geometry.commonStart ≤ N.commonStart →
      (∀ sign j u, N.commonStart < u →
        (N.room sign j).upper u ≤ (N.room sign j).side u + 2 * (N.room sign j).sideWidth u ∧
        (N.room sign j).sideWidth u ≤
          2 / (N.constant * (wholePath A i).rate j u * (1 + (wholePath A i).referenceLog j u) ^ N.bufferPower)) →
      (∀ sign (j : Fin m), j.val = 0 → ∀ u, N.commonStart < u →
        -(1 / (wholePath A i).rate j u) ≤ (N.room sign j).lower u) →
      ∀ sign j z, z ∈ (N.room sign j).domain → H.Ready (A.test i).path z.re → N.error.value z.re ≤ 1 / 100 →
        ∃ sign' j', z ∈ ((A.test i).geometry.room sign' j').domain := by
  obtain ⟨H, common, cover⟩ := controlledFamily_smallerRooms_onRay A taylor w0 outer2 join
  refine ⟨H, common, fun i N determination weight weightLe power larger constant buffer joins later widths lowest => ?_⟩
  apply cover i N (fun _ _ _ => rfl) (fun _ _ _ => rfl) ?_ weight.ge weightLe power larger constant buffer
    joins later widths lowest
  intro s l u past
  dsimp only
  intro inside
  rw [determination]

#print axioms controlledFamily_barrierTwo
#print axioms controlledFamily_smallerRooms_onRay
#print axioms controlledFamily_smallerRooms
#print axioms AngularGeometry.exists_room_below
#print axioms AngularGeometry.rate_inv_le_good
#print axioms AngularGeometry.barrier_at_larger_side

end Hilbert16.CleanRoom

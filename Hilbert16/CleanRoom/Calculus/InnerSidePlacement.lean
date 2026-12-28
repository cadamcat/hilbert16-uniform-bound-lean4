import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BarrierVertical
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsRooms
/-! # Points of the inner part below the side of another geometry

A point of the inner part of the fringe of a band, where the barrier at a weight `A₁` and the power `2` is at least
`-1`, lies below the side of every geometry with the same band logarithms there whose side weight is well below `A₁`:
the barrier of that geometry at its own weight and power exceeds the error there. The power `2` is the lowest power of
a geometry, and at a band logarithm of real part at least `10` and imaginary part at most `π / 2` in size a higher power
lowers the real part of the power term. The band logarithms of two tests agree at a point with the same input and the
same lifts.
Source: `02-flags.tex:581–634,672–690`; `03-separation.tex:50–56,106–109`; `04-calculus.tex:90–100`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

/-! ### The band logarithms of two tests at a point with the same input and lifts -/

section Transfer

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- Two evaluations of one lifted function with the same lift have the same value at a point of both domains with the
same input. -/
theorem liftedEvaluation_value_eq {d : ℕ} {g : LiftedFunction Tag d} {D₁ D₂ : Set ℂ}
    {input₁ input₂ : ℂ → ComplexSpace d} (E₁ : LiftedEvaluation g D₁ input₁) (E₂ : LiftedEvaluation g D₂ input₂)
    (hlift : E₁.lift = E₂.lift) {z : ℂ} (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂) (hinput : input₁ z = input₂ z) :
    E₁.jet [] z = E₂.jet [] z := by
  obtain ⟨W₁, r₁, -, hzW₁, htag₁, hrep₁⟩ := E₁.locally_represented z hz₁
  obtain ⟨W₂, r₂, -, hzW₂, htag₂, hrep₂⟩ := E₂.locally_represented z hz₂
  have h1 := hrep₁ z ⟨hzW₁, hz₁⟩
  have h2 := hrep₂ z ⟨hzW₂, hz₂⟩
  have htag : g.tag r₁ = g.tag r₂ := by rw [htag₁, htag₂, hlift]
  have hmem : input₁ z ∈ g.domain r₁ ∩ g.domain r₂ := by
    refine ⟨h1.1, ?_⟩
    rw [hinput]
    exact h2.1
  have hjet1 : E₁.jet [] z = g.value r₁ (input₁ z) := h1.2 []
  have hjet2 : E₂.jet [] z = g.value r₂ (input₂ z) := h2.2 []
  rw [hjet1, hjet2, g.overlap r₁ r₂ htag hmem, hinput]

/-- **The band logarithms of two tests agree** at a point of their rooms of a band where the inputs agree, when the
evaluations have the same lifts. -/
theorem logarithm_eq_of_same_input_lift {R R' : PacketRequest m n k b} {O : PacketTest F n b R}
    {T : PacketTest F n b R'} (EO : PacketEvaluation C O) (ET : PacketEvaluation C T) {sign : Bool} {j : Fin m}
    {z : ℂ} (hzO : z ∈ (O.geometry.room sign j).domain) (hzT : z ∈ (T.geometry.room sign j).domain)
    (hinput : T.input z = O.input z) (hlift : ET.lift = EO.lift) (l : Fin m) :
    (T.geometry.determination sign j).logarithm l z = (O.geometry.determination sign j).logarithm l z := by
  have hl : (ET.logarithm sign j l).lift = (EO.logarithm sign j l).lift := by
    rw [ET.logarithm_lift, EO.logarithm_lift, hlift]
  rw [← ET.logarithm_identity sign j l z hzT, ← EO.logarithm_identity sign j l z hzO]
  exact liftedEvaluation_value_eq (ET.logarithm sign j l) (EO.logarithm sign j l) hl hzT hzO hinput

end Transfer

variable {m k : ℕ} {F : FlagSignature m k}

/-! ### The power term -/

/-- At an angle `φ` up to `π / 2` and a smaller angle `α ≤ φ / 10`, the cosine of `φ - K α` at a power `K` between `2`
and `4` is at most `exp ((K - 2) L)` times that of `φ - 2 α`, for `L ≥ 1`. -/
theorem cos_sub_power_le {φ α K L : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ φ / 10) (hφ : φ ≤ Real.pi / 2) (hK2 : 2 ≤ K)
    (hK4 : K ≤ 4) (hL : 1 ≤ L) :
    Real.cos (φ - K * α) ≤ Real.exp ((K - 2) * L) * Real.cos (φ - 2 * α) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hx0 : 0 ≤ φ - 2 * α := by linarith
  have hxpi : φ - 2 * α ≤ Real.pi / 2 := by linarith
  have hd0 : 0 ≤ (K - 2) * α := mul_nonneg (by linarith) hα0
  have hdpi : (K - 2) * α ≤ Real.pi := by
    nlinarith [mul_le_mul_of_nonneg_right (show K - 2 ≤ 2 by linarith) hα0]
  have hcosx : 0 ≤ Real.cos (φ - 2 * α) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hxpi⟩
  have hsplit : φ - K * α = (φ - 2 * α) - (K - 2) * α := by ring
  have hcosd : Real.cos ((K - 2) * α) ≤ 1 := Real.cos_le_one _
  have hsind0 : 0 ≤ Real.sin ((K - 2) * α) := Real.sin_nonneg_of_nonneg_of_le_pi hd0 hdpi
  have hsind : Real.sin ((K - 2) * α) ≤ (K - 2) * α := Real.sin_le hd0
  have hsinx : Real.sin (φ - 2 * α) ≤ 1 := Real.sin_le_one _
  have hupper : Real.cos (φ - K * α) ≤ Real.cos (φ - 2 * α) + (K - 2) * α := by
    rw [hsplit, Real.cos_sub]
    have h1 : Real.cos (φ - 2 * α) * Real.cos ((K - 2) * α) ≤ Real.cos (φ - 2 * α) :=
      mul_le_of_le_one_right hcosx hcosd
    have h2 : Real.sin (φ - 2 * α) * Real.sin ((K - 2) * α) ≤ Real.sin ((K - 2) * α) :=
      mul_le_of_le_one_left hsind0 hsinx
    linarith
  have hjordan : 2 / Real.pi * (Real.pi / 2 - (φ - 2 * α)) ≤ Real.sin (Real.pi / 2 - (φ - 2 * α)) :=
    Real.mul_le_sin (by linarith) (by linarith)
  rw [Real.sin_pi_div_two_sub] at hjordan
  have hge : 2 / Real.pi * (2 * α) ≤ 2 / Real.pi * (Real.pi / 2 - (φ - 2 * α)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : α ≤ 2 / Real.pi * (2 * α) := by
    rw [show 2 / Real.pi * (2 * α) = 4 * α / Real.pi by ring, le_div_iff₀ hpi]
    nlinarith
  have hαcos : α ≤ Real.cos (φ - 2 * α) := by linarith
  have hexp : 1 + (K - 2) ≤ Real.exp ((K - 2) * L) := by
    have := Real.add_one_le_exp ((K - 2) * L)
    nlinarith [mul_nonneg (show 0 ≤ K - 2 by linarith) (show 0 ≤ L - 1 by linarith)]
  have hd : (K - 2) * α ≤ (K - 2) * Real.cos (φ - 2 * α) := mul_le_mul_of_nonneg_left hαcos (by linarith)
  calc Real.cos (φ - K * α) ≤ Real.cos (φ - 2 * α) + (K - 2) * Real.cos (φ - 2 * α) := by linarith
    _ = (1 + (K - 2)) * Real.cos (φ - 2 * α) := by ring
    _ ≤ Real.exp ((K - 2) * L) * Real.cos (φ - 2 * α) := mul_le_mul_of_nonneg_right hexp hcosx

/-- The argument of a number of real part at least `10` is at most a tenth of its imaginary part in size, with the same
sign. -/
theorem abs_arg_le_of_re_ge (f : ℂ) (hre : 10 ≤ f.re) : |Complex.arg f| ≤ |f.im| / 10 := by
  have hpos : 0 < f.re := by linarith
  have hlt : |Complex.arg f| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos)
  have htan := Complex.tan_arg f
  rcases le_or_gt 0 (Complex.arg f) with h0 | h0
  · have him0 : 0 ≤ f.im := Complex.arg_nonneg_iff.mp h0
    rw [abs_of_nonneg h0, abs_of_nonneg him0]
    have hle := Real.le_tan h0 (by rw [abs_of_nonneg h0] at hlt; exact hlt)
    rw [htan] at hle
    calc Complex.arg f ≤ f.im / f.re := hle
      _ ≤ f.im / 10 := div_le_div_of_nonneg_left him0 (by norm_num) hre
  · have him0 : f.im < 0 := Complex.arg_neg_iff.mp h0
    rw [abs_of_neg h0, abs_of_neg him0]
    have hle := Real.le_tan (neg_nonneg.mpr h0.le) (by rw [abs_of_neg h0] at hlt; exact hlt)
    rw [Real.tan_neg, htan] at hle
    calc -Complex.arg f ≤ -(f.im / f.re) := hle
      _ = -f.im / f.re := by ring
      _ ≤ -f.im / 10 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hre

/-- **The power term at a higher power.** For a logarithm of real part at least `10` and imaginary part at most `π / 2`
in size, the real part of the power term `exp f / exp (K log f)` at a power `K` between `2` and `4` is at most that at
the power `2`. -/
theorem re_power_term_le_two (f : ℂ) {K : ℝ} (hK2 : 2 ≤ K) (hK4 : K ≤ 4) (hre : 10 ≤ f.re)
    (him : |f.im| ≤ Real.pi / 2) :
    (Complex.exp f / Complex.exp ((K : ℂ) * Complex.log f)).re ≤
      (Complex.exp f / Complex.exp (((2 : ℝ) : ℂ) * Complex.log f)).re := by
  rw [← Complex.exp_sub, ← Complex.exp_sub, Complex.exp_re, Complex.exp_re]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.log_re,
    Complex.log_im]
  have hnorm : 10 ≤ ‖f‖ := hre.trans (Complex.re_le_norm f)
  have hL : 1 ≤ Real.log ‖f‖ := by
    have h := Real.exp_one_lt_d9
    have : 1 < Real.log ‖f‖ := (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith)
    exact this.le
  have harg := abs_arg_le_of_re_ge f hre
  have hcos : Real.cos (f.im - K * Complex.arg f) ≤
      Real.exp ((K - 2) * Real.log ‖f‖) * Real.cos (f.im - 2 * Complex.arg f) := by
    rcases le_or_gt 0 (Complex.arg f) with h0 | h0
    · have him0 : 0 ≤ f.im := Complex.arg_nonneg_iff.mp h0
      rw [abs_of_nonneg h0, abs_of_nonneg him0] at harg
      rw [abs_of_nonneg him0] at him
      exact cos_sub_power_le h0 harg him hK2 hK4 hL
    · have him0 : f.im < 0 := Complex.arg_neg_iff.mp h0
      rw [abs_of_neg h0, abs_of_neg him0] at harg
      rw [abs_of_neg him0] at him
      have h := cos_sub_power_le (neg_nonneg.mpr h0.le) harg him hK2 hK4 hL
      rw [show -f.im - K * -Complex.arg f = -(f.im - K * Complex.arg f) by ring,
        show -f.im - 2 * -Complex.arg f = -(f.im - 2 * Complex.arg f) by ring, Real.cos_neg, Real.cos_neg] at h
      exact h
  have hsplit : Real.exp (f.re - 2 * Real.log ‖f‖) =
      Real.exp (f.re - K * Real.log ‖f‖) * Real.exp ((K - 2) * Real.log ‖f‖) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le

/-! ### The barrier of another geometry on the inner part -/

variable {P P' : FreePath F}

/-- The band logarithm of a point of the room at a nonnegative height, far out, has real part at least `10` and
imaginary part at most `π / 2` in size. -/
theorem band_logarithm_bounds (O : AngularGeometry P) {sign : Bool} {j : Fin m} {u v : ℝ}
    (hz : atHeight sign u v ∈ (O.room sign j).domain) (h0 : 0 ≤ v) (herr : O.error.value u ≤ 1 / 10)
    (hlog : 11 ≤ P.referenceLog j u) :
    10 ≤ ((O.determination sign j).logarithm j (atHeight sign u v)).re ∧
      |((O.determination sign j).logarithm j (atHeight sign u v)).im| ≤ Real.pi / 2 := by
  have hr := O.angular_real sign j j (atHeight sign u v) le_rfl hz
  rw [ec_atHeight_re] at hr
  refine ⟨by linarith [(abs_le.mp hr).1], ?_⟩
  have hnn := ec_phase_nonneg O (l := j) hz le_rfl h0 (by linarith)
  have hlt := ec_phase_lt_pi_div_two O (l := j) hz le_rfl (by linarith)
  have hσ : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  have habs : |((O.determination sign j).logarithm j (atHeight sign u v)).im| = ecPhase O sign j j u v := by
    rw [← abs_of_nonneg hnn]
    unfold ecPhase
    rw [abs_mul, hσ, one_mul]
  rw [habs]
  exact hlt.le

/-- **The barrier of another geometry on the inner part.** At a point of the room of a band at a nonnegative height,
far out, where the barrier at the weight `A₁` and the power `2` is at least `-1`, the barrier of a geometry with the
same band logarithms there at its own side weight and power is at least `A₁` minus that weight times the later real
scales, minus one. -/
theorem barrier_re_ge_of_inner (O : AngularGeometry P) (X : AngularGeometry P') {sign : Bool} {j : Fin m} {u v : ℝ}
    (hz : atHeight sign u v ∈ (O.room sign j).domain) (h0 : 0 ≤ v) (herr : O.error.value u ≤ 1 / 10)
    (hlog : 11 ≤ P.referenceLog j u)
    (same : ∀ l, (X.determination sign j).logarithm l (atHeight sign u v) =
      (O.determination sign j).logarithm l (atHeight sign u v))
    {A₁ : ℝ} (inner : -1 ≤ ((O.determination sign j).barrier j A₁ 2 (atHeight sign u v)).re) :
    (A₁ - X.sideWeight) * ∑ i ∈ Finset.univ.filter (j < ·),
        ((O.determination sign j).scale i (atHeight sign u v)).re - 1 ≤
      ((X.determination sign j).barrier j X.sideWeight X.sidePower (atHeight sign u v)).re := by
  obtain ⟨hre, him⟩ := band_logarithm_bounds O hz h0 herr hlog
  have hpow := re_power_term_le_two ((O.determination sign j).logarithm j (atHeight sign u v))
    X.sidePower_lower X.sidePower_upper hre him
  unfold BandDetermination.barrier at inner ⊢
  unfold BandDetermination.scale at inner ⊢
  simp only [same]
  rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum] at inner
  rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
  linarith

/-- **Below the side of another geometry from the inner part.** A point of the room of a band at a nonnegative height,
far out, where the barrier at the weight `A₁` and the power `2` is at least `-1`, lies at or below the side of a
geometry with the same band logarithms there, when the point lies in its room at or above its good contour, that
geometry is far out there, and `A₁` minus its side weight times the later real scales exceeds its error plus one. -/
theorem mem_belowSide_of_inner (O : AngularGeometry P) (X : AngularGeometry P') {sign : Bool} {j : Fin m} {u v : ℝ}
    (hz : atHeight sign u v ∈ (O.room sign j).domain) (h0 : 0 ≤ v) (herr : O.error.value u ≤ 1 / 10)
    (hlog : 11 ≤ P.referenceLog j u)
    (same : ∀ l, (X.determination sign j).logarithm l (atHeight sign u v) =
      (O.determination sign j).logarithm l (atHeight sign u v))
    {A₁ : ℝ} (inner : -1 ≤ ((O.determination sign j).barrier j A₁ 2 (atHeight sign u v)).re)
    (hzX : atHeight sign u v ∈ (X.room sign j).domain) (hgoodX : (X.room sign j).good u ≤ v)
    (herrX : X.error.value u ≤ 1 / 10) (hrateX : 2 * X.epsilon j ≤ P'.rate j u) (hlogX : 11 ≤ P'.referenceLog j u)
    (hgapX : ∀ i, j < i →
      4 * m * X.sideWeight * Real.exp (P'.referenceLog i u - P'.referenceLog j u + 1 / 5) ≤ 1)
    (large : X.error.value u + 1 < (A₁ - X.sideWeight) * ∑ i ∈ Finset.univ.filter (j < ·),
        ((O.determination sign j).scale i (atHeight sign u v)).re) :
    atHeight sign u v ∈ (X.room sign j).belowSide :=
  mem_belowSide_of_error_lt_barrier X hzX hgoodX herrX hrateX hlogX hgapX
    (by linarith [barrier_re_ge_of_inner O X hz h0 herr hlog same inner])

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.liftedEvaluation_value_eq
#print axioms Hilbert16.CleanRoom.Cleanup.logarithm_eq_of_same_input_lift
#print axioms Hilbert16.CleanRoom.Cleanup.cos_sub_power_le
#print axioms Hilbert16.CleanRoom.Cleanup.abs_arg_le_of_re_ge
#print axioms Hilbert16.CleanRoom.Cleanup.re_power_term_le_two
#print axioms Hilbert16.CleanRoom.Cleanup.band_logarithm_bounds
#print axioms Hilbert16.CleanRoom.Cleanup.barrier_re_ge_of_inner
#print axioms Hilbert16.CleanRoom.Cleanup.mem_belowSide_of_inner

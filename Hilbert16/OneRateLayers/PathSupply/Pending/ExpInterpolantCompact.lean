import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Interpolant
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A purely imaginary exponential differs from one by at most twice its phase, with no
restriction on the size of the phase. -/
private lemma norm_exp_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ 2 * |x| := by
  have hnorm : ‖Complex.I * (x : ℂ)‖ = |x| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt |x| 1 with hx | hx
  · calc ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ 2 * ‖Complex.I * (x : ℂ)‖ :=
        Complex.norm_exp_sub_one_le (by rw [hnorm]; exact hx)
    _ = 2 * |x| := by rw [hnorm]
  · have hone : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal x
    calc ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (x : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hone]; norm_num
      _ ≤ 2 * |x| := by nlinarith [abs_nonneg x]

/-- The supremum of `s e^{-s²}` on the line is at most one. -/
private lemma abs_mul_exp_neg_sq_le_one (s : ℝ) : |s| * Real.exp (-(s ^ 2)) ≤ 1 := by
  have hle : |s| ≤ Real.exp (s ^ 2) := by
    have h1 : |s| ≤ s ^ 2 + 1 := by
      rcases le_or_gt 1 |s| with h | h
      · have hm : |s| ≤ s ^ 2 := by
          have h2 : |s| * |s| = s ^ 2 := by rw [← sq, sq_abs]
          nlinarith [abs_nonneg s]
        linarith
      · nlinarith [sq_nonneg s]
    have h2 : s ^ 2 + 1 ≤ Real.exp (s ^ 2) := by
      have h := Real.add_one_le_exp (s ^ 2)
      linarith
    linarith
  calc |s| * Real.exp (-(s ^ 2)) ≤ Real.exp (s ^ 2) * Real.exp (-(s ^ 2)) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The real part of `-(δ (t + i v))²`. -/
private lemma neg_sq_re {δ t v : ℝ} :
    (-(((δ : ℂ) * (((t : ℂ) + (v : ℂ) * Complex.I))) ^ 2)).re = δ ^ 2 * (v ^ 2 - t ^ 2) := by
  simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    pow_two, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- The imaginary part of `-(δ (t + i v))²`. -/
private lemma neg_sq_im {δ t v : ℝ} :
    (-(((δ : ℂ) * (((t : ℂ) + (v : ℂ) * Complex.I))) ^ 2)).im = -2 * δ ^ 2 * t * v := by
  simp only [Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    pow_two, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- The real and imaginary parts of `-(δ (t + i v))²`. -/
private lemma neg_sq_decomp {δ t v : ℝ} :
    -(((δ : ℂ) * (((t : ℂ) + (v : ℂ) * Complex.I))) ^ 2) =
      ((δ ^ 2 * (v ^ 2 - t ^ 2) : ℝ) : ℂ) +
        Complex.I * ((-2 * δ ^ 2 * t * v : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [neg_sq_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  · rw [neg_sq_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]
    ring

/-- The Gaussian exponential with a small rate lies in a fixed compact set of values, and is
close to some coefficient in the unit interval. -/
private theorem exp_compact_coefficient_bound {δ ρ : ℝ} {z : ℂ} {a : ℝ}
    (hδ : 0 < δ) (hδρ : δ ≤ ρ) (hzim : |z.im| ≤ 1) :
    ‖Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2))‖ ≤ Real.exp (ρ ^ 2) ∧
      ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
        ‖Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) - (c : ℂ)‖ ≤
          (Real.exp (ρ ^ 2) - 1) + 4 * ρ * Real.exp (ρ ^ 2) := by
  have hρ : 0 < ρ := lt_of_lt_of_le hδ hδρ
  set t : ℝ := z.re - a with ht
  set v : ℝ := z.im with hv
  set A : ℝ := δ ^ 2 * (v ^ 2 - t ^ 2) with hA
  set Θ : ℝ := -2 * δ ^ 2 * t * v with hΘ
  have hz : z - a = (t : ℂ) + (v : ℂ) * Complex.I := by
    rw [ht, hv]
    apply Complex.ext <;> simp
  have hu : -(((δ : ℂ) * (z - a)) ^ 2) = (A : ℂ) + Complex.I * (Θ : ℂ) := by
    rw [hz, neg_sq_decomp, hA, hΘ]
  have hexp : Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) =
      ((Real.exp A : ℝ) : ℂ) * Complex.exp (Complex.I * (Θ : ℂ)) := by
    rw [hu, Complex.exp_add, ← Complex.ofReal_exp]
  have hphase : ‖Complex.exp (Complex.I * (Θ : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal Θ
  have hnorm : ‖Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2))‖ = Real.exp A := by
    rw [hexp, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase, mul_one,
      abs_of_pos (Real.exp_pos A)]
  have hvabs : |v| ≤ 1 := by rw [hv]; exact hzim
  have hv2 : v ^ 2 ≤ 1 := by nlinarith [abs_nonneg v, sq_abs v]
  have hδ2ρ : δ ^ 2 ≤ ρ ^ 2 := by nlinarith
  have hAρ : A ≤ ρ ^ 2 := by
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have h1 : δ ^ 2 * (v ^ 2 - t ^ 2) ≤ δ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg δ)
    rw [hA]
    calc δ ^ 2 * (v ^ 2 - t ^ 2) ≤ δ ^ 2 * 1 := h1
      _ = δ ^ 2 := by ring
      _ ≤ ρ ^ 2 := hδ2ρ
  have hkey : Real.exp A * |Θ| ≤ 2 * ρ * Real.exp (ρ ^ 2) := by
    have hexpA : Real.exp A = Real.exp (δ ^ 2 * v ^ 2) * Real.exp (-(δ ^ 2 * t ^ 2)) := by
      rw [← Real.exp_add, hA]
      congr 1
      ring
    have hΘabs : |Θ| = 2 * δ ^ 2 * |t| * |v| := by
      rw [hΘ]
      rw [show (-2 * δ ^ 2 * t * v) = -(2 * δ ^ 2 * t * v) by ring, abs_neg]
      simp only [abs_mul]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg δ)]
    have hf1 : 2 * |v| * Real.exp (δ ^ 2 * v ^ 2) ≤ 2 * 1 * Real.exp (ρ ^ 2) := by
      have hv2ρ : δ ^ 2 * v ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg v]
      have h1 : 2 * |v| ≤ 2 * 1 := by nlinarith [abs_nonneg v]
      have h2 : Real.exp (δ ^ 2 * v ^ 2) ≤ Real.exp (ρ ^ 2) := Real.exp_le_exp.mpr hv2ρ
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
    have htsq : δ ^ 2 * t ^ 2 = (δ * t) ^ 2 := by ring
    have hf2 : δ ^ 2 * |t| * Real.exp (-(δ ^ 2 * t ^ 2)) ≤ δ := by
      have hrew : δ ^ 2 * |t| * Real.exp (-(δ ^ 2 * t ^ 2)) =
          δ * (|δ * t| * Real.exp (-((δ * t) ^ 2))) := by
        rw [htsq, abs_mul, abs_of_pos hδ]
        ring
      rw [hrew]
      calc δ * (|δ * t| * Real.exp (-((δ * t) ^ 2)))
          ≤ δ * 1 := mul_le_mul_of_nonneg_left (abs_mul_exp_neg_sq_le_one (δ * t)) hδ.le
        _ = δ := mul_one δ
    calc Real.exp A * |Θ|
        = (Real.exp (δ ^ 2 * v ^ 2) * Real.exp (-(δ ^ 2 * t ^ 2))) *
            (2 * δ ^ 2 * |t| * |v|) := by rw [hexpA, hΘabs]
      _ = (2 * |v| * Real.exp (δ ^ 2 * v ^ 2)) *
            (δ ^ 2 * |t| * Real.exp (-(δ ^ 2 * t ^ 2))) := by ring
      _ ≤ (2 * 1 * Real.exp (ρ ^ 2)) * δ :=
            mul_le_mul hf1 hf2 (by positivity) (by positivity)
      _ ≤ (2 * Real.exp (ρ ^ 2)) * ρ := by
            have h := mul_le_mul_of_nonneg_left hδρ (by positivity : (0 : ℝ) ≤ 2 * Real.exp (ρ ^ 2))
            nlinarith [h]
      _ = 2 * ρ * Real.exp (ρ ^ 2) := by ring
  have hmain : ‖Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) - ((Real.exp A : ℝ) : ℂ)‖ ≤
      4 * ρ * Real.exp (ρ ^ 2) := by
    have hdiff : Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) - ((Real.exp A : ℝ) : ℂ) =
        ((Real.exp A : ℝ) : ℂ) * (Complex.exp (Complex.I * (Θ : ℂ)) - 1) := by
      rw [hexp]
      ring
    have hp : ‖Complex.exp (Complex.I * (Θ : ℂ)) - 1‖ ≤ 2 * |Θ| := norm_exp_mul_I_sub_one_le Θ
    calc ‖Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) - ((Real.exp A : ℝ) : ℂ)‖
        = ‖((Real.exp A : ℝ) : ℂ) * (Complex.exp (Complex.I * (Θ : ℂ)) - 1)‖ := by rw [hdiff]
      _ = Real.exp A * ‖Complex.exp (Complex.I * (Θ : ℂ)) - 1‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos A)]
      _ ≤ Real.exp A * (2 * |Θ|) := mul_le_mul_of_nonneg_left hp (Real.exp_pos A).le
      _ = 2 * (Real.exp A * |Θ|) := by ring
      _ ≤ 2 * (2 * ρ * Real.exp (ρ ^ 2)) := by nlinarith [hkey]
      _ = 4 * ρ * Real.exp (ρ ^ 2) := by ring
  have hrle : Real.exp A ≤ Real.exp (ρ ^ 2) := Real.exp_le_exp.mpr hAρ
  refine ⟨?_, ?_⟩
  · rw [hnorm]
    exact hrle
  · rcases le_or_gt (Real.exp A) 1 with hr | hr
    · refine ⟨Real.exp A, (Real.exp_pos A).le, hr, ?_⟩
      calc ‖Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) - ((Real.exp A : ℝ) : ℂ)‖
          ≤ 4 * ρ * Real.exp (ρ ^ 2) := hmain
        _ ≤ (Real.exp (ρ ^ 2) - 1) + 4 * ρ * Real.exp (ρ ^ 2) := by
              have h1 : 1 ≤ Real.exp (ρ ^ 2) := Real.one_le_exp_iff.mpr (sq_nonneg ρ)
              linarith
    · refine ⟨1, zero_le_one, le_rfl, ?_⟩
      have hsplit : Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) - (1 : ℂ) =
          (Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) - ((Real.exp A : ℝ) : ℂ)) +
            (((Real.exp A : ℝ) : ℂ) - 1) := by ring
      have hreal : ‖((Real.exp A : ℝ) : ℂ) - 1‖ = Real.exp A - 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
      calc ‖Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) - (1 : ℂ)‖
          = ‖(Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) - ((Real.exp A : ℝ) : ℂ)) +
              (((Real.exp A : ℝ) : ℂ) - 1)‖ := by rw [hsplit]
        _ ≤ ‖Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) - ((Real.exp A : ℝ) : ℂ)‖ +
              ‖((Real.exp A : ℝ) : ℂ) - 1‖ := norm_add_le _ _
        _ ≤ 4 * ρ * Real.exp (ρ ^ 2) + (Real.exp A - 1) := by
              rw [hreal]
              linarith [hmain]
        _ ≤ 4 * ρ * Real.exp (ρ ^ 2) + (Real.exp (ρ ^ 2) - 1) := by linarith [hrle]
        _ = (Real.exp (ρ ^ 2) - 1) + 4 * ρ * Real.exp (ρ ^ 2) := by ring

/- Proof sketch. As `exists_expInterpolant_room` (Pending/ExpInterpolantRoom.lean), with a compact
value set and no condition on the real part. For `ρ ≤ 1` let
`Ω_ρ := {w : ℂ | ‖w‖ ≤ exp (ρ²) ∧ ∃ c ∈ Icc (0 : ℝ) 1, ‖w - c‖ ≤ (exp (ρ²) - 1) + 4 ρ exp (ρ²)}` (closed and bounded,
hence compact: `Metric.isCompact_of_isClosed_isBounded`) and
`K := (fun p => fun j => (b j : ℂ) + (p.1 j - b j) * p.2) '' (closure room.smaller ×ˢ Ω_ρ)`
(compact: `room.compact_closure.prod`, continuity). For `|z.im| ≤ 1`, `δ ≤ ρ`:
`w := exp (-(δ (z - a))²) ∈ Ω_ρ` with `c := min ‖w‖ 1` (estimate of the room lemma: `‖w‖ ≤ e^{δ²}`,
phase `-2 δ² t v`, `2 δ² |t| |v| e^{-δ² t²} ≤ 2 δ e^{ρ²}`). For `K ⊆ larger`: `b + (x - b) c ∈ closure smaller`
(convexity, `contains_germ`), `‖x - b‖ ≤ D` on the compact closure, choose `ρ` with
`D ((e^{ρ²} - 1) + 4 ρ e^{ρ²}) < room.slack` and use `room.slack_ball`. -/
/-- Exponential interpolants through the smaller ordinary box with small rates take values in one
compact subset of the larger box on the whole strip of half width one. -/
theorem exists_expInterpolant_compact {n : ℕ} {b : Space n} (room : OrdinaryRoom n b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : Set (ComplexSpace n), IsCompact K ∧ K ⊆ room.larger ∧
      ∀ x : Space n, (fun j => (x j : ℂ)) ∈ room.smaller → ∀ δ a : ℝ, 0 < δ → δ ≤ ρ →
        ∀ z : ℂ, |z.im| ≤ 1 → expInterpolant b x δ a z ∈ K := by
  let Cb : ComplexSpace n := fun j => (b j : ℂ)
  have hCb : Cb ∈ room.smaller := room.contains_germ
  have hcontSub : Continuous fun w : ComplexSpace n => w - Cb := continuous_id.sub continuous_const
  obtain ⟨D, hD⟩ := room.compact_closure.exists_bound_of_continuousOn hcontSub.continuousOn
  have hD0 : 0 ≤ D := (norm_nonneg (Cb - Cb)).trans (hD Cb (subset_closure hCb))
  let cost : ℝ → ℝ := fun r => D * ((Real.exp (r ^ 2) - 1) + 4 * r * Real.exp (r ^ 2))
  have hcost0 : cost 0 = 0 := by simp [cost]
  have hcostCont : ContinuousAt cost 0 := by
    dsimp [cost]
    fun_prop
  have hcostEventually : {r : ℝ | cost r < room.slack} ∈ 𝓝 (0 : ℝ) := by
    have hopen : Set.Iio room.slack ∈ 𝓝 (cost 0) := Iio_mem_nhds (by
      rw [hcost0]
      exact room.slack_positive)
    have h := hcostCont.eventually hopen
    simpa only [Filter.eventually_iff, Set.mem_ofPred_eq] using h
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hcostEventually
  let ρ : ℝ := min (ε / 2) 1
  have hρpos : 0 < ρ := lt_min (by positivity) zero_lt_one
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρlt : ρ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hcost : cost ρ < room.slack := by
    apply hεball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hρpos]
    exact hρlt
  let B : ℝ := (Real.exp (ρ ^ 2) - 1) + 4 * ρ * Real.exp (ρ ^ 2)
  have hBD : B * D < room.slack := by
    rw [mul_comm]
    simpa [cost, B] using hcost
  have hB0 : 0 ≤ B := by
    have h1 : 1 ≤ Real.exp (ρ ^ 2) := Real.one_le_exp_iff.mpr (sq_nonneg ρ)
    have h2 : 0 ≤ Real.exp (ρ ^ 2) := (Real.exp_pos _).le
    have h3 : 0 ≤ ρ := hρpos.le
    simp only [B]
    nlinarith
  let Ω : Set ℂ := Metric.closedBall (0 : ℂ) (Real.exp (ρ ^ 2)) ∩
    ((fun p : ℝ × ℂ => (p.1 : ℂ) + p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) B))
  have hΩcompact : IsCompact Ω := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hT : IsCompact ((fun p : ℝ × ℂ => (p.1 : ℂ) + p.2) ''
          (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) B)) :=
        (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) B)).image
          ((Complex.continuous_ofReal.comp continuous_fst).add continuous_snd)
      exact Metric.isClosed_closedBall.inter hT.isClosed
    · exact Metric.isBounded_closedBall.subset inter_subset_left
  let Φ : ComplexSpace n × ℂ → ComplexSpace n :=
    fun p j => (b j : ℂ) + (p.1 j - (b j : ℂ)) * p.2
  have hΦcont : Continuous Φ := by
    apply continuous_pi
    intro j
    exact continuous_const.add
      ((((continuous_apply j).comp continuous_fst).sub continuous_const).mul continuous_snd)
  let K : Set (ComplexSpace n) := Φ '' (closure room.smaller ×ˢ Ω)
  have hKcompact : IsCompact K := (room.compact_closure.prod hΩcompact).image hΦcont
  have hKsub : K ⊆ room.larger := by
    rintro v ⟨p, hp, rfl⟩
    obtain ⟨hP, hΩ⟩ := hp
    obtain ⟨-, hΩ2⟩ := hΩ
    obtain ⟨⟨c, d⟩, ⟨hc, hd⟩, heq⟩ := hΩ2
    have hdB : ‖d‖ ≤ B := by
      rw [Metric.mem_closedBall, dist_zero_right] at hd
      exact hd
    have hy : Cb + c • (p.1 - Cb) ∈ closure room.smaller :=
      Convex.add_smul_sub_mem room.smaller_convex.closure (subset_closure hCb) hP hc
    have heqc : p.2 = (c : ℂ) + d := by simpa using heq.symm
    have hdecomp : Φ p = (Cb + c • (p.1 - Cb)) + d • (p.1 - Cb) := by
      funext j
      simp only [Φ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Cb]
      rw [heqc, Complex.real_smul]
      ring
    have hdist : ‖Φ p - (Cb + c • (p.1 - Cb))‖ ≤ B * D := by
      rw [hdecomp, add_sub_cancel_left, norm_smul]
      exact mul_le_mul hdB (hD p.1 hP) (norm_nonneg _) hB0
    have hball : Φ p ∈ Metric.ball (Cb + c • (p.1 - Cb)) room.slack := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt hdist hBD
    exact room.slack_ball _ hy hball
  refine ⟨ρ, hρpos, K, hKcompact, hKsub, ?_⟩
  intro x hx δ a hδ hδρ z hzim
  let X : ComplexSpace n := fun j => (x j : ℂ)
  have hX : X ∈ room.smaller := by simpa [X] using hx
  obtain ⟨hwnorm, c, hc0, hc1, hcoef⟩ :=
    exp_compact_coefficient_bound (δ := δ) (ρ := ρ) (z := z) (a := a) hδ hδρ hzim
  have hw1 : Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) ∈
      Metric.closedBall (0 : ℂ) (Real.exp (ρ ^ 2)) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hwnorm
  have hw2 : Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) ∈
      (fun p : ℝ × ℂ => (p.1 : ℂ) + p.2) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) B) := by
    refine ⟨(c, Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) - (c : ℂ)), ⟨⟨hc0, hc1⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hcoef
    · ring
  have hwΩ : Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2)) ∈ Ω := ⟨hw1, hw2⟩
  have hval : expInterpolant b x δ a z = Φ (X, Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2))) := by
    funext j
    simp only [expInterpolant, Φ, X]
    push_cast
    ring
  rw [hval]
  exact ⟨(X, Complex.exp (-(((δ : ℂ) * (z - a)) ^ 2))), ⟨subset_closure hX, hwΩ⟩, rfl⟩

end Hilbert16.OneRateLayers.PathSupply

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Interpolant
/-! # Room growth of Gaussian aimed families -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The function `w ↦ β + c e^{-(p (w - q))²}` has derivative `c e^{-(p (z - q))²} (-2 p² (z - q))`
at `z`. The proof bounds the first-order remainder by `exp d - 1 - d` for the exact exponent
increment `d`, which needs only the Taylor bound for the complex exponential. -/
private theorem gauss_hasDerivAt (β c p q z : ℂ) :
    HasDerivAt (fun w : ℂ => β + c * Complex.exp (-(p * (w - q)) ^ 2))
      (c * (Complex.exp (-(p * (z - q)) ^ 2) * (-2 * p ^ 2 * (z - q)))) z := by
  rw [hasDerivAt_iff_isLittleO]
  set E : ℂ := Complex.exp (-(p * (z - q)) ^ 2) with hE
  set G : ℂ := -2 * p ^ 2 * (z - q) with hG
  set M : ℝ := ‖G‖ + ‖p‖ ^ 2 with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hM1 : 0 < M + 1 := by linarith
  -- pointwise estimate on the ball of radius `1 / (M + 1)`
  have key : ∀ h : ℂ, ‖h‖ ≤ 1 / (M + 1) →
      ‖Complex.exp (-(p * (z + h - q)) ^ 2) - E - h * (E * G)‖ ≤
        ‖E‖ * (M ^ 2 + ‖p‖ ^ 2) * ‖h‖ ^ 2 := by
    intro h hh
    have hh1 : ‖h‖ ≤ 1 := by
      refine hh.trans ?_
      rw [div_le_one hM1]
      linarith
    set d : ℂ := G * h - p ^ 2 * h ^ 2 with hd
    have hsplit : -(p * (z + h - q)) ^ 2 = -(p * (z - q)) ^ 2 + d := by
      rw [hd, hG]; ring
    have hexp : Complex.exp (-(p * (z + h - q)) ^ 2) = E * Complex.exp d := by
      rw [hsplit, Complex.exp_add]
    have hdnorm : ‖d‖ ≤ M * ‖h‖ := by
      have h1 : ‖d‖ ≤ ‖G * h‖ + ‖p ^ 2 * h ^ 2‖ := by
        rw [hd]; exact norm_sub_le _ _
      have h2 : ‖G * h‖ + ‖p ^ 2 * h ^ 2‖ = ‖G‖ * ‖h‖ + ‖p‖ ^ 2 * ‖h‖ ^ 2 := by
        simp only [norm_mul, norm_pow]
      have h3 : ‖p‖ ^ 2 * ‖h‖ ^ 2 ≤ ‖p‖ ^ 2 * ‖h‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [norm_nonneg h]
      have h4 : ‖G‖ * ‖h‖ + ‖p‖ ^ 2 * ‖h‖ = M * ‖h‖ := by rw [hM]; ring
      linarith
    have hd1 : ‖d‖ ≤ 1 := by
      calc ‖d‖ ≤ M * ‖h‖ := hdnorm
        _ ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left hh hM0
        _ ≤ 1 := by rw [mul_one_div, div_le_one hM1]; linarith
    have heq : Complex.exp (-(p * (z + h - q)) ^ 2) - E - h * (E * G) =
        E * (Complex.exp d - 1 - d) - E * p ^ 2 * h ^ 2 := by
      rw [hexp, hd]; ring
    rw [heq]
    have hexpd : ‖Complex.exp d - 1 - d‖ ≤ ‖d‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hd1
    have hsq : ‖d‖ ^ 2 ≤ (M * ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdnorm 2
    calc ‖E * (Complex.exp d - 1 - d) - E * p ^ 2 * h ^ 2‖
        ≤ ‖E * (Complex.exp d - 1 - d)‖ + ‖E * p ^ 2 * h ^ 2‖ := norm_sub_le _ _
      _ = ‖E‖ * ‖Complex.exp d - 1 - d‖ + ‖E‖ * ‖p‖ ^ 2 * ‖h‖ ^ 2 := by
          simp only [norm_mul, norm_pow]
      _ ≤ ‖E‖ * ‖d‖ ^ 2 + ‖E‖ * ‖p‖ ^ 2 * ‖h‖ ^ 2 := by
          gcongr
      _ ≤ ‖E‖ * (M * ‖h‖) ^ 2 + ‖E‖ * ‖p‖ ^ 2 * ‖h‖ ^ 2 := by
          gcongr
      _ = ‖E‖ * (M ^ 2 + ‖p‖ ^ 2) * ‖h‖ ^ 2 := by ring
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set T : ℝ := ‖c‖ * (‖E‖ * (M ^ 2 + ‖p‖ ^ 2)) + 1 with hT
  have hT0 : 0 < T := by
    have : 0 ≤ ‖c‖ * (‖E‖ * (M ^ 2 + ‖p‖ ^ 2)) := by positivity
    linarith
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (1 / (M + 1)) (ε / T), lt_min (by positivity) (div_pos hε hT0), fun w hw => ?_⟩
  rw [dist_eq_norm] at hw
  have hwr : ‖w - z‖ ≤ 1 / (M + 1) := hw.le.trans (min_le_left _ _)
  have hwT : ‖w - z‖ ≤ ε / T := hw.le.trans (min_le_right _ _)
  have hk := key (w - z) hwr
  have e : z + (w - z) = w := by ring
  rw [e] at hk
  have hfun : (β + c * Complex.exp (-(p * (w - q)) ^ 2)) - (β + c * E) - (w - z) • (c * (E * G)) =
      c * (Complex.exp (-(p * (w - q)) ^ 2) - E - (w - z) * (E * G)) := by
    rw [smul_eq_mul]; ring
  show ‖(β + c * Complex.exp (-(p * (w - q)) ^ 2)) - (β + c * E) - (w - z) • (c * (E * G))‖ ≤
    ε * ‖w - z‖
  rw [hfun, norm_mul]
  have hTle : ‖w - z‖ * T ≤ ε := (le_div_iff₀ hT0).1 hwT
  calc ‖c‖ * ‖Complex.exp (-(p * (w - q)) ^ 2) - E - (w - z) * (E * G)‖
      ≤ ‖c‖ * (‖E‖ * (M ^ 2 + ‖p‖ ^ 2) * ‖w - z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hk (norm_nonneg _)
    _ = (‖c‖ * (‖E‖ * (M ^ 2 + ‖p‖ ^ 2))) * ‖w - z‖ ^ 2 := by ring
    _ ≤ T * ‖w - z‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = (‖w - z‖ * T) * ‖w - z‖ := by ring
    _ ≤ ε * ‖w - z‖ := mul_le_mul_of_nonneg_right hTle (norm_nonneg _)

/-- The complex derivative of the exponential interpolant, componentwise. -/
private theorem expInterpolant_hasDerivAt {N : ℕ} (b0 x0 : Space N) (δ a : ℝ) (z : ℂ) :
    HasDerivAt (expInterpolant b0 x0 δ a)
      (fun j => ((x0 j - b0 j : ℝ) : ℂ) *
        (Complex.exp (-((δ : ℂ) * (z - a)) ^ 2) * (-2 * (δ : ℂ) ^ 2 * (z - a)))) z := by
  rw [hasDerivAt_pi]
  intro j
  exact gauss_hasDerivAt (b0 j : ℂ) ((x0 j - b0 j : ℝ) : ℂ) (δ : ℂ) (a : ℂ) z

/-- A Gaussian tail: `s e^{-s²} ≤ 1`. -/
private theorem mul_exp_neg_sq_le_one (s : ℝ) : s * Real.exp (-s ^ 2) ≤ 1 := by
  have h1 : s ≤ Real.exp (s ^ 2) :=
    le_trans (by nlinarith [sq_nonneg (s - 1 / 2)]) (Real.add_one_le_exp (s ^ 2))
  have h2 : Real.exp (-s ^ 2) * Real.exp (s ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  calc s * Real.exp (-s ^ 2) ≤ Real.exp (s ^ 2) * Real.exp (-s ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [mul_comm]; exact h2

/-- Algebra of the Gaussian estimate, with `P` the Gaussian tail and `Q` the constant `e^{B²}`. -/
private theorem interpolant_bound_arith {δ X A B Q P : ℝ} (hδ : 0 ≤ δ) (hδB : δ ≤ B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hP0 : 0 ≤ P) (hsP : δ * |X| * P ≤ 1) (hP1 : P ≤ 1) :
    A * (Q * P) * (2 * δ ^ 2 * (|X| + 1)) ≤ 2 * A * B * Q * (1 + B) := by
  have h1 : δ ^ 2 * |X| * P ≤ B := by
    have e : δ ^ 2 * |X| * P = δ * (δ * |X| * P) := by ring
    rw [e]
    calc δ * (δ * |X| * P) ≤ B * 1 :=
          mul_le_mul hδB hsP (mul_nonneg (mul_nonneg hδ (abs_nonneg X)) hP0) hB
      _ = B := mul_one B
  have h2 : δ ^ 2 * P ≤ B ^ 2 := by
    calc δ ^ 2 * P ≤ B ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ hδ hδB 2) hP1 hP0 (sq_nonneg B)
      _ = B ^ 2 := mul_one _
  have key : A * (Q * P) * (2 * δ ^ 2 * (|X| + 1)) = (2 * A * Q) * (δ ^ 2 * |X| * P + δ ^ 2 * P) := by
    ring
  have key2 : 2 * A * B * Q * (1 + B) = (2 * A * Q) * (B + B ^ 2) := by ring
  rw [key, key2]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hA) hQ)

/-- Pointwise bound on the derivative of the exponential interpolant on the strip `|Im z| < 1`. -/
private theorem expInterpolant_deriv_norm_le {N : ℕ} (b0 x0 : Space N) (δ a A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hδB : δ ≤ B) (hx : ∀ j, |x0 j - b0 j| ≤ A)
    (z : ℂ) (hz : |z.im| < 1) :
    ‖deriv (expInterpolant b0 x0 δ a) z‖ ≤ 2 * A * B * Real.exp (B ^ 2) * (1 + B) := by
  rw [(expInterpolant_hasDerivAt b0 x0 δ a z).deriv]
  have hQ : 0 ≤ Real.exp (B ^ 2) := (Real.exp_pos _).le
  have hD : 0 ≤ 2 * A * B * Real.exp (B ^ 2) * (1 + B) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) hB) hQ) (by linarith)
  refine (pi_norm_le_iff_of_nonneg hD).2 fun j => ?_
  have hre : (-((δ : ℂ) * (z - a)) ^ 2).re = -(δ ^ 2 * (z.re - a) ^ 2) + δ ^ 2 * z.im ^ 2 := by
    simp [pow_two, Complex.mul_re, Complex.mul_im]
    ring
  have hY : z.im ^ 2 ≤ 1 := by nlinarith [abs_nonneg z.im, sq_abs z.im]
  have hP1 : Real.exp (-(δ * |z.re - a|) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (δ * |z.re - a|)])
  have hP0 : 0 ≤ Real.exp (-(δ * |z.re - a|) ^ 2) := (Real.exp_pos _).le
  have hnormE : ‖Complex.exp (-((δ : ℂ) * (z - a)) ^ 2)‖ ≤
      Real.exp (B ^ 2) * Real.exp (-(δ * |z.re - a|) ^ 2) := by
    rw [Complex.norm_exp, hre, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : (δ * |z.re - a|) ^ 2 = δ ^ 2 * (z.re - a) ^ 2 := by rw [mul_pow, sq_abs]
    have h2 : δ ^ 2 * z.im ^ 2 ≤ B ^ 2 := by
      calc δ ^ 2 * z.im ^ 2 ≤ B ^ 2 * 1 :=
            mul_le_mul (pow_le_pow_left₀ hδ hδB 2) hY (sq_nonneg _) (sq_nonneg _)
        _ = B ^ 2 := mul_one _
    rw [h1]
    linarith
  have hw : ‖z - (a : ℂ)‖ ≤ |z.re - a| + 1 := by
    have h := Complex.norm_le_abs_re_add_abs_im (z - (a : ℂ))
    have hr : (z - (a : ℂ)).re = z.re - a := by simp
    have hi : (z - (a : ℂ)).im = z.im := by simp
    rw [hr, hi] at h
    linarith
  have h2n : ‖(-2 * (δ : ℂ) ^ 2 * (z - (a : ℂ)))‖ = 2 * δ ^ 2 * ‖z - (a : ℂ)‖ := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [norm_mul, norm_mul, norm_neg, h2, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hδ]
  have hlhs : ‖((x0 j - b0 j : ℝ) : ℂ) * (Complex.exp (-((δ : ℂ) * (z - a)) ^ 2) *
      (-2 * (δ : ℂ) ^ 2 * (z - a)))‖ =
      |x0 j - b0 j| * ‖Complex.exp (-((δ : ℂ) * (z - a)) ^ 2)‖ * (2 * δ ^ 2 * ‖z - (a : ℂ)‖) := by
    rw [norm_mul, norm_mul, h2n, Complex.norm_real, Real.norm_eq_abs]
    ring
  rw [hlhs]
  have hstep : |x0 j - b0 j| * ‖Complex.exp (-((δ : ℂ) * (z - a)) ^ 2)‖ *
      (2 * δ ^ 2 * ‖z - (a : ℂ)‖) ≤
      A * (Real.exp (B ^ 2) * Real.exp (-(δ * |z.re - a|) ^ 2)) *
        (2 * δ ^ 2 * (|z.re - a| + 1)) := by
    refine mul_le_mul (mul_le_mul (hx j) hnormE (norm_nonneg _) hA) ?_ (by positivity)
      (mul_nonneg hA (mul_nonneg hQ hP0))
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  refine hstep.trans (interpolant_bound_arith hδ hδB hA hB hQ hP0 ?_ hP1)
  exact mul_exp_neg_sq_le_one (δ * |z.re - a|)

/-- The entering exceptional constant of a free path is nonnegative. -/
private theorem entering_nonneg {m' k' : ℕ} {F' : FlagSignature m' k'} (P : FreePath F')
    (hP : ∀ i x, P.uncappedAnchor i = some x → 0 < x) (j : Fin m') :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · unfold FreePath.exceptional
    split
    · norm_num
    · rename_i x hx
      exact Real.log_nonneg (by linarith [hP _ x hx])
  · exact le_rfl

/-- The real part of the room scale is bounded below by a constant of the buffer exponent `p`:
`e^L / (1 + L)^q ≥ 1 / (2^p p!)` for `L ≥ 1` and `q ≤ p`. -/
private theorem exp_div_pow_ge (L : ℝ) (q p : ℕ) (hL : 1 ≤ L) (hq : q ≤ p) :
    1 / (2 ^ p * (p.factorial : ℝ)) ≤ Real.exp L / (1 + L) ^ q := by
  have hf : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have hE : 0 < Real.exp L := Real.exp_pos L
  have hpos : 0 < (1 + L) ^ q := pow_pos (by linarith) q
  have h1 : (1 + L) ^ q ≤ (1 + L) ^ p := pow_le_pow_right₀ (by linarith) hq
  have h2 : (1 + L) ^ p ≤ (2 * L) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
  have h3 : L ^ p / p.factorial ≤ Real.exp L := Real.pow_div_factorial_le_exp L (by linarith) p
  have h4 : L ^ p ≤ Real.exp L * p.factorial := (div_le_iff₀ hf).1 h3
  have h5 : (1 + L) ^ q ≤ Real.exp L * (2 ^ p * p.factorial) := by
    calc (1 + L) ^ q ≤ (1 + L) ^ p := h1
      _ ≤ (2 * L) ^ p := h2
      _ = 2 ^ p * L ^ p := mul_pow 2 L p
      _ ≤ 2 ^ p * (Real.exp L * p.factorial) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Real.exp L * (2 ^ p * p.factorial) := by ring
  rw [div_le_div_iff₀ (mul_pos (pow_pos two_pos p) hf) hpos, one_mul]
  exact h5

/- Proof sketch. Write `w := δ i * (z - a i)`. From `hval`, `deriv (test i).ordinary.value z` is
`fun j => (x i j - b j) * exp (-w ^ 2) * (-2 * δ i * w)` (`expInterpolant`; `HasDerivAt` of
`Complex.exp ∘ (fun z => -(δ (z - a))^2)`, `hasDerivAt_pi`). On a room, `z ∈ (test i).ordinary.domain`
(`full_ordinary_range`), so `|z.im| < 1` (`hdomain`). Then
`‖exp (-w ^ 2)‖ = exp (-(δ i)^2 ((z.re - a i)^2 - z.im^2)) ≤ exp (D₀ ^ 2) * exp (-s ^ 2)` with
`s := δ i * |z.re - a i|`, and `‖w‖ ≤ s + D₀`. Hence each coordinate of the derivative is at most
`2 * D₀ * M₀ * exp (D₀ ^ 2) * (s * exp (-s ^ 2) + D₀ * exp (-s ^ 2)) ≤ 2 * D₀ * M₀ * exp (D₀ ^ 2) * (1 + D₀)`
(`s * exp (-s^2) ≤ 1`, `exp (-s^2) ≤ 1`), uniformly in `i`, and
`OrdinaryRoomGrowth.of_deriv_bound test threshold p hp D` concludes with that `D`.
source: 04-calculus.tex:46–62 (raw growth with common constants on each member's forward domain); the aimed
interpolants of the chart path supply, 03-separation.tex:1131–1166.
constants: D = 2 D₀ M₀ e^{D₀²} (1 + D₀). -/
/-- A family of tests whose ordinary values are the Gaussian interpolants `expInterpolant b (x i) (δ i) (a i)`
with rates `0 ≤ δ i ≤ D₀`, displacements `|x i j - b j| ≤ M₀`, ordinary domains in the strip `|Im z| < 1`
and buffer exponents at most `p` has the room growth of its ordinary derivatives past any threshold: the
derivative is bounded on the strip by a constant of `D₀` and `M₀`.
Source: 04-calculus.tex:46–62; 03-separation.tex:1131–1166. -/
theorem OrdinaryRoomGrowth.of_expInterpolant {R : PacketRequest m n k b} {ι : Type}
    (test : ι → PacketTest F n b R) (threshold : RateThreshold m) (p : ℕ)
    (hp : ∀ i, (test i).geometry.bufferPower ≤ p) (x : ι → Space n) (δ a : ι → ℝ) (D₀ M₀ : ℝ)
    (hδ : ∀ i, 0 ≤ δ i) (hδD : ∀ i, δ i ≤ D₀) (hx : ∀ i j, |x i j - b j| ≤ M₀)
    (hdomain : ∀ i, (test i).ordinary.domain ⊆ {z : ℂ | |z.im| < 1})
    (hval : ∀ i, (test i).ordinary.value = expInterpolant b (x i) (δ i) (a i)) :
    OrdinaryRoomGrowth test threshold := by
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = max M₀ 0 := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = max D₀ 0 := ⟨_, rfl⟩
  have hA : 0 ≤ A := by rw [hA_def]; exact le_max_right _ _
  have hB : 0 ≤ B := by rw [hB_def]; exact le_max_right _ _
  have hxA : ∀ i j, |x i j - b j| ≤ A := fun i j => by
    rw [hA_def]; exact (hx i j).trans (le_max_left _ _)
  have hδB : ∀ i, δ i ≤ B := fun i => by
    rw [hB_def]; exact (hδD i).trans (le_max_left _ _)
  have hf : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have hcpos : (0 : ℝ) < 1 / (2 ^ p * (p.factorial : ℝ)) :=
    div_pos one_pos (mul_pos (pow_pos two_pos p) hf)
  have hDbound : ∀ i (z : ℂ), |z.im| < 1 →
      ‖deriv (test i).ordinary.value z‖ ≤ 2 * A * B * Real.exp (B ^ 2) * (1 + B) := by
    intro i z hz1
    rw [hval i]
    exact expInterpolant_deriv_norm_le b (x i) (δ i) (a i) A B hA hB (hδ i) (hδB i) (hxA i) z hz1
  unfold OrdinaryRoomGrowth
  refine ⟨Real.log (max 1 (2 * A * B * Real.exp (B ^ 2) * (1 + B))) / (1 / (2 ^ p * (p.factorial : ℝ))),
    fun i sign j z hz hcut _ => ?_⟩
  have hz1 : |z.im| < 1 := hdomain i ((test i).full_ordinary_range sign j z hz hcut).1
  have hlog : Real.log (max 1 ‖deriv (test i).ordinary.value z‖) ≤
      Real.log (max 1 (2 * A * B * Real.exp (B ^ 2) * (1 + B))) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
      (max_le_max le_rfl (hDbound i z hz1))
  have hL : 1 < (test i).path.referenceLog j z.re :=
    (test i).geometry.reference_positive sign j j z.re hz.1
  have hbuf := (test i).geometry.retained_buffer sign j j z le_rfl hz
  have hsc : (test i).path.scale j z.re = Real.exp ((test i).path.referenceLog j z.re) := rfl
  rw [hsc] at hbuf
  have hent : 0 ≤ (test i).path.enteringExceptional j :=
    entering_nonneg (test i).path (test i).path.uncapped_positive j
  have hgrow := exp_div_pow_ge ((test i).path.referenceLog j z.re) (test i).geometry.bufferPower p
    hL.le (hp i)
  have hkey : 1 / (2 ^ p * (p.factorial : ℝ)) ≤
      (((test i).geometry.determination sign j).scale j z).re +
        (test i).path.enteringExceptional j := by
    linarith
  have hK : 0 ≤ Real.log (max 1 (2 * A * B * Real.exp (B ^ 2) * (1 + B))) /
      (1 / (2 ^ p * (p.factorial : ℝ))) :=
    div_nonneg (Real.log_nonneg (le_max_left _ _)) hcpos.le
  calc Real.log (max 1 ‖deriv (test i).ordinary.value z‖)
      ≤ Real.log (max 1 (2 * A * B * Real.exp (B ^ 2) * (1 + B))) := hlog
    _ = Real.log (max 1 (2 * A * B * Real.exp (B ^ 2) * (1 + B))) /
          (1 / (2 ^ p * (p.factorial : ℝ))) * (1 / (2 ^ p * (p.factorial : ℝ))) :=
        (div_mul_cancel₀ _ hcpos.ne').symm
    _ ≤ Real.log (max 1 (2 * A * B * Real.exp (B ^ 2) * (1 + B))) /
          (1 / (2 ^ p * (p.factorial : ℝ))) *
          ((((test i).geometry.determination sign j).scale j z).re +
            (test i).path.enteringExceptional j) :=
        mul_le_mul_of_nonneg_left hkey hK

end Hilbert16.OneRateLayers.PathSupply

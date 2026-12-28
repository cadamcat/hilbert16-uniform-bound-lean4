import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorAnalytic
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.EntireGaussian
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.GaussianControls
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.GaussianRoomBound
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.GaussianSquares
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Filter Hilbert16.Blueprint
open scoped Topology

open private norm_iteratedDeriv_scaledGauss_le
  from Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.GaussianControls

/-- A positive scale at most `(1/4)/(1+width)` keeps scaled height at most one half
on the closed strip of that width. -/
private theorem abs_scaled_height_le_half (delta width t : ℝ)
    (hδ : 0 < delta) (hw : 0 ≤ width)
    (hδw : delta ≤ (1 / 4) / (1 + width)) (ht : |t| ≤ width) :
    |delta * t| ≤ (1 : ℝ) / 2 := by
  have hden : 0 < 1 + width := by linarith
  have hstep : delta * |t| ≤ ((1 / 4) / (1 + width)) * width := by
    calc
      delta * |t| ≤ ((1 / 4) / (1 + width)) * |t| :=
        mul_le_mul_of_nonneg_right hδw (abs_nonneg _)
      _ ≤ ((1 / 4) / (1 + width)) * width :=
        mul_le_mul_of_nonneg_left ht (div_nonneg (by norm_num) hden.le)
  have hquart : ((1 / 4) / (1 + width)) * width ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div₀, div_le_iff₀ hden]
    nlinarith
  calc
    |delta * t| = delta * |t| := by rw [abs_mul, abs_of_pos hδ]
    _ ≤ ((1 / 4) / (1 + width)) * width := hstep
    _ ≤ 1 / 4 := hquart
    _ ≤ 1 / 2 := by norm_num

/-- The entire Gaussian, restricted to the open strip of the advertised width.
The complex value, real reference, return and slow jets stay the global ones. -/
private theorem exists_gaussianProbeScalar (N : ℕ)
    (delta center start width : ℝ) (hdelta : 0 < delta) (hwidth : 0 < width) :
    ∃ scalar : OrdinaryTest 1 (0 : Space 1) N,
      scalar.domain = {z : ℂ | |z.im| < width} ∧
      scalar.start = start ∧
      scalar.halfWidth = width ∧
      (∀ z : ℂ, ∀ j : Fin 1, scalar.value z j =
        Complex.exp (-((delta : ℂ) * (z - (center : ℂ))) ^ 2)) ∧
      (∀ u : ℝ, ∀ j : Fin 1, scalar.real_reference u j =
        Real.exp (-(delta * (u - center)) ^ 2)) := by
  obtain ⟨O, hOd, _, _, hOv, hOr⟩ :=
    entireGaussianScalar_exists delta center start width hdelta hwidth N
  have hopen : IsOpen {z : ℂ | |z.im| < width} :=
    isOpen_lt (by fun_prop) continuous_const
  refine ⟨{
    domain := {z : ℂ | |z.im| < width}
    domain_open := hopen
    value := O.value
    holomorphic := fun z _ =>
      O.holomorphic z (by rw [hOd]; exact Set.mem_univ z)
    real_symmetric := fun z _ _ =>
      O.real_symmetric z (by rw [hOd]; exact Set.mem_univ z)
        (by rw [hOd]; exact Set.mem_univ (star z))
    start := start
    halfWidth := width
    halfWidth_positive := hwidth
    forward_domain := fun _ _ him => him
    real_reference := O.real_reference
    real_agreement := fun u _ =>
      O.real_agreement u (by rw [hOd]; exact Set.mem_univ (u : ℂ))
    return_to_germ := O.return_to_germ
    slow_jets := O.slow_jets
  }, rfl, rfl, rfl, hOv, hOr⟩

/- Choose delta as the minimum of real 1/(a+1), (1/4)/(1+abs center),
and (1/4)/(1+width). Restrict the accepted entire Gaussian to the given
open strip, retaining its global functions. Apply GaussianControls and
GaussianRoomBound; use OpenPrivate for norm_iteratedDeriv_scaledGauss_le
at order one to obtain the common derivative bound three. Delta tends
to zero, so GaussianSquares gives convergence on the global value. -/
/-- Gaussian scalar probes have common finite controls on prescribed
member strips and converge to one on squares about their chosen centers.
Source: 02-flags.tex:338–347; 03-separation.tex:1146–1166,1288–1299;
04-calculus.tex:46–77,715–784. -/
theorem gaussianProbeScalars_exists {m N : ℕ}
    (center start width : ℕ → ℝ) (width_positive : ∀ a, 0 < width a)
    (region : ℕ → Bool → Fin m → Set ℂ) (commonStart : ℕ → ℝ)
    (room_width : ∀ a sign j z, z ∈ region a sign j → |z.im| < width a) :
    ∃ scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N,
      ScalarFullRealControls scalar ∧
      ScalarInitialRoomControls scalar region commonStart ∧
      (∀ a, (scalar a).domain = {z : ℂ | |z.im| < width a} ∧
        (scalar a).start = start a ∧ (scalar a).halfWidth = width a) ∧
      (∀ a, (scalar a).value ((center a : ℝ) : ℂ) 0 = 1) ∧
      (∀ a sign j z, z ∈ region a sign j → ‖(scalar a).value z‖ ≤ 2) ∧
      (∀ M : ℕ, OrdinaryDerivativeTaylor scalar region M) ∧
      ∀ radius epsilon : ℝ, 0 < radius → 0 < epsilon →
        ∀ᶠ a in atTop, ∀ z : ℂ,
          |z.re - center a| ≤ radius → |z.im| ≤ radius →
          ‖(scalar a).value z 0 - 1‖ < epsilon := by
  let delta : ℕ → ℝ := fun a =>
    min ((1 : ℝ) / ((a : ℝ) + 1))
      (min (((1 : ℝ) / 4) / (1 + |center a|)) (((1 : ℝ) / 4) / (1 + width a)))
  have hpos : ∀ a, 0 < delta a := by
    intro a
    unfold delta
    refine lt_min ?_ (lt_min ?_ ?_)
    · exact div_pos one_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg a) one_pos)
    · exact div_pos (by norm_num) (by linarith [abs_nonneg (center a)])
    · exact div_pos (by norm_num) (by linarith [width_positive a])
  have hcenter : ∀ a, delta a ≤ (1 / 4) / (1 + |center a|) := by
    intro a
    unfold delta
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδwidth : ∀ a, delta a ≤ (1 / 4) / (1 + width a) := by
    intro a
    unfold delta
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : ∀ a, delta a ≤ 1 / 2 := by
    intro a
    have hden : 0 < 1 + |center a| := by linarith [abs_nonneg (center a)]
    have h14 : (1 / 4) / (1 + |center a|) ≤ 1 / 4 := by
      rw [div_le_iff₀ hden]
      nlinarith [abs_nonneg (center a)]
    linarith [hcenter a, h14]
  have htend : Tendsto delta atTop (nhds 0) := by
    refine squeeze_zero (fun a => (hpos a).le) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro a
    unfold delta
    exact min_le_left _ _
  have hexists (a : ℕ) :=
    exists_gaussianProbeScalar N (delta a) (center a) (start a) (width a)
      (hpos a) (width_positive a)
  let scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N := fun a => Classical.choose (hexists a)
  have hspec (a : ℕ) := Classical.choose_spec (hexists a)
  have hdom (a : ℕ) : (scalar a).domain = {z : ℂ | |z.im| < width a} := (hspec a).1
  have hstart (a : ℕ) : (scalar a).start = start a := (hspec a).2.1
  have hhalf (a : ℕ) : (scalar a).halfWidth = width a := (hspec a).2.2.1
  have hval (a : ℕ) (z : ℂ) (j : Fin 1) : (scalar a).value z j =
      Complex.exp (-((delta a : ℂ) * (z - (center a : ℂ))) ^ 2) :=
    (hspec a).2.2.2.1 z j
  have href (a : ℕ) (u : ℝ) (j : Fin 1) : (scalar a).real_reference u j =
      Real.exp (-(delta a * (u - center a)) ^ 2) :=
    (hspec a).2.2.2.2 u j
  have hheight (a : ℕ) {t : ℝ} (ht : |t| < width a) : delta a * |t| ≤ 1 / 2 := by
    have h := abs_scaled_height_le_half (delta a) (width a) t (hpos a)
      (width_positive a).le (hδwidth a) ht.le
    rwa [abs_mul, abs_of_pos (hpos a)] at h
  refine ⟨scalar, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact gaussian_fullRealControls_of_scaled_domain scalar delta center hpos hcenter hsmall
      (fun a z hz => by
        rw [hdom a] at hz
        exact hheight a hz)
      (fun a z => hval a z 0)
      (fun a u => href a u 0)
  · refine ⟨⟨?_, ?_⟩, ⟨3, ?_⟩⟩
    · intro a z _ him
      rw [hhalf a] at him
      rw [hdom a]
      exact him
    · intro a sign j z hz
      rw [hhalf a]
      exact room_width a sign j z hz
    · intro a sign j z hz
      have him : |z.im| < width a := room_width a sign j z hz
      have hht : |delta a * z.im| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (hpos a)]
        exact hheight a him
      have hzdom : z ∈ (scalar a).domain := by
        rw [hdom a]
        exact him
      have hdiff : DifferentiableAt ℂ (scalar a).value z :=
        ((scalar a).holomorphic z hzdom).differentiableAt
      rw [deriv_pi (differentiableAt_pi.mp hdiff)]
      rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      intro k
      have hfun : (fun w => (scalar a).value w k) =
          fun w => Complex.exp (-((delta a : ℂ) * (w - (center a : ℂ))) ^ 2) := by
        funext w
        exact hval a w k
      rw [hfun, ← iteratedDeriv_one]
      have hbound := norm_iteratedDeriv_scaledGauss_le (a := center a) (hpos a) (hsmall a) hht 1
      simp only [Nat.factorial_one, Nat.cast_one, one_mul] at hbound
      exact hbound
  · intro a
    exact ⟨hdom a, hstart a, hhalf a⟩
  · intro a
    rw [hval a ((center a : ℂ)) 0]
    simp only [sub_self, mul_zero, sq, neg_zero, Complex.exp_zero]
  · intro a sign j z hz
    have hht : |delta a * z.im| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (hpos a)]
      exact hheight a (room_width a sign j z hz)
    have hexp : ‖Complex.exp (-((delta a : ℂ) * (z - (center a : ℂ))) ^ 2)‖ ≤ 2 :=
      norm_gaussian_le_two_of_scaled_height (delta a) (center a) z hht
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    intro k
    rw [hval a z k]
    exact hexp
  · intro M
    apply OrdinaryDerivativeTaylor.of_complexJets _ _ M
      (((max 1 M + 1).factorial : ℝ) * 3) (by positivity)
    · intro a sign j u v inside t ht
      have height : |v| < width a := by simpa using room_width a sign j _ inside
      rw [hdom a]
      have him : ((u : ℂ) + (t : ℂ) * (Complex.I * v)).im = t * v := by simp
      change |((u : ℂ) + (t : ℂ) * (Complex.I * v)).im| < width a
      rw [him, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg v) ht.2).trans_lt height
    · intro a j p _ order z inside
      rw [hdom a] at inside
      have hht : |delta a * z.im| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (hpos a)]
        exact hheight a inside
      rw [show (fun w => (scalar a).value w j) = _ from funext (fun w => hval a w j)]
      have fact : (p.factorial : ℝ) ≤ (max 1 M + 1).factorial := by
        exact_mod_cast Nat.factorial_le order
      exact (norm_iteratedDeriv_scaledGauss_le (a := center a) (hpos a) (hsmall a) hht p).trans
        (mul_le_mul_of_nonneg_right fact (by norm_num))
  · intro radius epsilon hr he
    refine (gaussian_squares_of_scale_zero delta center htend radius epsilon hr he).mono ?_
    intro a ha z hre him
    rw [hval a z 0]
    exact ha z hre him

end Hilbert16.OrdinaryPacketPackages

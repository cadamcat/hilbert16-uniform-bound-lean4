import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.L3Schwarz
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.SwapPiece
/-!
# Annulus data after exchanging clock and state

After exchanging clock and state, a logarithmic annulus is again a
logarithmic annulus: the profiles keep their values with exchanged powers,
the amplitude is inverted, and the factor is inverted. The inverse factor
is analytic and bounded where the factor stays within one half of one,
which holds on a uniform room around every actual ordinary center by the
Schwarz bound, so the exchanged data have local factor rooms. The chart
atlas exchanges its clock and state, and a frame for the original data
gives a frame for the exchanged data.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem ne_zero_of_near_one {z : ℂ} (hz : z ∈ ball (1 : ℂ) (1 / 2)) : z ≠ 0 := by
  intro h0
  rw [h0, mem_ball, dist_comm, dist_zero_right, norm_one] at hz
  norm_num at hz

theorem norm_ge_of_near_one {z : ℂ} (hz : z ∈ ball (1 : ℂ) (1 / 2)) : 1 / 2 ≤ ‖z‖ := by
  rw [mem_ball, dist_eq_norm] at hz
  have h := norm_sub_norm_le (1 : ℂ) (1 - z)
  rw [norm_one, sub_sub_cancel] at h
  rw [norm_sub_rev] at hz
  linarith

/-- The reciprocal of a bounded analytic field where it stays near one. -/
def invField {n : ℕ} (F : BoundedAnalyticField n) : BoundedAnalyticField n where
  domain := F.domain ∩ F.value ⁻¹' ball (1 : ℂ) (1 / 2)
  domain_open := F.analytic.continuousOn.isOpen_inter_preimage F.domain_open isOpen_ball
  value := fun z => (F.value z)⁻¹
  analytic := fun z hz => (F.analytic z hz.1).inv (ne_zero_of_near_one hz.2)
  bound := 2
  bound_positive := two_pos
  bounded := by
    intro z hz
    rw [norm_inv]
    have h := norm_ge_of_near_one hz.2
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  real_values := by
    intro x hx
    have h := F.real_values x hx.1
    rw [Complex.inv_im, h, neg_zero, zero_div]

/-- Profiles with exchanged powers. -/
def swapProfiles (X : ScalarProfiles a) : ScalarProfiles a where
  count := X.count
  coefficient := X.coefficient
  clockPower := fun j => X.statePower j
  statePower := fun j => X.clockPower j
  nonconstant := fun j => (X.nonconstant j).symm

theorem swapProfiles_value (X : ScalarProfiles a) (p : Space a) (τ u : ℝ) :
    (swapProfiles X).value p u τ = X.value p τ u := by
  funext j
  simp only [ScalarProfiles.value, swapProfiles]
  ring

/-- The room radius of the inverse factor. -/
def swapRadius {ε : ℝ} (N : AnnulusData P ε) : ℝ :=
  min (N.factor.radius / 4) (N.factor.radius / (8 * N.factor.field.bound))

theorem swapRadius_pos {ε : ℝ} (N : AnnulusData P ε) : 0 < swapRadius N := by
  have h1 := N.factor.radius_positive
  have h2 := N.factor.field.bound_positive
  unfold swapRadius
  exact lt_min (by positivity) (by positivity)

/-- The inverse factor. -/
def swapFactor {ε : ℝ} (N : AnnulusData P ε) : WeakFactor a N.profiles.count where
  ordinaryCount := N.factor.ordinaryCount
  ordinary := N.factor.ordinary
  radius := swapRadius N
  radius_positive := swapRadius_pos N
  field := invField N.factor.field

set_option maxHeartbeats 1000000 in
/-- Arguments with small profiles lie near the real center. -/
theorem args_near_center {k r : ℕ} (o : Space k) (X : Space r) (ε : ℝ) (hε : 0 ≤ ε)
    (hX : ∀ j, |X j| ≤ ε) :
    dist (complexify (Fin.append (Fin.append o X) (fun _ : Fin 1 => (0 : ℝ))))
      (cellCenter (r := r) o) ≤ ε := by
  rw [dist_eq_norm]
  have hsub : complexify (Fin.append (Fin.append o X) (fun _ : Fin 1 => (0 : ℝ))) -
      cellCenter (r := r) o =
      complexify (Fin.append (Fin.append (0 : Space k) X) (fun _ : Fin 1 => (0 : ℝ))) := by
    ext l
    refine Fin.addCases (fun m => ?_) (fun m => ?_) l
    · refine Fin.addCases (fun n => ?_) (fun n => ?_) m
      · simp [cellCenter, complexify]
      · simp [cellCenter, complexify]
    · simp [cellCenter, complexify]
  rw [hsub, norm_complexify]
  refine (pi_norm_le_iff_of_nonneg hε).mpr fun l => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) l
  · refine Fin.addCases (fun n => ?_) (fun n => ?_) m
    · simpa using hε
    · simpa using hX n
  · simpa using hε

section Facts

variable {ε : ℝ} (N : AnnulusData P ε)

/-- The factor is one at actual real centers. -/
theorem center_value_one (x : Space (a + 2)) (hx : x ∈ P.region) :
    N.factor.field.value (cellCenter (r := N.profiles.count)
      (N.factor.ordinary (fun j => x (Fin.castAdd 2 j)))) = 1 := by
  have hR := N.factor.radius_positive
  have hdom := N.room x hx (mem_ball_self (by linarith))
  have hre := N.normalized x hx
  have him := N.factor.field.real_values _ hdom
  apply Complex.ext
  · exact hre
  · exact him

/-- Near actual real centers the factor stays within one half of one. -/
theorem near_center (x : Space (a + 2)) (hx : x ∈ P.region) (w : ComplexSpace _)
    (hw : w ∈ ball (cellCenter (r := N.profiles.count)
      (N.factor.ordinary (fun j => x (Fin.castAdd 2 j)))) (2 * swapRadius N)) :
    ‖N.factor.field.value w - 1‖ < 1 / 2 := by
  set c := cellCenter (r := N.profiles.count) (N.factor.ordinary (fun j => x (Fin.castAdd 2 j)))
    with hc
  have hR := N.factor.radius_positive
  have hB := N.factor.field.bound_positive
  have hρ1 : swapRadius N ≤ N.factor.radius / 4 := min_le_left _ _
  have hρ2 : swapRadius N ≤ N.factor.radius / (8 * N.factor.field.bound) := min_le_right _ _
  have h1 := center_value_one N x hx
  rw [← hc] at h1
  rw [← h1]
  by_cases hwc : w = c
  · rw [hwc, sub_self, norm_zero]; norm_num
  have hd : 0 < ‖w - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwc)
  have hwd : ‖w - c‖ < 2 * swapRadius N := by rw [← dist_eq_norm]; exact hw
  set R₁ := 2 * N.factor.radius / ‖w - c‖ with hR₁
  have hU : ∀ μ : ℂ, ‖μ‖ < R₁ → c + μ • (w - c) ∈ N.factor.field.domain := by
    intro μ hμ
    apply N.room x hx
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    rw [hR₁, lt_div_iff₀ hd] at hμ
    exact hμ
  have hb : ∀ μ : ℂ, ‖μ‖ < R₁ →
      ‖N.factor.field.value (c + μ • (w - c)) - N.factor.field.value c‖ ≤
        2 * N.factor.field.bound := by
    intro μ hμ
    have h2 := N.factor.field.bounded _ (hU μ hμ)
    have h3 := N.factor.field.bounded c (N.room x hx (mem_ball_self (by linarith)))
    calc ‖N.factor.field.value (c + μ • (w - c)) - N.factor.field.value c‖
        ≤ ‖N.factor.field.value (c + μ • (w - c))‖ + ‖N.factor.field.value c‖ :=
          norm_sub_le _ _
      _ ≤ 2 * N.factor.field.bound := by linarith
  have h1R : ‖(1 : ℂ)‖ < R₁ := by
    rw [norm_one, hR₁, lt_div_iff₀ hd]
    linarith
  have hs := schwarz_line N.factor.field.value N.factor.field.domain N.factor.field.analytic
    c (w - c) R₁ (2 * N.factor.field.bound) hU hb 1 h1R
  rw [one_smul, add_sub_cancel, norm_one, mul_one] at hs
  have e : 2 * N.factor.field.bound / R₁ = N.factor.field.bound * ‖w - c‖ / N.factor.radius := by
    rw [hR₁]; field_simp
  rw [e] at hs
  have h4 : N.factor.field.bound * ‖w - c‖ / N.factor.radius ≤ 1 / 4 := by
    rw [div_le_iff₀ hR]
    have h5 : ‖w - c‖ ≤ 2 * (N.factor.radius / (8 * N.factor.field.bound)) := by linarith
    have h6 : N.factor.field.bound * (2 * (N.factor.radius / (8 * N.factor.field.bound))) =
        N.factor.radius / 4 := by field_simp; ring
    nlinarith
  linarith

/-- At actual points the factor is real at its arguments. -/
theorem actual_value_real (x : Space (a + 2)) (hx : x ∈ P.region) :
    N.factor.field.value (complexify (N.factor.arguments (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
        (P.coordinate x).2) 0)) = (actualFactor N x : ℂ) := by
  obtain ⟨-, h2, -⟩ := N.bounds x hx
  have hR := N.factor.radius_positive
  have hdom : complexify (N.factor.arguments (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
        (P.coordinate x).2) 0) ∈ N.factor.field.domain := by
    apply N.room x hx
    rw [mem_ball] at h2 ⊢
    linarith
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    exact N.factor.field.real_values _ hdom

end Facts

set_option maxHeartbeats 1000000 in
/-- The annulus data with clock and state exchanged. -/
def swapData {ε : ℝ} (N : AnnulusData P ε) (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (hε : ε ≤ 1 / 2) (hερ : ε < swapRadius N) :
    AnnulusData (swapPiece N hm hc hε) (2 * ε) where
  profiles := swapProfiles N.profiles
  factor := swapFactor N
  amplitude := fun p => (N.amplitude p)⁻¹
  clockPower := 0
  statePower := 1
  amplitude_nonzero := fun x hx => inv_ne_zero (N.amplitude_nonzero x hx)
  positive_state := fun x hx => P.positive_clock x hx
  normalized := by
    intro x hx
    show ((N.factor.field.value (complexify (Fin.append (Fin.append
      (N.factor.ordinary (fun j => x (Fin.castAdd 2 j))) (0 : Space N.profiles.count))
        (fun _ : Fin 1 => (0 : ℝ)))))⁻¹).re = 1
    have h := center_value_one N x hx
    unfold cellCenter at h
    rw [h, inv_one, Complex.one_re]
  room := by
    intro x hx w hw
    have hR := N.factor.radius_positive
    have hρ1 : swapRadius N ≤ N.factor.radius / 4 := min_le_left _ _
    refine ⟨N.room x hx ?_, ?_⟩
    · have hw' : dist w (cellCenter (r := N.profiles.count)
          (N.factor.ordinary (fun j => x (Fin.castAdd 2 j)))) < 2 * swapRadius N := hw
      exact Metric.mem_ball.mpr (lt_of_lt_of_le hw' (by linarith))
    · show N.factor.field.value w ∈ ball (1 : ℂ) (1 / 2)
      exact Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact near_center N x hx w hw)
  ordinary_bound := N.ordinary_bound
  bounds := by
    intro x hx
    obtain ⟨hX, -, h3⟩ := N.bounds x hx
    have hε0 : 0 ≤ ε := by
      rcases Nat.eq_zero_or_pos N.profiles.count with h0 | h0
      · have := swapRadius_pos N
        have h4 := abs_nonneg (actualFactor N x - 1)
        unfold actualFactor at h4
        linarith
      · exact le_trans (abs_nonneg _) (hX ⟨0, h0⟩).le
    have hval : (swapProfiles N.profiles).value (fun j => x (Fin.castAdd 2 j))
        ((swapPiece N hm hc hε).coordinate x).1 ((swapPiece N hm hc hε).coordinate x).2 =
        N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
          (P.coordinate x).2 :=
      swapProfiles_value N.profiles _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro j
      show |(swapProfiles N.profiles).value (fun j => x (Fin.castAdd 2 j))
        ((swapPiece N hm hc hε).coordinate x).1 ((swapPiece N hm hc hε).coordinate x).2 j| <
          2 * ε
      rw [hval]
      have := hX j
      linarith [abs_nonneg (N.profiles.value (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1 (P.coordinate x).2 j)]
    · show complexify ((swapFactor N).arguments (fun j => x (Fin.castAdd 2 j))
        ((swapProfiles N.profiles).value (fun j => x (Fin.castAdd 2 j))
          ((swapPiece N hm hc hε).coordinate x).1 ((swapPiece N hm hc hε).coordinate x).2) 0) ∈
        ball (cellCenter (r := N.profiles.count) (N.factor.ordinary
          (fun j => x (Fin.castAdd 2 j)))) (swapRadius N)
      rw [hval]
      exact Metric.mem_ball.mpr
        (lt_of_le_of_lt (args_near_center _ _ ε hε0 fun j => (hX j).le) hερ)
    · show |((N.factor.field.value (complexify ((swapFactor N).arguments
          (fun j => x (Fin.castAdd 2 j))
        ((swapProfiles N.profiles).value (fun j => x (Fin.castAdd 2 j))
          ((swapPiece N hm hc hε).coordinate x).1
            ((swapPiece N hm hc hε).coordinate x).2) 0)))⁻¹).re - 1| < 2 * ε
      rw [hval]
      have hreal := actual_value_real N x hx
      have hpos := actualFactor_pos N hε x hx
      have e : (N.factor.field.value (complexify ((swapFactor N).arguments
          (fun j => x (Fin.castAdd 2 j))
          (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
            (P.coordinate x).2) 0)))⁻¹.re = (actualFactor N x)⁻¹ := by
        have : (swapFactor N).arguments (fun j => x (Fin.castAdd 2 j))
            (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
              (P.coordinate x).2) 0 = N.factor.arguments (fun j => x (Fin.castAdd 2 j))
            (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
              (P.coordinate x).2) 0 := rfl
        rw [this, hreal, ← Complex.ofReal_inv, Complex.ofReal_re]
      rw [e]
      have h3' : |actualFactor N x - 1| < ε := h3
      have hne : actualFactor N x ≠ 0 := by linarith
      have e2 : (actualFactor N x)⁻¹ - 1 = (1 - actualFactor N x) / actualFactor N x := by
        field_simp
      rw [e2, abs_div, abs_of_pos (show (0 : ℝ) < actualFactor N x by linarith), abs_sub_comm,
        div_lt_iff₀ (by linarith)]
      have := abs_nonneg (actualFactor N x - 1)
      nlinarith
  identity := by
    intro x hx
    show swapScalar N (fun j => x (Fin.castAdd 2 j))
        ((P.coordinate x).2, (P.coordinate x).1) =
      (N.amplitude (fun j => x (Fin.castAdd 2 j)))⁻¹ * Real.rpow (P.coordinate x).2 ((0 : ℚ) : ℝ) *
        (P.coordinate x).1 ^ (1 : ℤ) *
        ((N.factor.field.value (complexify ((swapFactor N).arguments
          (fun j => x (Fin.castAdd 2 j))
          ((swapProfiles N.profiles).value (fun j => x (Fin.castAdd 2 j))
            (P.coordinate x).2 (P.coordinate x).1) 0)))⁻¹).re
    rw [swapProfiles_value]
    have hreal := actual_value_real N x hx
    have hpos := actualFactor_pos N hε x hx
    have e : (N.factor.field.value (complexify ((swapFactor N).arguments
        (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
          (P.coordinate x).2) 0)))⁻¹.re = (actualFactor N x)⁻¹ := by
      have : (swapFactor N).arguments (fun j => x (Fin.castAdd 2 j))
          (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
            (P.coordinate x).2) 0 = N.factor.arguments (fun j => x (Fin.castAdd 2 j))
          (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
            (P.coordinate x).2) 0 := rfl
      rw [this, hreal, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [e]
    unfold swapScalar
    have hA := N.amplitude_nonzero x hx
    have hne : actualFactor N x ≠ 0 := by linarith
    simp only [Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one, zpow_one]
    unfold actualFactor at hne ⊢
    field_simp

/-- The exchanged chart atlas with a chosen orientation of the new clock. -/
def swapAtlas {ε : ℝ} {N : AnnulusData P ε} {hm : N.statePower = 1} {hc : N.clockPower = 0}
    {hε : ε ≤ 1 / 2} (C : LogChartAtlas P) (s : ℚ) (hs : s = 1 ∨ s = -1) :
    LogChartAtlas (swapPiece N hm hc hε) where
  sign := s
  sign_cases := hs
  paramCount := C.paramCount
  param := C.param
  count := C.count
  domain := C.domain
  domain_open := C.domain_open
  clock := fun j y => (s : ℝ) * C.state j y
  state := fun j y => (C.sign : ℝ) * C.clock j y
  clock_analytic := fun j => analyticOnNhd_const.mul (C.state_analytic j)
  state_analytic := fun j => analyticOnNhd_const.mul (C.clock_analytic j)
  identity := by
    intro V hV j z hz hd
    obtain ⟨h1, h2⟩ := C.identity V hV j z hz hd
    have hσ : (C.sign : ℝ) * C.sign = 1 := by
      rcases C.sign_cases with h | h <;> simp [h]
    refine ⟨?_, ?_⟩
    · show (s : ℝ) * C.state j _ = (s : ℝ) * Real.log
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2
      rw [h2]
    · show (C.sign : ℝ) * C.clock j _ = Real.log
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1
      rw [h1, ← mul_assoc, hσ, one_mul]
  covered := C.covered

/-- The frame of exchanged data. -/
def swapFrame (F : TerminalAnalyticFrame) : TerminalAnalyticFrame where
  clockPowers := {0}
  statePowers := {1}
  profilePowers := F.profilePowers.image Prod.swap
  profileCountBound := F.profileCountBound
  argumentCountBound := F.argumentCountBound
  analyticBound := 2
  analyticBound_positive := two_pos
  room := min (F.room / 4) (F.room / (8 * F.analyticBound))
  room_positive := by
    have := F.room_positive
    have := F.analyticBound_positive
    exact lt_min (by positivity) (by positivity)
  regularMargin := F.regularMargin
  regularMargin_positive := F.regularMargin_positive
  rateMargin := F.rateMargin
  rateMargin_positive := F.rateMargin_positive

/-- Exchanged data fit the exchanged frame. -/
theorem swapData_fits {ε : ℝ} (N : AnnulusData P ε) (hm : N.statePower = 1)
    (hc : N.clockPower = 0) (hε : ε ≤ 1 / 2) (hερ : ε < swapRadius N)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F) :
    (swapData N hm hc hε hερ).FitsFrame (swapFrame F) := by
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b, h2c⟩, -, -⟩ := hfit
  refine ⟨⟨h1a, fun j => ?_⟩, ⟨h2a, ?_, ?_⟩, Finset.mem_singleton_self _,
    Finset.mem_singleton_self _⟩
  · exact Finset.mem_image.mpr ⟨_, h1b j, rfl⟩
  · show (2 : ℝ) ≤ 2
    exact le_rfl
  · show min (F.room / 4) (F.room / (8 * F.analyticBound)) ≤ swapRadius N
    have hB := N.factor.field.bound_positive
    unfold swapRadius
    refine min_le_min (by linarith) ?_
    exact div_le_div₀ (by linarith [N.factor.radius_positive]) h2c (by positivity) (by linarith)

#print axioms swapData
#print axioms swapAtlas
#print axioms swapData_fits

end Hilbert16.TerminalAnnuli

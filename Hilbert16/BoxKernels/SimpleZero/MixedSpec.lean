import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Damped mixed specs of a linearized zero-exponent simple-root box

In the normalized damped time `t ∈ [0, 1]` of a passage of clock length `L`
in the orientation `κ = ±1`, the linearized equation is
`v_t = -W v + L κ g̃(ω, Y, v)`, `W = L B |b̄|`, and each profile decays from
one end at the rate `|r_j|`. Both rate lists contain every profile with
rate `|r_j|`, slope zero and all profiles fast; a profile carries its
amplitude on its decaying side. The field of the spec is `κ g̃` read at the
ordinary block `η`, the profile sum `E + H` and the state, with the state
centre `0`. Source: 10-terminal.tex:220–252; 08-mixed.tex:3–65.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

/-- A bounded analytic field pulled back along a complex-linear map that keeps
real points real, scaled by a real constant. -/
def fieldComap {m n : ℕ} (F : BoundedAnalyticField n)
    (T : ComplexSpace m →L[ℂ] ComplexSpace n)
    (hT : ∀ x : Space m, ∀ j, (T (complexify x) j).im = 0) (c : ℝ) :
    BoundedAnalyticField m where
  domain := T ⁻¹' F.domain
  domain_open := F.domain_open.preimage T.continuous
  value := fun w => (c : ℂ) * F.value (T w)
  analytic := fun w hw => analyticAt_const.mul ((F.analytic _ hw).comp (T.analyticAt w))
  bound := (|c| + 1) * F.bound
  bound_positive := mul_pos (by positivity) F.bound_positive
  bounded := by
    intro w hw
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := F.bounded _ hw
    have h2 : |c| ≤ |c| + 1 := by linarith
    calc |c| * ‖F.value (T w)‖ ≤ (|c| + 1) * ‖F.value (T w)‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ (|c| + 1) * F.bound := mul_le_mul_of_nonneg_left h1 (by positivity)
  real_values := by
    intro x hx
    have hreal : T (fun j => (x j : ℂ)) = complexify (fun j => (T (complexify x) j).re) := by
      funext j
      apply Complex.ext
      · rfl
      · simp only [complexify, Complex.ofReal_im]
        exact hT x j
    have hx' : (fun j => ((fun j => (T (complexify x) j).re) j : ℂ)) ∈ F.domain := by
      have : T (fun j => (x j : ℂ)) ∈ F.domain := hx
      rw [hreal] at this
      exact this
    have h := F.real_values _ hx'
    show ((c : ℂ) * F.value (T fun j => (x j : ℂ))).im = 0
    rw [hreal]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have : complexify (fun j => (T (complexify x) j).re) =
        (fun j => ((fun j => (T (complexify x) j).re) j : ℂ)) := rfl
    rw [this, h, mul_zero]

section Remix

variable (k r : ℕ)

/-- The complex-linear map `(E, H, z, η) ↦ (η, E + H, z)`. -/
def remixLin : ComplexSpace (r + r + 1 + k) →ₗ[ℂ] ComplexSpace (k + r + 1) where
  toFun w := Fin.append (Fin.append (fun l => w (Fin.natAdd (r + r + 1) l))
    (fun j => w (Fin.castAdd k (Fin.castAdd 1 (Fin.castAdd r j))) +
      w (Fin.castAdd k (Fin.castAdd 1 (Fin.natAdd r j)))))
    (fun _ : Fin 1 => w (Fin.castAdd k (Fin.natAdd (r + r) 0)))
  map_add' w w' := by
    funext i
    refine Fin.addCases (fun m => ?_) (fun m => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
      · simp
      · simp only [Fin.append_left, Fin.append_right, Pi.add_apply]; ring
    · simp
  map_smul' c w := by
    funext i
    refine Fin.addCases (fun m => ?_) (fun m => ?_) i
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
      · simp
      · simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring
    · simp

/-- The remix map as a continuous linear map. -/
def remix : ComplexSpace (r + r + 1 + k) →L[ℂ] ComplexSpace (k + r + 1) :=
  LinearMap.toContinuousLinearMap (remixLin k r)

theorem remix_apply (w : ComplexSpace (r + r + 1 + k)) :
    remix k r w = Fin.append (Fin.append (fun l => w (Fin.natAdd (r + r + 1) l))
      (fun j => w (Fin.castAdd k (Fin.castAdd 1 (Fin.castAdd r j))) +
        w (Fin.castAdd k (Fin.castAdd 1 (Fin.natAdd r j)))))
      (fun _ : Fin 1 => w (Fin.castAdd k (Fin.natAdd (r + r) 0))) := rfl

theorem remix_real (x : Space (r + r + 1 + k)) (j) : (remix k r (complexify x) j).im = 0 := by
  rw [remix_apply]
  refine Fin.addCases (fun m => ?_) (fun m => ?_) j
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp [complexify]
    · simp [complexify]
  · simp [complexify]

/-- The remix of a mixed field argument. -/
theorem remix_append (E H : ComplexSpace r) (z : ℂ) (η : ComplexSpace k) :
    remix k r (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) =
      Fin.append (Fin.append η (E + H)) (fun _ : Fin 1 => z) := by
  rw [remix_apply]
  funext i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp only [Fin.append_left, Fin.append_right]
    · simp only [Fin.append_left, Fin.append_right, Pi.add_apply]
  · simp only [Fin.append_left, Fin.append_right]

end Remix

section Spec

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

theorem simple_profileRate_ne (j : Fin N.profiles.count) : (N.profiles.clockPower j : ℝ) ≠ 0 := by
  rcases N.profiles.nonconstant j with h | h
  · exact_mod_cast h
  · exact absurd (N.pure_time j) h

variable (N) in
/-- The profile rates of a box: `|r_j|`, slope zero, all fast. -/
abbrev boxRates : MixedRateList where
  count := N.profiles.count
  intercept := fun j => |N.profiles.clockPower j|
  slope := fun _ => 0
  fast := Finset.univ

variable (N) in
/-- A common positive lower bound of the profile rates. -/
def rateLower : ℝ := 1 / (1 + ∑ j, 1 / |(N.profiles.clockPower j : ℝ)|)

theorem rateLower_pos : 0 < rateLower N := by
  unfold rateLower
  have : 0 ≤ ∑ j, 1 / |(N.profiles.clockPower j : ℝ)| :=
    Finset.sum_nonneg fun j _ => by positivity
  positivity

theorem rateLower_le (j : Fin N.profiles.count) :
    rateLower N ≤ |(N.profiles.clockPower j : ℝ)| := by
  have hr : 0 < |(N.profiles.clockPower j : ℝ)| := abs_pos.mpr (simple_profileRate_ne j)
  unfold rateLower
  have hs : 1 / |(N.profiles.clockPower j : ℝ)| ≤ ∑ i, 1 / |(N.profiles.clockPower i : ℝ)| :=
    Finset.single_le_sum (f := fun i => 1 / |(N.profiles.clockPower i : ℝ)|)
      (fun i _ => by positivity) (Finset.mem_univ j)
  rw [div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ |(N.profiles.clockPower j : ℝ)| * (1 / |(N.profiles.clockPower j : ℝ)|) := by
    rw [mul_one_div_cancel hr.ne']
  nlinarith

theorem boxRates_rate (c : ℝ) (j : Fin N.profiles.count) :
    (boxRates N).rate c j = |(N.profiles.clockPower j : ℝ)| := by
  simp [MixedRateList.rate, boxRates, Rat.cast_abs]

/-- Remixed arguments near a realized ordinary block lie in the remainder room. -/
theorem remixed_mem (Fm : SimpleZeroForm N) (ω0 : Space N.factor.ordinaryCount) (x : Space (a + 2))
    (hx : x ∈ Fm.supp)
    (hxω : ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 4)
    (E H : ComplexSpace N.profiles.count) (z : ℂ) (η : ComplexSpace N.factor.ordinaryCount)
    (hE : ‖E‖ < Fm.radius / 4) (hH : ‖H‖ < Fm.radius / 4) (hz : ‖z‖ < Fm.radius / 2)
    (hη : ‖η - complexify ω0‖ < Fm.radius / 2) :
    (Fin.append (Fin.append η (E + H)) (fun _ : Fin 1 => z) :
      ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1)) ∈ Fm.rem.domain := by
  apply Fm.rem_room x hx
  · have e : argOrdC (Fin.append (Fin.append η (E + H)) (fun _ : Fin 1 => z) :
        ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1)) = η := by
      funext l; simp [argOrdC]
    rw [e]
    have h2 : ‖complexify ω0 - complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))‖ <
        Fm.radius / 4 := by
      have : complexify ω0 - complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i))) =
          complexify (ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))) := by
        funext l; simp [complexify]
      rw [this]
      rw [Hilbert16.TerminalAnnuli.norm_complexify]; exact hxω
    calc ‖η - complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))‖
        ≤ ‖η - complexify ω0‖ +
          ‖complexify ω0 - complexify (N.factor.ordinary (fun i => x (Fin.castAdd 2 i)))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < Fm.radius / 2 + Fm.radius / 4 := add_lt_add hη h2
      _ < Fm.radius := by linarith [Fm.radius_positive]
  · have e : argProfC (Fin.append (Fin.append η (E + H)) (fun _ : Fin 1 => z) :
        ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1)) = E + H := by
      funext j; simp [argProfC]
    rw [e]
    calc ‖E + H‖ ≤ ‖E‖ + ‖H‖ := norm_add_le _ _
      _ < Fm.radius / 4 + Fm.radius / 4 := add_lt_add hE hH
      _ < Fm.radius := by linarith [Fm.radius_positive]
  · have e : (Fin.append (Fin.append η (E + H)) (fun _ : Fin 1 => z) :
        ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1)) (Fin.last _) = z := by
      have hl : (Fin.last (N.factor.ordinaryCount + N.profiles.count) :
          Fin (N.factor.ordinaryCount + N.profiles.count + 1)) =
          Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1) := rfl
      rw [hl, Fin.append_right]
    rw [e]
    linarith [Fm.radius_positive]

/-- The damped mixed spec of orientation `κ` centred at the ordinary block
`ω0`, within a quarter room of a realized ordinary block. -/
abbrev simpleZeroSpec (Fm : SimpleZeroForm N) (κ : ℝ)
    (ω0 : Space N.factor.ordinaryCount)
    (hω0 : ∃ x ∈ Fm.supp,
      ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 4) : MixedSpec where
  damped := true
  left := boxRates N
  right := boxRates N
  ordinaryDimension := N.factor.ordinaryCount
  field := fieldComap Fm.rem (remix N.factor.ordinaryCount N.profiles.count)
    (remix_real N.factor.ordinaryCount N.profiles.count) κ
  slopeLimit := 0
  slopeLimit_nonnegative := le_rfl
  fastLower := rateLower N
  fastLower_positive := rateLower_pos
  damped_rates := fun _ =>
    ⟨fun j => ⟨rfl, by
        show (0 : ℚ) < |N.profiles.clockPower j|
        exact abs_pos.mpr (fun h => simple_profileRate_ne j (by rw [h]; simp)), Finset.mem_univ _⟩,
     fun j => ⟨rfl, by
        show (0 : ℚ) < |N.profiles.clockPower j|
        exact abs_pos.mpr (fun h => simple_profileRate_ne j (by rw [h]; simp)), Finset.mem_univ _⟩⟩
  positive_limit_rates := fun h => absurd h (by decide)
  zero_limit_rates := fun h => absurd h (by decide)
  fast_rates := ⟨fun j _ => by
      simp only [MixedRateList.rate, boxRates, Rat.cast_abs, Rat.cast_zero, zero_mul, add_zero]
      exact rateLower_le j,
    fun j _ => by
      simp only [MixedRateList.rate, boxRates, Rat.cast_abs, Rat.cast_zero, zero_mul, add_zero]
      exact rateLower_le j⟩
  stateCenter := 0
  damped_center := fun _ => rfl
  stateRadius := Fm.radius / 2
  stateRadius_positive := by linarith [Fm.radius_positive]
  parameterCenter := ω0
  parameterRadius := Fm.radius / 2
  parameterRadius_positive := by linarith [Fm.radius_positive]
  profileRadius := Fm.radius / 4
  profileRadius_positive := by linarith [Fm.radius_positive]
  larger_room := by
    intro E H z η hE hH hz hη
    obtain ⟨x, hx, hxω⟩ := hω0
    show remix _ _ (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) ∈
      Fm.rem.domain
    rw [remix_append]
    have hz' : ‖z‖ < Fm.radius / 2 := by simpa using hz
    exact remixed_mem Fm ω0 x hx hxω E H z η hE hH hz' hη
  fast_vanishing := by
    intro E H z η hE hH hz hη hEf hHf
    have hE0 : E = 0 := funext fun j => hEf j (Finset.mem_univ _)
    have hH0 : H = 0 := funext fun j => hHf j (Finset.mem_univ _)
    obtain ⟨x, hx, hxω⟩ := hω0
    show (κ : ℂ) * Fm.rem.value
      (remix _ _ (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η)) = 0
    rw [remix_append]
    have hz' : ‖z‖ < Fm.radius / 2 := by simpa using hz
    have hmem := remixed_mem Fm ω0 x hx hxω E H z η hE hH hz' hη
    have hzero : argProfC (Fin.append (Fin.append η (E + H)) (fun _ : Fin 1 => z) :
        ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1)) = 0 := by
      funext j; simp [argProfC, hE0, hH0]
    rw [Fm.rem_zero _ hmem hzero, mul_zero]

end Spec

end Hilbert16.BoxKernels

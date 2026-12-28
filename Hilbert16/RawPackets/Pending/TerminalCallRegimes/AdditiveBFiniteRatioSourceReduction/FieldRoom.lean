import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldReal
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.HolomorphicField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LocalProfiles
import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionTime
import Hilbert16.TerminalModels.HolomorphicStableRoom
/-! # A fixed complex room for local additive fields

Compactness of the normalized real time interval gives room for independent
perturbations of every layer, ordinary argument and state. The slow profiles
are bounded using the endpoint selected by each exponent sign.
Source: 10-terminal.tex:530–555,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable (S : AdditiveBSpec)

private theorem norm_complexify {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro i
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro i
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using
      norm_le_pi_norm (complexify x) i

/-- The zero-layer ordinary baseline retains both independent local controls. -/
def center (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (δ M : ℝ) :
    Space (ordinaryCount S) :=
  Fin.append (Fin.append 0 0) (Fin.append (Fin.append χ η) ![δ, M])

theorem baseline_eq (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (δ M t : ℝ) :
    complexSlowArgument (complexify (center S χ η δ M)) (t : ℂ) 0 =
      complexify (pack S t 0 0 0 χ η δ M) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j <;> simp [complexSlowArgument, complexify, pack] <;> rfl
  · simp only [complexSlowArgument, complexify, pack, Fin.append_right]
    rfl

theorem baseline_control (χ : Space S.slow.count) (η : Space S.ordinaryDimension)
    (δ M t : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (ht : t ∈ Icc (0 : ℝ) 1) :
    complexify (pack S t 0 0 0 χ η δ M) ∈ controlDomain S := by
  have heq : timeArgument S (complexify (pack S t 0 0 0 χ η δ M)) =
      actionComplexify ((δ, M), t) := by
    rw [timeArgument_real]
    simp [realTimeArgument]
  change timeArgument S _ ∈ profileDomain
  rw [heq]
  refine ⟨(complexActionTimeDomain_real_iff _).mpr ⟨hδ, ?_⟩, ?_⟩
  · change 3 / 4 < 1 + M * t
    nlinarith only [mul_nonneg hM ht.1]
  · have hfinal : finalArgument (actionComplexify ((δ, M), t)) =
        actionComplexify ((δ, M), (1 : ℝ)) := by simp [finalArgument, actionComplexify]
    change finalArgument (actionComplexify ((δ, M), t)) ∈ complexActionTimeDomain
    rw [hfinal]
    exact (complexActionTimeDomain_real_iff _).mpr ⟨hδ, by change 3 / 4 < 1 + M * 1; linarith⟩

theorem baseline_slow_norm (χ : Space S.slow.count) (η : Space S.ordinaryDimension)
    (δ M t : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖realSlowProfile S (pack S t 0 0 0 χ η δ M)‖ ≤ ‖χ‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg χ)).mpr
  intro i
  have hp := signed_slow_power_le_one δ M t (S.slow.exponent i : ℝ) hδ hM ht
  simp only [Rat.cast_lt_zero] at hp
  simp only [realSlowProfile, realTimeArgument, control_pack, time_pack, slow_pack,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp.1]
  exact (mul_le_of_le_one_right (abs_nonneg (χ i)) hp.2).trans (norm_le_pi_norm χ i)

/-- Every real time on the zero-layer baseline lies strictly in the same
original field box, including the physical final endpoint. -/
theorem baseline_mem (reference : ℝ) (χ : Space S.slow.count) (η : Space S.ordinaryDimension)
    (δ M : ℝ) (hreference : |reference - S.stateCenter| < S.stateRadius)
    (hχ : ‖χ‖ < S.profileRadius) (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    complexSlowArgument (complexify (center S χ η δ M)) (t : ℂ) 0 ∈ fieldDomain S reference := by
  rw [baseline_eq S χ η δ M t]
  let x := pack S t 0 0 0 χ η δ M
  have hc : complexify x ∈ controlDomain S := baseline_control S χ η δ M t hδ hM ht
  have hl : left S (complexify x) = 0 := by ext i; simp [x, left, complexify, pack]
  have hr : right S (complexify x) = 0 := by ext i; simp [x, right, complexify, pack]
  have hd : complexify x ∈ sourceDomain S reference := by
    refine ⟨hc, ?_⟩
    change ‖slowProfile S (complexify x)‖ < S.profileRadius ∧
      ‖leftProfile S (complexify x)‖ < S.profileRadius ∧
      ‖rightProfile S (complexify x)‖ < S.profileRadius ∧
      ‖(reference : ℂ) + state S (complexify x) - (S.stateCenter : ℂ)‖ < S.stateRadius ∧
      ‖ordinary S (complexify x) - complexify S.parameterCenter‖ < S.parameterRadius
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [slowProfile_real S x hc, norm_complexify]
      exact (baseline_slow_norm S χ η δ M t hδ hM ht).trans_lt hχ
    · rw [leftProfile_zero S hl, norm_zero]
      exact S.profileRadius_positive
    · rw [rightProfile_zero S hr, norm_zero]
      exact S.profileRadius_positive
    · simpa [profileTuple, state, x, complexify, pack, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs] using hreference
    · have heq : ordinary S (complexify x) - complexify S.parameterCenter =
          complexify (η - S.parameterCenter) := by
        ext i
        simp [ordinary, x, complexify, pack, Complex.ofReal_sub]
      rw [heq, norm_complexify]
      exact hη
  refine ⟨hd, ?_⟩
  change dist (rawValue S reference (complexify x)) 0 < 1
  rw [rawValue_zero S reference hd hl hr, dist_self]
  exact zero_lt_one

/-- A single positive complex product room contains independent perturbations
of the whole compact baseline. Its radius is chosen for this field and finite
local ratio, before any derivative or packet request. -/
theorem field_room (reference : ℝ) (χ : Space S.slow.count) (η : Space S.ordinaryDimension)
    (δ M : ℝ) (hreference : |reference - S.stateCenter| < S.stateRadius)
    (hχ : ‖χ‖ < S.profileRadius) (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (t v : ℂ) (α : ComplexSpace (ordinaryCount S)),
      (∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < ρ) → ‖v‖ < ρ →
      ‖α - complexify (center S χ η δ M)‖ < ρ →
        complexSlowArgument α t v ∈ (field S reference).domain := by
  obtain ⟨b, ρ, _, hsub, hρ, hroom⟩ := holomorphic_stable_room
    (center S χ η δ M) (fieldDomain S reference) (fieldDomain_open S reference)
    (field S reference).value (field S reference).analytic (field S reference).real_values
    (baseline_mem S reference χ η δ M hreference hχ hη hδ hM)
  exact ⟨ρ, hρ, fun t v α ht hv hα => hsub (hroom t v α ht hv hα)⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization

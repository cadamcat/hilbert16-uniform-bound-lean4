import Mathlib.Analysis.Real.Pi.Bounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolationFamily
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationFamily
import Hilbert16.ImplicitRoots.InterpolationScheme
/-! # Actual ordinary interpolants through arbitrary real anchors -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A fixed strip and three-jet request leave a first-order numerical
amplitude for prescribing a real anchor value. Source: 04-calculus.tex:704–786. -/
def realAnchorInterpolationRequest {n : ℕ} (room : OrdinaryRoom n (0 : Space n))
    (N : ℕ) (backstep : ℝ) (hback : 0 ≤ backstep) : OrdinaryInterpolationRequest n 0 where
  room := room
  lowerOrder := 0
  matchOrder := 2
  errorOrder := 3
  derivativeOrder := N
  error_margin := by norm_num
  matched_remainder := by norm_num
  width := 1
  width_positive := zero_lt_one
  backstep := backstep
  backstep_nonnegative := hback
  targetError := 0
  targetError_nonnegative := le_rfl

/-- Constant prescribed real jets also prescribe the same value at one
nearby complex point. The interpolant itself still returns to zero. -/
def realAnchorInterpolationDatum {n : ℕ} {room : OrdinaryRoom n (0 : Space n)}
    {N : ℕ} {backstep : ℝ} {hback : 0 ≤ backstep}
    (anchor height : ℝ) (hne : height ≠ 0) (x : Space n)
    (hx : (fun j => (x j : ℂ)) ∈ room.smaller) :
    OrdinaryInterpolationDatum (realAnchorInterpolationRequest room N backstep hback) where
  anchor := anchor
  height := height
  height_ne := hne
  jet := fun a => if a = 0 then x else 0
  value_room := hx
  target := fun j => (x j : ℂ)
  target_error := by
    simp [realAnchorInterpolationRequest, Finset.sum_range_succ]

@[simp] theorem realAnchorInterpolationDatum_amplitude {n : ℕ}
    {room : OrdinaryRoom n (0 : Space n)} {N : ℕ} {backstep : ℝ} {hback : 0 ≤ backstep}
    (anchor height : ℝ) (hne : height ≠ 0) (x : Space n)
    (hx : (fun j => (x j : ℂ)) ∈ room.smaller) (c : ℝ) :
    interpolationAmplitude (realAnchorInterpolationDatum (N := N) (hback := hback)
      anchor height hne x hx) c = c * ‖x‖ + |height| := by
  simp [interpolationAmplitude, interpolationJetSize, realAnchorInterpolationDatum,
    realAnchorInterpolationRequest, Finset.sum_range_succ]

/-- One fixed scale is chosen before the anchor family. Both broad-bump
scale and auxiliary height decrease with the actual anchor parameter. -/
def realAnchorInterpolationFamilyInput {n : ℕ}
    {room : OrdinaryRoom n (0 : Space n)} {N : ℕ} {backstep : ℝ} {hback : 0 ≤ backstep}
    (S : OrdinaryInterpolationScheme (realAnchorInterpolationRequest room N backstep hback))
    {ι : Type} (anchor : ι → ℝ) (x : ι → Space n)
    (hx : ∀ i, (fun j => (x i j : ℂ)) ∈ room.smaller) (hunit : ∀ i, ‖x i‖ ≤ 1) :
    OrdinaryInterpolationFamilyInput S ι := by
  let δ := min S.scale (S.radius / 8)
  have hδ : 0 < δ := lt_min S.scale_positive (div_pos S.radius_positive (by norm_num))
  have hδscale : δ ≤ S.scale := min_le_left _ _
  have hδradius : δ ≤ S.radius / 8 := min_le_right _ _
  let ρ : ℝ → ℝ := fun u => δ / (1 + |u|)
  have hρ : ∀ u, 0 < ρ u := fun u => div_pos hδ (by positivity)
  have hρδ : ∀ u, ρ u ≤ δ := by
    intro u
    apply (div_le_iff₀ (by positivity : 0 < 1 + |u|)).mpr
    nlinarith [abs_nonneg u]
  have hρradius : ∀ u, |ρ u| < S.radius := by
    intro u
    rw [abs_of_pos (hρ u)]
    exact lt_of_le_of_lt (hρδ u) (by linarith [S.radius_positive])
  let datum : ι → OrdinaryInterpolationDatum
      (realAnchorInterpolationRequest room N backstep hback) := fun i =>
    realAnchorInterpolationDatum (anchor i) (ρ (anchor i)) (hρ _).ne' (x i) (hx i)
  have hamp : ∀ i, interpolationAmplitude (datum i) (ρ (anchor i)) ≤ 2 * ρ (anchor i) := by
    intro i
    rw [show interpolationAmplitude (datum i) (ρ (anchor i)) =
      ρ (anchor i) * ‖x i‖ + |ρ (anchor i)| from
        realAnchorInterpolationDatum_amplitude _ _ _ _ _ _]
    rw [abs_of_pos (hρ _)]
    nlinarith [mul_le_mul_of_nonneg_left (hunit i) (hρ (anchor i)).le]
  let μ : VanishingModulus :=
    { value := fun u => 2 * δ / (1 + |u|)
      nonnegative := fun u => by positivity
      tends_zero := by
        have hden : Tendsto (fun u : ℝ => 1 + |u|) atTop atTop :=
          tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop
        simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using
          hden.inv_tendsto_atTop.const_mul (2 * δ) }
  exact
    { datum := datum
      bumpScale := fun i => ρ (anchor i)
      bump_positive := fun _ => hρ _
      bump_le := fun _ => (hρδ _).trans hδscale
      height_small := fun i => hρradius (anchor i)
      amplitude_small := fun i => lt_of_le_of_lt (hamp i) (by
        have := hρδ (anchor i)
        linarith [S.radius_positive])
      small := μ
      amplitude_bound := fun i => by
        change interpolationAmplitude (datum i) (ρ (anchor i)) ≤ 2 * δ / (1 + |anchor i|)
        convert hamp i using 1 <;> dsimp [ρ] <;> ring }

/-- The original anchor label survives the actual family construction. -/
@[simp] theorem realAnchorInterpolationFamilyInput_anchor {n : ℕ}
    {room : OrdinaryRoom n (0 : Space n)} {N : ℕ} {backstep : ℝ} {hback : 0 ≤ backstep}
    (S : OrdinaryInterpolationScheme (realAnchorInterpolationRequest room N backstep hback))
    {ι : Type} (anchor : ι → ℝ) (x : ι → Space n)
    (hx : ∀ i, (fun j => (x i j : ℂ)) ∈ room.smaller) (hunit : ∀ i, ‖x i‖ ≤ 1) (i : ι) :
    ((realAnchorInterpolationFamilyInput S anchor x hx hunit).datum i).anchor = anchor i := rfl

/-- Actual fixed-formula interpolants and their common controls are chosen
for every real anchor family. No trial germ, root or packet data is assumed.
The fixed strip also bounds the scheme scale by one.
Source: 04-calculus.tex:704–786. -/
theorem real_anchor_interpolation {n : ℕ} (room : OrdinaryRoom n (0 : Space n))
    (N : ℕ) (backstep : ℝ) (hback : 0 ≤ backstep) :
    ∃ S : OrdinaryInterpolationScheme (realAnchorInterpolationRequest room N backstep hback),
      S.scale ≤ 1 ∧ ∀ (ι : Type) (anchor : ι → ℝ) (x : ι → Space n)
        (hx : ∀ i, (fun j => (x i j : ℂ)) ∈ room.smaller) (hunit : ∀ i, ‖x i‖ ≤ 1),
        Nonempty (ControlledOrdinaryInterpolants
          (realAnchorInterpolationFamilyInput S anchor x hx hunit)) := by
  obtain ⟨S⟩ := Packages.ordinary_fixed_jet_interpolation_proof
    (realAnchorInterpolationRequest room N backstep hback)
  refine ⟨S, ?_, fun _ anchor x hx hunit =>
    Packages.ordinary_interpolation_controlled_family_proof
      S (realAnchorInterpolationFamilyInput S anchor x hx hunit)⟩
  have hp := S.pole_margin
  change 2 * S.scale * 1 < Real.pi / 4 at hp
  linarith [Real.pi_lt_four]

#print axioms realAnchorInterpolationFamilyInput
#print axioms real_anchor_interpolation

end Hilbert16.Blueprint

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Challenge
import Hilbert16.Rotation.Basic
/-!
# Positive parameter variation for a rotated planar field

The determinant of the tangent and parameter variation satisfies a scalar linear equation with
positive source. A return-time correction leaves this determinant unchanged.
-/

noncomputable section

namespace Hilbert16.Rotation

open Set

/-- The sum of the two determinant variations is the trace times the determinant. -/
theorem determinant_linear_variation (A : Plane →L[ℝ] Plane) (v u : Plane) :
    determinant (A v) u + determinant v (A u) =
      ((A (1, 0)).1 + (A (0, 1)).2) * determinant v u := by
  have hlinear (x : Plane) : A x = x.1 • A (1, 0) + x.2 • A (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [hlinear v, hlinear u]
  simp [determinant]
  ring

/-- Differentiation of the oriented area of two varying planar vectors. -/
theorem hasDerivAt_determinant {v u : ℝ → Plane} {v' u' : Plane} {t : ℝ}
    (hv : HasDerivAt v v' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => determinant (v s) (u s))
      (determinant v' (u t) + determinant (v t) u') t := by
  have hv₁ : HasDerivAt (fun s => (v s).1) v'.1 t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := v t)).comp_hasDerivAt t hv
  have hv₂ : HasDerivAt (fun s => (v s).2) v'.2 t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := v t)).comp_hasDerivAt t hv
  have hu₁ : HasDerivAt (fun s => (u s).1) u'.1 t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := u t)).comp_hasDerivAt t hu
  have hu₂ : HasDerivAt (fun s => (u s).2) u'.2 t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := u t)).comp_hasDerivAt t hu
  convert (hv₁.mul hu₂).sub (hv₂.mul hu₁) using 1 <;>
    first | rfl | (dsimp [determinant]; ring)

/-- The constant-rotation variational system gives a strictly positive source term in the
scalar determinant equation. -/
theorem hasDerivAt_rotation_determinant {v u : ℝ → Plane} {A : Plane →L[ℝ] Plane} {t : ℝ}
    (hv : HasDerivAt v (A (v t)) t)
    (hu : HasDerivAt u (A (u t) + quarterTurn (v t)) t) :
    HasDerivAt (fun s => determinant (v s) (u s))
      (((A (1, 0)).1 + (A (0, 1)).2) * determinant (v t) (u t) +
        ((v t).1 ^ 2 + (v t).2 ^ 2)) t := by
  have hlinear := determinant_linear_variation A (v t) (u t)
  convert hasDerivAt_determinant hv hu using 1
  simp [determinant, quarterTurn] at hlinear ⊢
  nlinarith only [hlinear]

/-- A scalar linear equation with positive source and zero initial value has positive value at
positive time. A differentiable primitive of its linear coefficient supplies an integrating
factor. -/
theorem linear_variation_pos {a b w primitive : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hw0 : w 0 = 0)
    (hprimitive : ∀ t ∈ Icc 0 T, HasDerivAt primitive (a t) t)
    (hw : ∀ t ∈ Icc 0 T, HasDerivAt w (a t * w t + b t) t)
    (hb : ∀ t ∈ Icc 0 T, 0 < b t) : 0 < w T := by
  let f : ℝ → ℝ := fun t => Real.exp (-primitive t) * w t
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt f (Real.exp (-primitive t) * b t) t := by
    convert ((hprimitive t ht).neg.exp).mul (hw t ht) using 1
    dsimp [f]
    ring
  have hfcont : ContinuousOn f (Icc 0 T) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hfmono : StrictMonoOn f (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) T) hfcont
    intro t ht
    have ht' : t ∈ Icc 0 T := interior_subset ht
    rw [(hf t ht').deriv]
    exact mul_pos (Real.exp_pos _) (hb t ht')
  have hpos : f 0 < f T := hfmono ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
  dsimp [f] at hpos
  rw [hw0, mul_zero] at hpos
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos

/-- The parameter variation produced by constant rotation has positive oriented area relative
to the tangent at every positive return time. -/
theorem rotation_variational_determinant_pos {v u : ℝ → Plane}
    {A : ℝ → Plane →L[ℝ] Plane} {primitive : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hu0 : u 0 = 0)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (A t (v t)) t)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A t (u t) + quarterTurn (v t)) t)
    (hprimitive : ∀ t ∈ Icc 0 T,
      HasDerivAt primitive ((A t (1, 0)).1 + (A t (0, 1)).2) t)
    (hvne : ∀ t ∈ Icc 0 T, v t ≠ 0) :
    0 < determinant (v T) (u T) := by
  apply linear_variation_pos (w := fun t => determinant (v t) (u t))
    (b := fun t => (v t).1 ^ 2 + (v t).2 ^ 2)
    hT (by simp [hu0, determinant]) hprimitive
    (fun t ht => hasDerivAt_rotation_determinant (hv t ht) (hu t ht))
  intro t ht
  simpa [determinant_quarterTurn] using determinant_quarterTurn_pos (hvne t ht)

/-- A tangent correction does not change the oriented area. -/
theorem determinant_return_time_correction (v u : Plane) (τ : ℝ) :
    determinant v (u + τ • v) = determinant v u := by
  simp [determinant]
  ring

/-- A nonzero determinant forces a nonzero section-coordinate variation after the return-time
correction. -/
theorem return_coordinate_variation_ne_zero {v u e : Plane} {τ c : ℝ}
    (hdet : determinant v u ≠ 0) (hcorrection : c • e = u + τ • v) : c ≠ 0 := by
  have h : determinant v (c • e) = determinant v u := by
    rw [hcorrection, determinant_return_time_correction]
  intro hc
  apply hdet
  simpa [hc, determinant] using h.symm

end Hilbert16.Rotation

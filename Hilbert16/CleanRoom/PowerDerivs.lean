import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PowerBalls
/-! # Directional derivatives on power balls -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N : ℕ}

/-- The `n`-th derivative of a directional derivative is controlled by
the `(n+1)`-st derivative. -/
theorem norm_iteratedFDeriv_dir_le {u : Space N → ℝ} {x : Space N} {n : ℕ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) u x) (v : Space N) :
    ‖iteratedFDeriv ℝ n (fun z => fderiv ℝ u z v) x‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) u x‖ := by
  have hd : ContDiffAt ℝ n (fderiv ℝ u) x := hu.fderiv_right (by exact_mod_cast le_rfl)
  let Lv : (Space N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have eq : (fun z => fderiv ℝ u z v) = Lv ∘ fderiv ℝ u := rfl
  have bound : ‖Lv‖ ≤ ‖v‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L => by
      change ‖L v‖ ≤ ‖v‖ * ‖L‖
      rw [mul_comm]
      exact L.le_opNorm v
  rw [eq, Lv.iteratedFDeriv_comp_left hd le_rfl, ← norm_iteratedFDeriv_fderiv]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg _))

variable {a : ℕ → Space N} {ρ : ℕ → ℝ} {power order : ℕ}

/-- A comparison through one more order compares the directional
derivatives. Source: `05-elimination.tex:264–281,319–332`. -/
theorem NearOn.deriv {f g : ℕ → Space N → ℝ} {A : ℕ}
    (h : NearOn a ρ power (order + 1) A f g) (v : Space N)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    NearOn a ρ power order A (fun i z => fderiv ℝ (f i) z v) (fun i z => fderiv ℝ (g i) z v) := by
  obtain ⟨c, K, hc, hK, ev⟩ := h
  refine ⟨c, K * (‖v‖ + 1), hc, by positivity, ?_⟩
  filter_upwards [ev, nonneg] with i hi hρ x hx
  obtain ⟨sf, sg, d⟩ := hi x hx
  have df : ContDiffAt ℝ order (fun z => fderiv ℝ (f i) z v) x :=
    (sf.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const
  have dg : ContDiffAt ℝ order (fun z => fderiv ℝ (g i) z v) x :=
    (sg.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const
  refine ⟨df, dg, fun j hj => ?_⟩
  have near : (fun z => fderiv ℝ (f i) z v - fderiv ℝ (g i) z v) =ᶠ[𝓝 x]
      (fun z => fderiv ℝ (fun w => f i w - g i w) z v) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    obtain ⟨sfz, sgz, -⟩ := hi z hz
    have e : (fun w => f i w - g i w) = f i - g i := rfl
    rw [e, fderiv_sub (sfz.differentiableAt (by simp)) (sgz.differentiableAt (by simp))]
    rfl
  rw [(near.iteratedFDeriv ℝ j).self_of_nhds]
  have smooth : ContDiffAt ℝ (j + 1 : ℕ) (fun w => f i w - g i w) x :=
    (sf.sub sg).of_le (by exact_mod_cast Nat.succ_le_succ hj)
  have pA : 0 ≤ ρ i ^ A := pow_nonneg hρ A
  calc _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) (fun w => f i w - g i w) x‖ :=
        norm_iteratedFDeriv_dir_le smooth v
    _ ≤ ‖v‖ * (K * ρ i ^ A) := mul_le_mul_of_nonneg_left (d (j + 1) (by omega)) (norm_nonneg v)
    _ ≤ (‖v‖ + 1) * (K * ρ i ^ A) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hK.le pA)
    _ = K * (‖v‖ + 1) * ρ i ^ A := by ring

/-- Growth through one more order bounds the directional derivatives. -/
theorem GrowOn.deriv {f : ℕ → Space N → ℝ} {B : ℕ}
    (h : GrowOn a ρ power (order + 1) B f) (v : Space N)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    GrowOn a ρ power order B (fun i z => fderiv ℝ (f i) z v) := by
  obtain ⟨c, G, hc, hG, ev⟩ := h
  refine ⟨c, G * (‖v‖ + 1), hc, by positivity, ?_⟩
  filter_upwards [ev, nonneg] with i hi hρ x hx
  obtain ⟨sf, d⟩ := hi x hx
  refine ⟨(sf.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const, fun j hj => ?_⟩
  have smooth : ContDiffAt ℝ (j + 1 : ℕ) (f i) x := sf.of_le (by exact_mod_cast Nat.succ_le_succ hj)
  have pB : 0 ≤ ρ i ^ B := pow_nonneg hρ B
  calc ‖iteratedFDeriv ℝ j (fun z => fderiv ℝ (f i) z v) x‖ * ρ i ^ B
      ≤ ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) (f i) x‖ * ρ i ^ B :=
        mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_dir_le smooth v) pB
    _ = ‖v‖ * (‖iteratedFDeriv ℝ (j + 1) (f i) x‖ * ρ i ^ B) := by ring
    _ ≤ ‖v‖ * G := mul_le_mul_of_nonneg_left (d (j + 1) (by omega)) (norm_nonneg v)
    _ ≤ G * (‖v‖ + 1) := by nlinarith [norm_nonneg v]

/-- Families agreeing on the power balls are compared at every accuracy. -/
theorem NearOn.of_eqOn {f g : ℕ → Space N → ℝ} {A : ℕ}
    (smooth : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (a i) (c * ρ i ^ power),
      ContDiffAt ℝ order (f i) x ∧ f i x = g i x)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    NearOn a ρ power order A f g := by
  obtain ⟨c, hc, ev⟩ := smooth
  refine ⟨c, 1, hc, one_pos, ?_⟩
  filter_upwards [ev, nonneg] with i hi hρ x hx
  have near : (fun z => f i z - g i z) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    rw [(hi z hz).2, sub_self]
  have sg : ContDiffAt ℝ order (g i) x := by
    have e : f i =ᶠ[𝓝 x] g i := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      exact (hi z hz).2
    exact (hi x hx).1.congr_of_eventuallyEq e.symm
  refine ⟨(hi x hx).1, sg, fun j _ => ?_⟩
  rw [(near.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
  exact mul_nonneg zero_le_one (pow_nonneg hρ A)

#print axioms norm_iteratedFDeriv_dir_le
#print axioms NearOn.deriv
#print axioms GrowOn.deriv
#print axioms NearOn.of_eqOn

end Hilbert16.CleanRoom

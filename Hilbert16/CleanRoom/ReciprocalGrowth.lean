import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
/-! # The finite loss for the reciprocal of a moderate divisor

The lower bound is imposed only on the cut balls. The derivatives
at their points are taken in every independent direction.
Source: `05-elimination.tex:264–281,283–317`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology Nat ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N order power B : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {slice : ℕ → Set (Space N)}
  {f : ℕ → Space N → ℝ}

def LowerIn (a : ℕ → Space N) (ρ : ℕ → ℝ) (power : ℕ) (slice : ℕ → Set (Space N))
    (B : ℕ) (f : ℕ → Space N → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i, ρ i ^ B ≤ |f i x|

theorem inv_jet_bound {x r : ℝ} (pos : 0 < r) (unit : r ≤ 1) (low : r ^ B ≤ |x|)
    {l : ℕ} (le : l ≤ order) :
    ‖iteratedFDeriv ℝ l (Inv.inv : ℝ → ℝ) x‖ ≤ (order ! : ℝ) / r ^ (B * (order + 1)) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv]
  rw [show (-1 - l : ℤ) = -↑(l + 1 : ℕ) by omega, zpow_neg, zpow_natCast,
    norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast,
    norm_inv, norm_pow, Real.norm_eq_abs, ← div_eq_mul_inv, pow_mul]
  have px := (pow_pos pos B).trans_le low
  have main := (pow_le_pow_of_le_one (pow_nonneg pos.le B) (pow_le_one₀ pos.le unit)
    (Nat.succ_le_succ le)).trans (pow_le_pow_left₀ (pow_nonneg pos.le B) low _)
  exact div_le_div₀ (by positivity) (by exact_mod_cast Nat.factorial_le le) (by positivity) main

theorem inv_composite_bound {g : Space N → ℝ} {x : Space N} {C D : ℝ}
    (hg : ContDiffAt ℝ order g x) (nz : g x ≠ 0)
    (outer : ∀ l ≤ order, ‖iteratedFDeriv ℝ l (Inv.inv : ℝ → ℝ) (g x)‖ ≤ C)
    (inner : ∀ l, 1 ≤ l → l ≤ order → ‖iteratedFDeriv ℝ l g x‖ ≤ D ^ l) :
    ‖iteratedFDeriv ℝ order (fun y => (g y)⁻¹) x‖ ≤ order ! * C * D ^ order := by
  have hinv : ContDiffAt ℝ order (Inv.inv : ℝ → ℝ) (g x) := contDiffAt_id.inv nz
  obtain ⟨t, ht, opt, memt⟩ := _root_.mem_nhds_iff.1 (hinv.eventually (natCast_ne_infty order))
  have around : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ order g y ∧ g y ∈ t :=
    (hg.eventually (natCast_ne_infty order)).and (hg.continuousAt.eventually_mem (opt.mem_nhds memt))
  obtain ⟨s, hs, ops, mems⟩ := _root_.mem_nhds_iff.1 around
  have ho : ContDiffOn ℝ order (Inv.inv : ℝ → ℝ) t := fun y hy =>
    (show ContDiffAt ℝ order (Inv.inv : ℝ → ℝ) y from ht hy).contDiffWithinAt
  have hi : ContDiffOn ℝ order g s := fun y hy => (hs hy).1.contDiffWithinAt
  have cmp := norm_iteratedFDerivWithin_comp_le (g := Inv.inv) (f := g) (n := order)
    (N := (order : WithTop ℕ∞)) ho hi le_rfl opt.uniqueDiffOn ops.uniqueDiffOn
    (fun y hy => (hs hy).2) mems (C := C) (D := D)
    (fun l h => by rw [iteratedFDerivWithin_of_isOpen _ opt memt]; exact outer l h)
    (fun l h h' => by rw [iteratedFDerivWithin_of_isOpen _ ops mems]; exact inner l h h')
  rw [iteratedFDerivWithin_of_isOpen _ ops mems] at cmp
  exact cmp

theorem GrowIn.reciprocal (h : GrowIn a ρ power slice order 0 f)
    (low : LowerIn a ρ power slice B f) (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    GrowIn a ρ power slice order (B * (order + 1)) (fun i z => (f i z)⁻¹) := by
  obtain ⟨c, K, hc, hK, growth⟩ := h
  obtain ⟨d, hd, lower⟩ := low
  refine ⟨min c d, (order ! : ℝ) * order ! * (1 + K) ^ order, lt_min hc hd, by positivity, ?_⟩
  filter_upwards [units, growth, lower] with i hi hg hl x hx
  have scale := pow_nonneg hi.1.le power
  obtain ⟨cd, bound⟩ := hg x (mem_region_of_le scale (min_le_left _ _) hx)
  have size := hl x (mem_region_of_le scale (min_le_right _ _) hx)
  have nz := abs_pos.mp ((pow_pos hi.1 B).trans_le size)
  refine ⟨cd.inv nz, fun j hj => ?_⟩
  have one : 1 ≤ 1 + K := le_add_of_nonneg_right hK.le
  have cmp := inv_composite_bound (order := j) (cd.of_le (by exact_mod_cast hj)) nz
    (fun l h => inv_jet_bound hi.1 hi.2 size (h.trans hj))
    (D := 1 + K) (fun l lo le => by
      have b := bound l (le.trans hj)
      rw [pow_zero, mul_one] at b
      exact b.trans ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ one (by omega))))
  have hr := pow_pos hi.1 (B * (order + 1))
  rw [← le_div_iff₀ hr]
  refine cmp.trans ?_
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  have fac : (j ! : ℝ) ≤ order ! := by exact_mod_cast Nat.factorial_le hj
  have pow := pow_le_pow_right₀ one hj
  gcongr

#print axioms inv_jet_bound
#print axioms inv_composite_bound
#print axioms GrowIn.reciprocal

end Hilbert16.CleanRoom

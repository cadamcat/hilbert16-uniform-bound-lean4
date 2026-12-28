import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FillHit
import Hilbert16.CleanRoom.Hadamard
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
/-! # Derivative bounds along sequences of independent inputs

Only positive orders are bounded. This allows the free inputs themselves
to diverge. Subtracting the value at the point in the outer function
gives the composition estimate without a value bound.
Source: `05-elimination.tex:96–98,120–131,264–269,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology Nat
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {N M K : ℕ} {a : ℕ → Space N} {order : ℕ}

/-- Uniform positive-order derivative bounds at the points of a sequence. -/
def JetsAlong (a : ℕ → Space N) (order : ℕ) {Z : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (f : Space N → Z) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in atTop, ContDiffAt ℝ order f (a i) ∧
    ∀ j, 1 ≤ j → j ≤ order → ‖iteratedFDeriv ℝ j f (a i)‖ ≤ D

namespace JetsAlong

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem sub_value {f : Space N → Z} {x : Space N} {j : ℕ} (hj : 1 ≤ j)
    (smooth : ContDiffAt ℝ j f x) :
    iteratedFDeriv ℝ j (fun z => f z - f x) x = iteratedFDeriv ℝ j f x := by
  change iteratedFDeriv ℝ j (f - fun _ => f x) x = _
  rw [iteratedFDeriv_sub_apply smooth contDiffAt_const, iteratedFDeriv_const_of_ne (by omega : j ≠ 0)]
  simp

theorem comp {g : Space M → Z} {f : Space N → Space M}
    (hg : JetsAlong (f ∘ a) order g) (hf : JetsAlong a order f) :
    JetsAlong a order (g ∘ f) := by
  obtain ⟨C, hC, G⟩ := hg
  obtain ⟨D, hD, F⟩ := hf
  refine ⟨(order)! * C * (1 + D) ^ order, by positivity, ?_⟩
  filter_upwards [G, F] with i hi gi
  obtain ⟨sg, bg⟩ := hi
  obtain ⟨sf, bf⟩ := gi
  simp only [Function.comp_apply] at sg bg
  refine ⟨sg.comp (a i) sf, fun j hj1 hj => ?_⟩
  have sj : ContDiffAt ℝ j f (a i) := sf.of_le (by exact_mod_cast hj)
  have tj : ContDiffAt ℝ j g (f (a i)) := sg.of_le (by exact_mod_cast hj)
  have one : 1 ≤ 1 + D := by linarith
  have bound := norm_iteratedFDeriv_comp_le_at
    (G := fun y => g y - g (f (a i))) (tj.sub contDiffAt_const) sj
    (C := C) (D := 1 + D)
    (fun k hk => by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simpa only [norm_iteratedFDeriv_zero, sub_self, norm_zero] using hC.le
      rw [sub_value hk1 (tj.of_le (by exact_mod_cast hk))]
      exact bg k hk1 (hk.trans hj))
    (fun k hk1 hk => (bf k hk1 (hk.trans hj)).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ one (by omega))))
  rw [← sub_value hj1 (tj.comp _ sj)]
  refine bound.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hC.le)
    (pow_le_pow_right₀ one hj) (by positivity) (by positivity)

theorem pi {f : Space N → Space M}
    (h : ∀ l, JetsAlong a order (fun x => f x l)) : JetsAlong a order f := by
  choose D hD ev using h
  have sum : 0 ≤ ∑ l, D l := Finset.sum_nonneg fun l _ => (hD l).le
  refine ⟨1 + ∑ l, D l, by positivity, ?_⟩
  filter_upwards [Filter.eventually_all.mpr ev] with i hi
  have cd : ContDiffAt ℝ order f (a i) := contDiffAt_pi.mpr fun l => (hi l).1
  refine ⟨cd, fun j hj1 hj => norm_iteratedFDeriv_pi_le (cd.of_le (by exact_mod_cast hj))
    (by positivity) fun l => ?_⟩
  exact ((hi l).2 j hj1 hj).trans ((Finset.single_le_sum (f := D) (fun l _ => (hD l).le)
    (Finset.mem_univ l)).trans (le_add_of_nonneg_left zero_le_one))

theorem clm (L : Space N →L[ℝ] ℝ) : JetsAlong a order ⇑L := by
  refine ⟨1 + ∑ j : Fin (order + 1), ‖iteratedFDeriv ℝ j L 0‖, by positivity,
    Eventually.of_forall fun i => ⟨L.contDiff.contDiffAt, fun j hj1 hj => ?_⟩⟩
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  rw [iteratedFDeriv_clm_succ L l (a i) 0]
  exact (Finset.single_le_sum (f := fun j : Fin (order + 1) => ‖iteratedFDeriv ℝ j L 0‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ ⟨l + 1, by omega⟩)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem apply {f : Space N → Space M} (h : JetsAlong a order f) (j : Fin M) :
    JetsAlong a order (fun x => f x j) :=
  (clm (ContinuousLinearMap.proj j : Space M →L[ℝ] ℝ)).comp h

theorem affine (L : Space N →L[ℝ] Space M) (b : Space M) :
    JetsAlong a order (fun x => b + L x) := by
  refine pi fun l => ?_
  let p := (ContinuousLinearMap.proj l : Space M →L[ℝ] ℝ).comp L
  obtain ⟨D, hD, ev⟩ := clm (a := a) (order := order) p
  refine ⟨D, hD, ?_⟩
  filter_upwards [ev] with i hi
  change ContDiffAt ℝ order (fun x => b l + p x) (a i) ∧ _
  refine ⟨contDiffAt_const.add hi.1, fun j hj1 hj => ?_⟩
  change ‖iteratedFDeriv ℝ j ((fun _ => b l) + ⇑p) (a i)‖ ≤ D
  rw [iteratedFDeriv_add_apply contDiffAt_const (hi.1.of_le (by exact_mod_cast hj)),
    iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, zero_add]
  exact hi.2 j hj1 hj

end JetsAlong

#print axioms JetsAlong.comp
#print axioms JetsAlong.pi
#print axioms JetsAlong.apply
#print axioms JetsAlong.affine

end Hilbert16.CleanRoom

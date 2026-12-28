import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ChartRing
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RateDemands
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
/-! # The order of the step between two sheets

Two sheets solve two systems of equations with a regular Jacobian. When the difference of the two systems is small on the
inner sheet, with its derivatives, the difference of the sheets has this very order, with all its derivatives. So the order
is the one of the first positive exponent of the equations; it does not depend on the family of points.
Source: `04-calculus.tex:889–925,943–996,1012–1031`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open scoped Topology Matrix

section Orders

variable {I : Type*} {d e q : ℕ} {H : Filter I} {Λ : I → ℝ} {X : I → ComplexSpace d}

/-- The families of order zero with a fixed number of derivatives form a ring. -/
def zeroRing (large : Tendsto Λ H atTop) (X : I → ComplexSpace d) (N : ℕ) : Subring (I → ComplexSpace d → ℂ) where
  carrier := {u | JetOrder H Λ X N 0 u}
  one_mem' := JetOrder.bounded large N (c := fun _ => 1) (Eventually.of_forall fun _ => le_rfl)
  zero_mem' := JetOrder.zero N 0
  mul_mem' h k := by
    have := JetOrder.mul large h k
    rwa [zero_add] at this
  add_mem' h k := JetOrder.add large h k
  neg_mem' h := JetOrder.neg h

/-- The chain rule in complex form. Source: `04-calculus.tex:905–941,1012–1031`. -/
theorem slot_chain {u : ComplexSpace e → ℂ} {φ : ComplexSpace d → ComplexSpace e} {x : ComplexSpace d}
    (hu : SmoothAt u (φ x)) (hφ : ∀ c, SmoothAt (fun y => φ y c) x) (s : ComplexDerivativeSlot d) :
    slotD s (fun y => u (φ y)) =ᶠ[𝓝 x] fun y => ∑ c, (wirt c u (φ y) * slotD s (fun y => φ y c) y +
      wirtBar c u (φ y) * (starRingEnd ℂ) (slotD s (fun y => φ y c) y)) := by
  refine (slotD_comp hu hφ s).trans (Eventually.of_forall fun y => Finset.sum_congr rfl fun c _ => ?_)
  generalize slotD s (fun y => φ y c) y = a
  have h1 : a = (a.re : ℂ) + (a.im : ℂ) * Complex.I := (Complex.re_add_im a).symm
  have h2 : (starRingEnd ℂ) a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  rw [h2]
  unfold wirt wirtBar
  linear_combination (-(1 / 2 : ℂ) * (slotD (c, false) u (φ y) - Complex.I * slotD (c, true) u (φ y))) * h1 +
    ((a.im : ℂ) * slotD (c, true) u (φ y)) * Complex.I_sq

variable {j : Fin q → Fin e} {out : I → ComplexSpace d → ComplexSpace e} {u : Fin q → I → ComplexSpace d → ℂ}

/-- The sheets over one family of points: they are smooth, with derivatives of order zero. -/
structure TameSheets (H : Filter I) (Λ : I → ℝ) (X : I → ComplexSpace d) (out : I → ComplexSpace d → ComplexSpace e)
    (u : Fin q → I → ComplexSpace d → ℂ) : Prop where
  smooth : ∀ᶠ i in H, ∀ l, SmoothAt (fun y => out i y l) (X i)
  tame : ∀ l s N, JetOrder H Λ X N 0 fun i => slotD s fun y => out i y l
  step_smooth : ∀ᶠ i in H, ∀ r, SmoothAt (u r i) (X i)
  step_tame : ∀ r s N, JetOrder H Λ X N 0 fun i => slotD s (u r i)

/-- A function with all its derivatives of order zero on the segments. -/
def OnSegments (H : Filter I) (Λ : I → ℝ) (X : I → ComplexSpace d) (j : Fin q → Fin e) (out : I → ComplexSpace d → ComplexSpace e)
    (u : Fin q → I → ComplexSpace d → ℂ) (M : ℝ) (κ : I → ComplexSpace e → ℂ) : Prop :=
  ∀ N, JetOrder (segments H) (fun p => Λ p.1) (fun p => segmentPoint out j u p.1 p.2 (X p.1)) N M fun p => κ p.1

namespace TameSheets

theorem segment_zero (i : I) (y : ComplexSpace d) : segmentPoint out j u i 0 y = out i y := by simp [segmentPoint]

theorem direction_smooth (T : TameSheets H Λ X out u) : ∀ᶠ i in H, ∀ l, SmoothAt (fun y => direction j u i y l) (X i) := by
  filter_upwards [T.step_smooth] with i h l
  refine ContDiffAt.sum fun r _ => ?_
  by_cases e : j r = l
  · simpa only [ite_eq_left e] using h r
  · simpa only [ite_eq_right e] using contDiffAt_const

theorem inner_smooth (T : TameSheets H Λ X out u) : ∀ᶠ i in H, ∀ l, SmoothAt (fun y => segmentPoint out j u i 1 y l) (X i) := by
  filter_upwards [T.smooth, T.direction_smooth (j := j)] with i a b l
  exact (a l).add (ContDiffAt.const_smul (1 : ℝ) (b l))

/-- The slots of the inner sheet are those of the outer one and of the step. -/
theorem inner_slot (T : TameSheets H Λ X out u) (s : ComplexDerivativeSlot d) : ∀ᶠ i in H, ∀ᶠ y in 𝓝 (X i), ∀ l,
    slotD s (fun y => segmentPoint out j u i 1 y l) y = slotD s (fun y => out i y l) y + ∑ r, if j r = l then slotD s (u r i) y else 0 := by
  filter_upwards [T.smooth, T.step_smooth] with i a b
  refine eventually_all.mpr fun l => ?_
  have near : ∀ᶠ y in 𝓝 (X i), DifferentiableAt ℝ (fun y => out i y l) y ∧ ∀ r, DifferentiableAt ℝ (u r i) y :=
    (a l).near.and (eventually_all.mpr fun r => (b r).near)
  filter_upwards [near] with y hy
  have sum : HasFDerivAt (fun y => ∑ r, if j r = l then u r i y else 0)
      (∑ r, if j r = l then fderiv ℝ (u r i) y else 0) y := by
    refine HasFDerivAt.fun_sum fun r _ => ?_
    by_cases e : j r = l
    · simpa only [ite_eq_left e] using (hy.2 r).hasFDerivAt
    · simpa only [ite_eq_right e] using hasFDerivAt_const (0 : ℂ) y
  have total := hy.1.hasFDerivAt.add sum
  have form : (fun y => segmentPoint out j u i 1 y l) = (fun y => out i y l) + fun y => ∑ r, if j r = l then u r i y else 0 := by
    funext y
    simp [segmentPoint, direction]
  unfold slotD
  rw [form, total.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => ?_)
  split_ifs <;> rfl

theorem moved_tame (large : Tendsto Λ H atTop) {N : ℕ} {M : ℝ} {v : Fin q → I → ComplexSpace d → ℂ} (h : ∀ r, JetOrder H Λ X N M (v r))
    (l : Fin e) : JetOrder H Λ X N M fun i y => ∑ r, if j r = l then v r i y else 0 := by
  have := JetOrder.sum large Finset.univ (N := N) (M := M) (u := fun r i y => if j r = l then v r i y else 0) fun r _ => by
    by_cases e : j r = l
    · simpa only [ite_eq_left e] using h r
    · simp only [ite_eq_right e]
      exact JetOrder.zero N M
  exact this.congr (Eventually.of_forall fun i => Eventually.of_forall fun y => by simp only [Finset.sum_apply])

theorem inner_tame (T : TameSheets H Λ X out u) (large : Tendsto Λ H atTop) (l : Fin e) (s : ComplexDerivativeSlot d) (N : ℕ) :
    JetOrder H Λ X N 0 fun i => slotD s fun y => segmentPoint out j u i 1 y l :=
  ((T.tame l s N).add large (moved_tame (j := j) large (fun r => T.step_tame r s N) l)).congr
    ((T.inner_slot (j := j) s).mono fun i hi => hi.mono fun y hy => (hy l).symm)

theorem at_end {κ : I → ComplexSpace e → ℂ} {M t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : OnSegments H Λ X j out u M κ) (N : ℕ) :
    JetOrder H Λ (fun i => segmentPoint out j u i t (X i)) N M κ where
  smooth := (eventually_segments.mp (h N).smooth).mono fun i hi => hi t ht
  word w hw L hL := (eventually_segments.mp ((h N).word w hw L hL)).mono fun i hi => hi t ht

theorem read_inner (T : TameSheets H Λ X out u) (large : Tendsto Λ H atTop) {κ : I → ComplexSpace e → ℂ} {M : ℝ}
    (h : OnSegments H Λ X j out u M κ) (N : ℕ) : JetOrder H Λ X N M fun i y => κ i (segmentPoint out j u i 1 y) :=
  (at_end ⟨zero_le_one, le_rfl⟩ h N).comp large T.inner_smooth fun l s => T.inner_tame large l s N

theorem read_outer (T : TameSheets H Λ X out u) (large : Tendsto Λ H atTop) {κ : I → ComplexSpace e → ℂ} {M : ℝ}
    (h : OnSegments H Λ X j out u M κ) (N : ℕ) : JetOrder H Λ X N M fun i y => κ i (out i y) := by
  have start := at_end (t := 0) ⟨le_rfl, zero_le_one⟩ h N
  simp only [segment_zero] at start
  exact start.comp large T.smooth fun l s => T.tame l s N

theorem slot_segments {κ : I → ComplexSpace e → ℂ} {M : ℝ} (h : OnSegments H Λ X j out u M κ) (s : ComplexDerivativeSlot e) :
    OnSegments H Λ X j out u M fun i => slotD s (κ i) := fun N => (h (N + 1)).slot s

/-- The values of a function on the two sheets differ by the order of the step. Source: `04-calculus.tex:1009–1031`. -/
theorem value_difference (large : Tendsto Λ H atTop) {κ : I → ComplexSpace e → ℂ} (h : OnSegments H Λ X j out u 0 κ) {M : ℝ}
    (small : ∀ r, JetOrder H Λ X 0 M (u r)) : ∀ L < M, ∀ᶠ i in H,
      ‖κ i (segmentPoint out j u i 1 (X i)) - κ i (out i (X i))‖ ≤ Real.exp (-L * Λ i) := by
  intro L hL
  let η := (M - L) / 3
  have η0 : 0 < η := by dsimp only [η]; linarith
  have large' := segments_large (Λ := Λ) large
  have first (r : Fin q) := eventually_segments.mp (((h 1).wirt large' (j r)).value (-η) (by linarith))
  have second (r : Fin q) := eventually_segments.mp (((h 1).wirtBar large' (j r)).value (-η) (by linarith))
  have steps := eventually_all.mpr fun r => (small r).value (L + 2 * η) (by dsimp only [η]; linarith)
  filter_upwards [eventually_all.mpr first, eventually_all.mpr second, steps, eventually_segments.mp (h 0).smooth,
    absorb large (2 * q) (show L < L + η by linarith)] with i h1 h2 h3 smooth total
  let path : ℝ → ComplexSpace e := fun t => segmentPoint out j u i t (X i)
  have moves (t : ℝ) : HasDerivAt path (direction j u i (X i)) t := by
    have := ((hasDerivAt_id t).smul_const (direction j u i (X i))).const_add (out i (X i))
    rwa [one_smul] at this
  have inside : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => κ i (path t)) (fderiv ℝ (κ i) (path t) (direction j u i (X i)))
      (Icc 0 1) t := fun t ht => by
    have diff : DifferentiableAt ℝ (κ i) (path t) := (smooth t ht).differentiableAt (by simp)
    exact (diff.hasFDerivAt.comp_hasDerivAt t (moves t)).hasDerivWithinAt
  have bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖fderiv ℝ (κ i) (path t) (direction j u i (X i))‖ ≤ 2 * q * Real.exp (-(L + η) * Λ i) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have form := fderiv_direction (f := κ i) (path t) j (fun r => u r i (X i))
    change fderiv ℝ (κ i) (path t) (fun l => ∑ r, if j r = l then u r i (X i) else 0) = _ at form
    change ‖fderiv ℝ (κ i) (path t) (fun l => ∑ r, if j r = l then u r i (X i) else 0)‖ ≤ _
    rw [form]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖wirt (j r) (κ i) (path t) * u r i (X i) + wirtBar (j r) (κ i) (path t) * (starRingEnd ℂ) (u r i (X i))‖
        ≤ ∑ _r : Fin q, 2 * Real.exp (-(L + η) * Λ i) := by
          refine Finset.sum_le_sum fun r _ => (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, RCLike.norm_conj]
          have e : Real.exp (-(-η) * Λ i) * Real.exp (-(L + 2 * η) * Λ i) = Real.exp (-(L + η) * Λ i) := by
            rw [← Real.exp_add]
            congr 1
            ring
          have a := mul_le_mul (h1 r t ht') (h3 r) (norm_nonneg _) (Real.exp_pos _).le
          have b := mul_le_mul (h2 r t ht') (h3 r) (norm_nonneg _) (Real.exp_pos _).le
          rw [e] at a b
          linarith
      _ = 2 * q * Real.exp (-(L + η) * Λ i) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' inside bound
  have zero : path 0 = out i (X i) := segment_zero i (X i)
  simp only [zero] at key
  exact key.trans total

/-- The restrictions of a function to the two sheets differ by the order of the step, with their derivatives.
Source: `04-calculus.tex:1009–1031`. -/
theorem read_difference (T : TameSheets H Λ X out u) (large : Tendsto Λ H atTop) {M : ℝ} (N : ℕ)
    (small : ∀ r, JetOrder H Λ X N M (u r)) (κ : I → ComplexSpace e → ℂ) (h : OnSegments H Λ X j out u 0 κ) :
    JetOrder H Λ X N M fun i y => κ i (segmentPoint out j u i 1 y) - κ i (out i y) := by
  induction N generalizing κ with
  | zero =>
    refine .base ?_ (value_difference large h small)
    filter_upwards [(T.read_inner large h 0).smooth, (T.read_outer large h 0).smooth] with i a b using a.sub b
  | succ N ih =>
    have base : JetOrder H Λ X 0 M fun i y => κ i (segmentPoint out j u i 1 y) - κ i (out i y) := by
      refine .base ?_ (value_difference large h fun r => (small r).lower (Nat.zero_le _))
      filter_upwards [(T.read_inner large h 0).smooth, (T.read_outer large h 0).smooth] with i a b using a.sub b
    refine .step base fun s => ?_
    have low (r : Fin q) : JetOrder H Λ X N M (u r) := (small r).weaken
    -- the terms of the two chain rules
    have part (g : I → ComplexSpace e → ℂ) (hg : OnSegments H Λ X j out u 0 g) (z : (I → ComplexSpace d → ℂ) → I → ComplexSpace d → ℂ)
        (hz : ∀ {M : ℝ} {v : I → ComplexSpace d → ℂ}, JetOrder H Λ X N M v → JetOrder H Λ X N M (z v)) (c : Fin e) :
        JetOrder H Λ X N M fun i y => z (fun i => slotD s fun y => segmentPoint out j u i 1 y c) i y *
            (g i (segmentPoint out j u i 1 y) - g i (out i y)) +
          z (fun i y => ∑ r, if j r = c then slotD s (u r i) y else 0) i y * g i (out i y) := by
      have a := (hz (T.inner_tame (j := j) large c s N)).mul large (ih low g hg)
      have b := (hz (moved_tame (j := j) large (fun r => (small r).slot s) c)).mul large (T.read_outer large hg N)
      rw [zero_add] at a
      rw [add_zero] at b
      exact a.add large b
    have reals {M : ℝ} {v : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X N M v) : JetOrder H Λ X N M fun i y => ((v i y).re : ℂ) := h.re
    have imags {M : ℝ} {v : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X N M v) : JetOrder H Λ X N M fun i y => ((v i y).im : ℂ) :=
      h.im large
    have all := JetOrder.sum large Finset.univ (N := N) (M := M) (u := fun (c : Fin e) i y =>
      ((((slotD s (fun y => segmentPoint out j u i 1 y c) y).re : ℂ) *
            (slotD (c, false) (κ i) (segmentPoint out j u i 1 y) - slotD (c, false) (κ i) (out i y)) +
          (((∑ r, if j r = c then slotD s (u r i) y else 0).re : ℝ) : ℂ) * slotD (c, false) (κ i) (out i y)) +
        (((slotD s (fun y => segmentPoint out j u i 1 y c) y).im : ℂ) *
            (slotD (c, true) (κ i) (segmentPoint out j u i 1 y) - slotD (c, true) (κ i) (out i y)) +
          (((∑ r, if j r = c then slotD s (u r i) y else 0).im : ℝ) : ℂ) * slotD (c, true) (κ i) (out i y))))
      fun c _ => (part _ (slot_segments h (c, false)) (fun v i y => ((v i y).re : ℂ)) reals c).add large
        (part _ (slot_segments h (c, true)) (fun v i y => ((v i y).im : ℂ)) imags c)
    refine all.congr ?_
    have inner := at_end (t := 1) ⟨zero_le_one, le_rfl⟩ h 0
    have outer := at_end (t := 0) ⟨le_rfl, zero_le_one⟩ h 0
    filter_upwards [T.smooth, T.inner_smooth (j := j), inner.smooth, outer.smooth, T.inner_slot (j := j) s] with i a b c d' slots
    rw [segment_zero] at d'
    have e1 := slotD_comp c b s
    have e2 := slotD_comp d' a s
    have smooth1 : SmoothAt (fun y => κ i (segmentPoint out j u i 1 y)) (X i) := ContDiffAt.comp (X i) c (contDiffAt_pi.mpr b)
    have smooth2 : SmoothAt (fun y => κ i (out i y)) (X i) := ContDiffAt.comp (X i) d' (contDiffAt_pi.mpr a)
    have e3 : slotD s (fun y => κ i (segmentPoint out j u i 1 y) - κ i (out i y)) =ᶠ[𝓝 (X i)] fun y =>
        slotD s (fun y => κ i (segmentPoint out j u i 1 y)) y - slotD s (fun y => κ i (out i y)) y := by
      filter_upwards [smooth1.near, smooth2.near] with y h1 h2
      unfold slotD
      rw [show (fun y => κ i (segmentPoint out j u i 1 y) - κ i (out i y)) =
        (fun y => κ i (segmentPoint out j u i 1 y)) - fun y => κ i (out i y) from rfl, fderiv_sub h1 h2]
      rfl
    filter_upwards [e1, e2, e3, slots] with y h1 h2 h3 h4
    rw [h3, h1, h2, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [h4 c]
    generalize (∑ r, if j r = c then slotD s (u r i) y else 0) = v
    push_cast [Complex.add_re, Complex.add_im]
    ring

end TameSheets

/-- The step between two sheets has the order of the difference of their equations.
Source: `04-calculus.tex:943–996`. -/
theorem step_order (large : Tendsto Λ H atTop) (T : TameSheets H Λ X out u) {M c : ℝ} (M0 : 0 ≤ M) (c0 : 0 < c)
    {f gap : Fin q → I → ComplexSpace e → ℂ} (tame : ∀ r, OnSegments H Λ X j out u 0 (f r))
    (anti : ∀ r l, OnSegments H Λ X j out u M fun i => wirtBar l (f r i))
    (small : ∀ r N, JetOrder H Λ (fun i => segmentPoint out j u i 1 (X i)) N M (gap r))
    (inner_zero : ∀ᶠ i in H, ∀ r, ∀ᶠ y in 𝓝 (X i), f r i (segmentPoint out j u i 1 y) + gap r i (segmentPoint out j u i 1 y) = 0)
    (outer_zero : ∀ᶠ i in H, ∀ r, ∀ᶠ y in 𝓝 (X i), f r i (out i y) = 0)
    (low : ∀ᶠ i in H, c ≤ ‖Matrix.det fun r l => wirt (j l) (f r i) (segmentPoint out j u i 1 (X i))‖)
    (base : ∀ r, JetOrder H Λ X 0 M (u r)) (N : ℕ) : ∀ r, JetOrder H Λ X N M (u r) := by
  classical
  induction N with
  | zero => exact base
  | succ N ih =>
    refine fun l₀ => .step (base l₀) fun s => ?_
    have large' := segments_large (Λ := Λ) large
    have deriv (r : Fin q) (l : Fin e) : OnSegments H Λ X j out u 0 fun i => wirt l (f r i) := fun N => (tame r (N + 1)).wirt large' l
    -- the system for the derivatives of the step
    let W : Matrix (Fin q) (Fin q) (I → ComplexSpace d → ℂ) := fun r l i y => wirt (j l) (f r i) (segmentPoint out j u i 1 y)
    have entry (r l : Fin q) : W r l ∈ zeroRing large X N := T.read_inner large (deriv r (j l)) N
    let rhs (r : Fin q) : I → ComplexSpace d → ℂ := fun i y =>
      -slotD s (fun y => gap r i (segmentPoint out j u i 1 y)) y -
        ∑ l, ((wirt l (f r i) (segmentPoint out j u i 1 y) - wirt l (f r i) (out i y)) * slotD s (fun y => out i y l) y +
          (wirtBar l (f r i) (segmentPoint out j u i 1 y) * (starRingEnd ℂ) (slotD s (fun y => segmentPoint out j u i 1 y l) y) -
            wirtBar l (f r i) (out i y) * (starRingEnd ℂ) (slotD s (fun y => out i y l) y)))
    have right (r : Fin q) : JetOrder H Λ X N M (rhs r) := by
      have g := (((small r (N + 1)).comp large T.inner_smooth fun l s => T.inner_tame large l s (N + 1)).slot s).neg
      have sum := JetOrder.sum large Finset.univ (N := N) (M := M) (u := fun l i y =>
        (wirt l (f r i) (segmentPoint out j u i 1 y) - wirt l (f r i) (out i y)) * slotD s (fun y => out i y l) y +
          (wirtBar l (f r i) (segmentPoint out j u i 1 y) * (starRingEnd ℂ) (slotD s (fun y => segmentPoint out j u i 1 y l) y) -
            wirtBar l (f r i) (out i y) * (starRingEnd ℂ) (slotD s (fun y => out i y l) y))) fun l _ => by
        have a := (T.read_difference large N ih _ (deriv r l)).mul large (T.tame l s N)
        have b := (T.read_inner large (anti r l) N).mul large ((T.inner_tame (j := j) large l s N).conj large)
        have c := (T.read_outer large (anti r l) N).mul large ((T.tame l s N).conj large)
        rw [add_zero] at a b c
        exact a.add large (b.sub large c)
      refine (g.sub large sum).congr (Eventually.of_forall fun i => Eventually.of_forall fun y => ?_)
      simp only [rhs, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply]
    have system : ∀ᶠ i in H, ∀ᶠ y in 𝓝 (X i), ∀ r, ∑ l, W r l i y * slotD s (u l i) y = rhs r i y := by
      have smooth1 := eventually_all.mpr fun r => (TameSheets.at_end (t := 1) ⟨zero_le_one, le_rfl⟩ (tame r) 0).smooth
      have smooth0 := eventually_all.mpr fun r => (TameSheets.at_end (t := 0) ⟨le_rfl, zero_le_one⟩ (tame r) 0).smooth
      filter_upwards [T.smooth, T.inner_smooth (j := j), smooth1, smooth0, inner_zero, outer_zero, T.inner_slot (j := j) s]
        with i a b c d' z1 z0 slots
      refine eventually_all.mpr fun r => ?_
      have d'' := d' r
      rw [TameSheets.segment_zero] at d''
      have e1 := slot_chain (c r) b s
      have e2 := slot_chain d'' a s
      have g1 : (fun y => f r i (segmentPoint out j u i 1 y)) =ᶠ[𝓝 (X i)] -fun y => gap r i (segmentPoint out j u i 1 y) :=
        (z1 r).mono fun y hy => by
          simp only [Pi.neg_apply]
          linear_combination hy
      have e3 := slotD_congr g1 s
      rw [slotD_neg] at e3
      have e4 := slotD_congr (show (fun y => f r i (out i y)) =ᶠ[𝓝 (X i)] fun _ => 0 from z0 r) s
      rw [slotD_const] at e4
      filter_upwards [e1, e2, e3, e4, slots] with y h1 h2 h3 h4 h5
      rw [h1] at h3
      rw [h2] at h4
      simp only [Pi.neg_apply, Pi.zero_apply] at h3 h4
      have moved : ∑ l, W r l i y * slotD s (u l i) y =
          ∑ l, wirt l (f r i) (segmentPoint out j u i 1 y) * ∑ r', if j r' = l then slotD s (u r' i) y else 0 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.sum_eq_single (j r') (fun l _ ne => by rw [ite_eq_right (Ne.symm ne), mul_zero])
          fun h => (h (Finset.mem_univ _)).elim, ite_eq_left rfl]
      rw [moved]
      simp only [rhs]
      rw [← h3]
      refine (sub_eq_zero.mp ?_).symm
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h4
      rw [h5 l]
      ring
    -- its solution
    have det_order : JetOrder H Λ X N 0 W.det := det_mem (zeroRing large X N) entry
    have value (i : I) (y : ComplexSpace d) : W.det i y = Matrix.det fun r l => W r l i y := by
      let ev : (I → ComplexSpace d → ℂ) →+* ℂ :=
        (Pi.evalRingHom (fun _ : ComplexSpace d => ℂ) y).comp (Pi.evalRingHom (fun _ : I => ComplexSpace d → ℂ) i)
      exact ev.map_det W
    have adj (i : I) (y : ComplexSpace d) (r l : Fin q) :
        W.adjugate r l i y = Matrix.adjugate (Matrix.of fun r l => W r l i y) r l := by
      let ev : (I → ComplexSpace d → ℂ) →+* ℂ :=
        (Pi.evalRingHom (fun _ : ComplexSpace d => ℂ) y).comp (Pi.evalRingHom (fun _ : I => ComplexSpace d → ℂ) i)
      exact congrFun (congrFun (ev.map_adjugate W) r) l
    have low' : ∀ᶠ i in H, c ≤ ‖W.det i (X i)‖ := low.mono fun i hi => by rwa [value]
    have inverse := det_order.inv large c0 low'
    have solution := JetOrder.sum large Finset.univ (N := N) (M := M) (u := fun r => W.adjugate l₀ r * rhs r) fun r _ => by
      have := (show JetOrder H Λ X N 0 (W.adjugate l₀ r) from adjugate_mem (zeroRing large X N) entry l₀ r).mul large (right r)
      rwa [zero_add] at this
    have total := inverse.mul large solution
    rw [zero_add] at total
    refine total.congr ?_
    filter_upwards [system, low', det_order.smooth] with i sys away smooth
    have ne : ∀ᶠ y in 𝓝 (X i), W.det i y ≠ 0 := smooth.continuousAt.eventually_ne fun z => by
      rw [z, norm_zero] at away
      exact absurd away (not_le.mpr c0)
    filter_upwards [sys, ne] with y hy nz
    rw [Pi.mul_apply, Pi.mul_apply]
    rw [inv_mul_eq_iff_eq_mul₀ nz, Finset.sum_apply, Finset.sum_apply]
    have solved := congrFun (congrArg (Matrix.adjugate (Matrix.of fun r l => W r l i y) *ᵥ ·)
      (funext hy : (fun r => ∑ l, W r l i y * slotD s (u l i) y) = fun r => rhs r i y)) l₀
    have left : Matrix.adjugate (Matrix.of fun r l => W r l i y) *ᵥ (fun r => ∑ l, W r l i y * slotD s (u l i) y) =
        W.det i y • fun l => slotD s (u l i) y := by
      have := Matrix.mulVec_mulVec (fun l => slotD s (u l i) y) (Matrix.adjugate (Matrix.of fun r l => W r l i y))
        (Matrix.of fun r l => W r l i y)
      rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at this
      rw [value]
      exact this
    simp only [left] at solved
    rw [Pi.smul_apply, smul_eq_mul] at solved
    rw [solved]
    simp only [Matrix.mulVec, dotProduct, Pi.mul_apply, adj]

end Orders

/-! ### One pair of sheets -/

/-- A step whose unknown derivatives stay within one half of an isomorphism along the segment is at most twice the difference
of the values. Source: `04-calculus.tex:889–925,943–966`. -/
theorem step_value {e q : ℕ} (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) {f : ComplexSpace e → ComplexSpace q} {x : ComplexSpace e}
    {v : ComplexSpace q} {ι : ComplexSpace q →L[ℝ] ComplexSpace e} (diff : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x + t • ι v))
    (margin : ∀ t ∈ Icc (0 : ℝ) 1, ‖ContinuousLinearMap.id ℝ (ComplexSpace q) -
      J.symm.toContinuousLinearMap.comp ((fderiv ℝ f (x + t • ι v)).comp ι)‖ ≤ 1 / 2) :
    ‖v‖ ≤ 2 * ‖J.symm.toContinuousLinearMap‖ * ‖f (x + ι v) - f x‖ := by
  let j := J.symm.toContinuousLinearMap
  let φ : ℝ → ComplexSpace q := fun t => t • v - j (f (x + t • ι v))
  have moves (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt φ ((ContinuousLinearMap.id ℝ (ComplexSpace q) - j.comp ((fderiv ℝ f (x + t • ι v)).comp ι)) v) (Icc 0 1) t := by
    have path : HasDerivAt (fun t : ℝ => x + t • ι v) (ι v) t := by
      have := ((hasDerivAt_id t).smul_const (ι v)).const_add x
      rwa [one_smul] at this
    have first : HasDerivAt (fun t : ℝ => t • v) v t := by
      have := (hasDerivAt_id t).smul_const v
      rwa [one_smul] at this
    exact (first.sub (j.hasFDerivAt.comp_hasDerivAt t ((diff t ht).hasFDerivAt.comp_hasDerivAt t path))).hasDerivWithinAt
  have bound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(ContinuousLinearMap.id ℝ (ComplexSpace q) - j.comp ((fderiv ℝ f (x + t • ι v)).comp ι)) v‖ ≤ 1 / 2 * ‖v‖ := fun t ht =>
    (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (margin t ⟨ht.1, ht.2.le⟩) (norm_nonneg v))
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' moves bound
  have ends : φ 1 - φ 0 = v - j (f (x + ι v) - f x) := by
    simp only [φ, one_smul, zero_smul, add_zero, map_sub]
    abel
  rw [ends] at key
  have two := j.le_opNorm (f (x + ι v) - f x)
  have three : ‖v‖ ≤ ‖v - j (f (x + ι v) - f x)‖ + ‖j (f (x + ι v) - f x)‖ := by
    have := norm_add_le (v - j (f (x + ι v) - f x)) (j (f (x + ι v) - f x))
    rwa [sub_add_cancel] at this
  change ‖v‖ ≤ 2 * ‖j‖ * _
  linarith

/-- Two sheets over one point with the equations of the outer one, their difference to the equations of the inner one, and a
scale. -/
structure StepData (d e q : ℕ) where
  scale : ℝ
  point : ComplexSpace d
  outer : ComplexSpace d → ComplexSpace e
  step : Fin q → ComplexSpace d → ℂ
  field : Fin q → ComplexSpace e → ℂ
  gap : Fin q → ComplexSpace e → ℂ

namespace StepData

variable {d e q : ℕ}

/-- The segment between the sheets. -/
def between (z : StepData d e q) (j : Fin q → Fin e) (t : ℝ) (y : ComplexSpace d) : ComplexSpace e :=
  segmentPoint (fun z : StepData d e q => z.outer) j (fun r z => z.step r) z t y

/-- The estimates of `N` derivatives with a small power of the scale. The defects of the equations and the difference of the
equations have the order `M`. -/
structure Good (z : StepData d e q) (j : Fin q → Fin e) (M c : ℝ) (N : ℕ) : Prop where
  far : (N : ℝ) ≤ z.scale
  outer_smooth : ∀ l, SmoothAt (fun y => z.outer y l) z.point
  outer : ∀ l s, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ N →
    ‖complexIndependentJet w (slotD s fun y => z.outer y l) z.point‖ ≤ Real.exp (1 / ((N : ℝ) + 1) * z.scale)
  step_smooth : ∀ r, SmoothAt (z.step r) z.point
  step : ∀ r s, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ N →
    ‖complexIndependentJet w (slotD s (z.step r)) z.point‖ ≤ Real.exp (1 / ((N : ℝ) + 1) * z.scale)
  field_smooth : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, SmoothAt (z.field r) (z.between j t z.point)
  field : ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : List (ComplexDerivativeSlot e), w.length ≤ N →
    ‖complexIndependentJet w (z.field r) (z.between j t z.point)‖ ≤ Real.exp (1 / ((N : ℝ) + 1) * z.scale)
  anti : ∀ r l, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : List (ComplexDerivativeSlot e), w.length ≤ N →
    ‖complexIndependentJet w (wirtBar l (z.field r)) (z.between j t z.point)‖ ≤ Real.exp (-(M - 1 / ((N : ℝ) + 1)) * z.scale)
  gap_smooth : ∀ r, SmoothAt (z.gap r) (z.between j 1 z.point)
  gap : ∀ r, ∀ w : List (ComplexDerivativeSlot e), w.length ≤ N →
    ‖complexIndependentJet w (z.gap r) (z.between j 1 z.point)‖ ≤ Real.exp (-(M - 1 / ((N : ℝ) + 1)) * z.scale)
  inner_zero : ∀ r, ∀ᶠ y in 𝓝 z.point, z.field r (z.between j 1 y) + z.gap r (z.between j 1 y) = 0
  outer_zero : ∀ r, ∀ᶠ y in 𝓝 z.point, z.field r (z.outer y) = 0
  low : c ≤ ‖Matrix.det fun r l => wirt (j l) (z.field r) (z.between j 1 z.point)‖
  value : ∀ r, ‖z.step r z.point‖ ≤ Real.exp (-(M - 1 / ((N : ℝ) + 1)) * z.scale)

theorem power_mono {N N' : ℕ} (le : N ≤ N') {x : ℝ} (x0 : 0 ≤ x) : 1 / ((N' : ℝ) + 1) * x ≤ 1 / ((N : ℝ) + 1) * x := by
  have : (N : ℝ) ≤ N' := by exact_mod_cast le
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith)) x0

theorem Good.mono {z : StepData d e q} {j : Fin q → Fin e} {M c : ℝ} {N N' : ℕ} (h : z.Good j M c N') (le : N ≤ N') :
    z.Good j M c N := by
  have x0 : 0 ≤ z.scale := (Nat.cast_nonneg N').trans h.far
  have up := Real.exp_le_exp.mpr (power_mono le x0)
  have down : Real.exp (-(M - 1 / ((N' : ℝ) + 1)) * z.scale) ≤ Real.exp (-(M - 1 / ((N : ℝ) + 1)) * z.scale) :=
    Real.exp_le_exp.mpr (by linarith [power_mono le x0])
  exact ⟨le_trans (by exact_mod_cast le) h.far, h.outer_smooth, fun l s w hw => (h.outer l s w (hw.trans le)).trans up,
    h.step_smooth, fun r s w hw => (h.step r s w (hw.trans le)).trans up, h.field_smooth,
    fun r t ht w hw => (h.field r t ht w (hw.trans le)).trans up, fun r l t ht w hw => (h.anti r l t ht w (hw.trans le)).trans down,
    h.gap_smooth, fun r w hw => (h.gap r w (hw.trans le)).trans down, h.inner_zero, h.outer_zero, h.low,
    fun r => (h.value r).trans down⟩

/-- For every number of derivatives of the step and every loss there is one number of derivatives of the data.
Source: `04-calculus.tex:943–996`. -/
theorem step_payment (d : ℕ) (j : Fin q → Fin e) {M c : ℝ} (M0 : 0 ≤ M) (c0 : 0 < c) (N : ℕ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ N' : ℕ, ∀ z : StepData d e q, z.Good j M c N' → ∀ r, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ N →
      ‖complexIndependentJet w (z.step r) z.point‖ ≤ Real.exp (-(M - ε) * z.scale) := by
  let I := StepData d e q
  let Λ : I → ℝ := fun z => z.scale
  let C (r : ℕ) : Set I := {z | z.Good j M c r}
  have anti : Antitone C := fun r r' le z hz => Good.mono hz le
  let H : Filter I := ⨅ r, 𝓟 (C r)
  have ev (r : ℕ) : ∀ᶠ z in H, z ∈ C r := mem_iInf_of_mem r (mem_principal_self _)
  have large : Tendsto Λ H atTop := tendsto_atTop.mpr fun T => by
    obtain ⟨r, hr⟩ := exists_nat_ge T
    exact (ev r).mono fun z hz => hr.trans hz.far
  -- a late number of derivatives also has a small power
  have late {L L' : ℝ} (lt : L' < L) (n : ℕ) : ∃ r : ℕ, n ≤ r ∧ ∀ z ∈ C r,
      Real.exp (-(L - 1 / ((r : ℝ) + 1)) * Λ z) ≤ Real.exp (-L' * Λ z) := by
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt (sub_pos.mpr lt)
    refine ⟨max n r, le_max_left _ _, fun z hz => Real.exp_le_exp.mpr ?_⟩
    have x0 : 0 ≤ Λ z := (Nat.cast_nonneg _).trans hz.far
    have small := power_mono (le_max_right n r) x0
    have := mul_le_mul_of_nonneg_right hr.le x0
    linarith
  have order {e' : ℕ} {T : ℝ} {Y : I → ComplexSpace e'} {v : I → ComplexSpace e' → ℂ} (n : ℕ) (smooth : ∀ z ∈ C 0, SmoothAt (v z) (Y z))
      (bound : ∀ r, n ≤ r → ∀ z ∈ C r, ∀ w : List (ComplexDerivativeSlot e'), w.length ≤ n →
        ‖complexIndependentJet w (v z) (Y z)‖ ≤ Real.exp (-(T - 1 / ((r : ℝ) + 1)) * Λ z)) : JetOrder H Λ Y n T v := by
    refine ⟨(ev 0).mono smooth, fun w hw L hL => ?_⟩
    obtain ⟨r, hn, hr⟩ := late hL n
    exact (ev r).mono fun z hz => (bound r hn z hz w hw).trans (hr z hz)
  have along {T : ℝ} {v : I → ComplexSpace e → ℂ} (smooth : ∀ z ∈ C 0, ∀ t ∈ Icc (0 : ℝ) 1, SmoothAt (v z) (z.between j t z.point))
      (bound : ∀ r, ∀ z ∈ C r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : List (ComplexDerivativeSlot e), w.length ≤ r →
        ‖complexIndependentJet w (v z) (z.between j t z.point)‖ ≤ Real.exp (-(T - 1 / ((r : ℝ) + 1)) * Λ z)) :
      OnSegments H Λ (fun z : I => z.point) j (fun z => z.outer) (fun r z => z.step r) T v := fun n => by
    refine ⟨eventually_segments.mpr ((ev 0).mono smooth), fun w hw L hL => eventually_segments.mpr ?_⟩
    obtain ⟨r, hn, hr⟩ := late hL n
    exact (ev r).mono fun z hz t ht => (bound r z hz t ht w (hw.trans hn)).trans (hr z hz)
  have pos (r : ℕ) (x : ℝ) : Real.exp (1 / ((r : ℝ) + 1) * x) = Real.exp (-(0 - 1 / ((r : ℝ) + 1)) * x) := by
    congr 1
    ring
  have sheets : TameSheets H Λ (fun z : I => z.point) (fun z => z.outer) (fun r (z : I) => z.step r) :=
    { smooth := (ev 0).mono fun z hz => hz.outer_smooth
      tame := fun l s n => order n (fun z hz => (hz.outer_smooth l).slotD s) fun r hn z hz w hw => by
        rw [← pos]
        exact hz.outer l s w (hw.trans hn)
      step_smooth := (ev 0).mono fun z hz => hz.step_smooth
      step_tame := fun r' s n => order n (fun z hz => (hz.step_smooth r').slotD s) fun r hn z hz w hw => by
        rw [← pos]
        exact Good.step hz r' s w (hw.trans hn) }
  have result := step_order large sheets (j := j) (f := fun r z => z.field r) (gap := fun r z => z.gap r) M0 c0
    (fun r' => along (fun z hz t ht => hz.field_smooth r' t ht) fun r z hz t ht w hw => by
      rw [← pos]
      exact hz.field r' t ht w hw)
    (fun r' l => along (fun z hz t ht => (hz.field_smooth r' t ht).wirtBar l) fun r z hz t ht w hw => hz.anti r' l t ht w hw)
    (fun r' n => order n (fun z hz => hz.gap_smooth r') fun r hn z hz w hw => hz.gap r' w (hw.trans hn))
    ((ev 0).mono fun z hz => hz.inner_zero) ((ev 0).mono fun z hz => hz.outer_zero) ((ev 0).mono fun z hz => hz.low)
    (fun r' => order 0 (fun z hz => hz.step_smooth r') fun r _ z hz w hw => by
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)]
      exact hz.value r') N
  have all : ∀ᶠ z in H, ∀ r, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ N →
      Small (StepData.step z r) z.point w (M - ε) (Λ z) := eventually_all.mpr fun r => (result r).small (by linarith)
  obtain ⟨N', hN⟩ := eventually_antitone anti all
  exact ⟨N', fun z hz r w hw => (hN z hz r w hw).2⟩

end StepData

#print axioms step_order
#print axioms step_value
#print axioms StepData.step_payment

end Hilbert16.CleanRoom.Series

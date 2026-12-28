import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackRules
/-! # Growth of the logarithms and the gaps of the caps

Past the common start every logarithm of a member grows at least at the rate `x / C`, so a step `d` back divides it by
at least `e^{d / C}`, with the common constant of the family. The cap `y (1 - e^{-x/y})` lies below both of its
arguments and above a fixed part of the smaller one. A capped free gap read a step before a column is therefore above a
fixed part of the smaller of two quantities: its value at the column, shrunk by the exponential factor of the step,
and its value a further step back, grown by the exponential of the growth of the leading child in between.
Source: `02-flags.tex:305–336,389–404`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LeftSlack

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The cap lies below its first argument. -/
theorem cap_le_left {x y : ℝ} (hy : 0 < y) : y * (1 - Real.exp (-(x / y))) ≤ x := by
  have hy0 : y ≠ 0 := hy.ne'
  have h := Real.add_one_le_exp (-(x / y))
  have : 1 - Real.exp (-(x / y)) ≤ x / y := by linarith
  calc y * (1 - Real.exp (-(x / y))) ≤ y * (x / y) := mul_le_mul_of_nonneg_left this hy.le
    _ = x := by field_simp

/-- The cap lies below its second argument. -/
theorem cap_le_right {x y : ℝ} (hy : 0 < y) : y * (1 - Real.exp (-(x / y))) ≤ y := by
  have : 0 < Real.exp (-(x / y)) := Real.exp_pos _
  nlinarith

/-- The cap lies above a fixed part of the smaller argument. -/
theorem cap_ge_min {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (1 - Real.exp (-1)) * min x y ≤ y * (1 - Real.exp (-(x / y))) := by
  have hy0 : y ≠ 0 := hy.ne'
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    have r0 : 0 ≤ x / y := div_nonneg hx hy.le
    have r1 : x / y ≤ 1 := (div_le_one hy).mpr h
    have convex := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-1 : ℝ)) (sub_nonneg.mpr r1) r0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at convex
    have key : (1 - Real.exp (-1)) * (x / y) ≤ 1 - Real.exp (-(x / y)) := by nlinarith
    calc (1 - Real.exp (-1)) * x = y * ((1 - Real.exp (-1)) * (x / y)) := by field_simp
      _ ≤ y * (1 - Real.exp (-(x / y))) := mul_le_mul_of_nonneg_left key hy.le
  · rw [min_eq_right h]
    have r1 : 1 ≤ x / y := (one_le_div hy).mpr h
    have : Real.exp (-(x / y)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    nlinarith

/-- Past the common start a logarithm of a member read a step `s - s'` back is at most `e^{-(s - s') / B}` of its
value, with the common constant `B` of the family. -/
theorem referenceLog_back (A : ControlledPacketTests F b R ι) (i : ι) (j : Fin m) {s' s : ℝ}
    (start : (A.test i).geometry.commonStart < s') (le : s' ≤ s) :
    (A.test i).path.referenceLog j s' ≤
      Real.exp (-((s - s') / A.commonBound)) * (A.test i).path.referenceLog j s := by
  set P := (A.test i).path
  set G := (A.test i).geometry
  set C := G.constant
  have Cpos : 0 < C := G.constant_positive
  have derivAt (v : ℝ) : HasDerivAt (P.referenceLog j) (P.rate j v) v :=
    (((P.referenceLog_smooth j).differentiable (by simp)) v).hasDerivAt
  have past (v : ℝ) (hv : s' ≤ v) : (G.room true j).start < v := by
    rw [G.common_start true j]
    linarith
  have bounds (v : ℝ) (hv : s' ≤ v) : P.referenceLog j v / C ≤ P.rate j v :=
    (G.real_rate_bounds true j j v (past v hv)).1
  let f : ℝ → ℝ := fun v => P.referenceLog j v * Real.exp (-(v / C))
  have hf (v : ℝ) : HasDerivAt f
      (P.rate j v * Real.exp (-(v / C)) + P.referenceLog j v * (Real.exp (-(v / C)) * (-(1 / C)))) v := by
    have inner : HasDerivAt (fun v : ℝ => -(v / C)) (-(1 / C)) v := ((hasDerivAt_id' v).div_const C).neg
    exact (derivAt v).mul inner.exp
  have mono : MonotoneOn f (Ici s') := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici s')
    · exact fun v _ => (hf v).continuousAt.continuousWithinAt
    · exact fun v _ => (hf v).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Ici] at hv
      rw [(hf v).deriv]
      have b := bounds v (le_of_lt hv)
      have epos := Real.exp_pos (-(v / C))
      have same : P.rate j v * Real.exp (-(v / C)) + P.referenceLog j v * (Real.exp (-(v / C)) * (-(1 / C))) =
          Real.exp (-(v / C)) * (P.rate j v - P.referenceLog j v / C) := by ring
      rw [same]
      exact mul_nonneg epos.le (by linarith)
  have step : f s' ≤ f s := mono (Set.mem_Ici.mpr le_rfl) (show s ∈ Ici s' from le) le
  have e1 : 0 < Real.exp (-(s' / C)) := Real.exp_pos _
  have key : P.referenceLog j s' ≤ Real.exp (-((s - s') / C)) * P.referenceLog j s := by
    have split : Real.exp (-((s - s') / C)) = Real.exp (-(s / C)) / Real.exp (-(s' / C)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [split, div_mul_eq_mul_div, le_div_iff₀ e1]
    calc P.referenceLog j s' * Real.exp (-(s' / C)) = f s' := rfl
      _ ≤ f s := step
      _ = Real.exp (-(s / C)) * P.referenceLog j s := mul_comm _ _
  have xpos : 0 ≤ P.referenceLog j s := (lt_trans one_pos (G.reference_positive true j j s (past s le))).le
  have slower : Real.exp (-((s - s') / C)) ≤ Real.exp (-((s - s') / A.commonBound)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr le) Cpos (A.geometry_bound i)
  exact key.trans (mul_le_mul_of_nonneg_right slower xpos)

variable (P : FreePath F)

/-- A capped free gap read a step before a column lies above a fixed part of the smaller of its value at the column
shrunk by `e^{-(u - s)}` and its value a further step back grown by the exponential of the growth of the child. -/
theorem cap_gap_back {l next child : Fin k} {x₀ t : ℝ} (tpos : 0 < t) (xpos : 0 < x₀)
    (rule : ∀ z : ℂ, P.freeLog z l = P.freeLog z next + ((t : ℂ) * Complex.exp (P.freeLog z child)) *
      (1 - Complex.exp (-(((x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ))) /
        ((t : ℂ) * Complex.exp (P.freeLog z child))))))
    {s' s u : ℝ} (start : P.start < s') (le : s' ≤ s) (later : s ≤ u) :
    (1 - Real.exp (-1)) * min (Real.exp (-(u - s)) *
        (P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u))
      ((P.referenceLog (F.freeNode l) s' - P.referenceLog (F.freeNode next) s') *
        Real.exp (P.referenceLog (F.freeNode child) s - P.referenceLog (F.freeNode child) s')) ≤
    P.referenceLog (F.freeNode l) s - P.referenceLog (F.freeNode next) s := by
  have at_ (v : ℝ) (hv : P.start < v) :
      P.referenceLog (F.freeNode l) v - P.referenceLog (F.freeNode next) v =
        (t * Real.exp (P.referenceLog (F.freeNode child) v)) *
          (1 - Real.exp (-((x₀ * Real.exp (v - P.anchor)) / (t * Real.exp (P.referenceLog (F.freeNode child) v))))) := by
    rw [cap_real P hv rule]
    ring
  have ypos (v : ℝ) : 0 < t * Real.exp (P.referenceLog (F.freeNode child) v) := mul_pos tpos (Real.exp_pos _)
  have hs : P.start < s := lt_of_lt_of_le start le
  have hu : P.start < u := lt_of_lt_of_le hs later
  rw [at_ s hs, at_ u hu, at_ s' start]
  set y : ℝ → ℝ := fun v => t * Real.exp (P.referenceLog (F.freeNode child) v)
  set x : ℝ → ℝ := fun v => x₀ * Real.exp (v - P.anchor)
  have xs : x s = Real.exp (-(u - s)) * x u := by
    simp only [x]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have ys : y s = y s' * Real.exp (P.referenceLog (F.freeNode child) s - P.referenceLog (F.freeNode child) s') := by
    simp only [y]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have first : Real.exp (-(u - s)) * (y u * (1 - Real.exp (-(x u / y u)))) ≤ x s := by
    rw [xs]
    exact mul_le_mul_of_nonneg_left (cap_le_left (ypos u)) (Real.exp_pos _).le
  have second : y s' * (1 - Real.exp (-(x s' / y s'))) *
      Real.exp (P.referenceLog (F.freeNode child) s - P.referenceLog (F.freeNode child) s') ≤ y s := by
    rw [ys]
    exact mul_le_mul_of_nonneg_right (cap_le_right (ypos s')) (Real.exp_pos _).le
  have xs0 : 0 ≤ x s := (mul_pos xpos (Real.exp_pos _)).le
  calc (1 - Real.exp (-1)) * min (Real.exp (-(u - s)) * (y u * (1 - Real.exp (-(x u / y u)))))
        (y s' * (1 - Real.exp (-(x s' / y s'))) *
          Real.exp (P.referenceLog (F.freeNode child) s - P.referenceLog (F.freeNode child) s'))
      ≤ (1 - Real.exp (-1)) * min (x s) (y s) := by
        apply mul_le_mul_of_nonneg_left (min_le_min first second)
        have : Real.exp (-1) < 1 := by
          have h := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
          rwa [Real.exp_zero] at h
        linarith
    _ ≤ y s * (1 - Real.exp (-(x s / y s))) := cap_ge_min xs0 (ypos s)

#print axioms cap_ge_min
#print axioms referenceLog_back
#print axioms cap_gap_back

end Hilbert16.CleanRoom.LeftSlack

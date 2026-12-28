import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ChildIsolation.FiniteBudget
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
/-
Finite child isolation: a later band's own scale on the parent collar.

`angular_real` puts the later logarithm within the vanishing error of the path
logarithm, and the cosine is at most one, so the real part is at most
`exp(error)` times the path scale. On the parent collar the next room contains
the point. The ratio of that path scale to the parent join cost is the parent
rate times `exp` of the negative reference gap.

A free node has one logarithm on every determination. The contour hierarchy
therefore bounds that free band's own real part on an earlier collar by the
vanishing error times the earlier join cost. A logarithm gap of size at most
one perturbs that real part by twice the gap times the scale modulus.
Source: 03-separation.tex:1092–1104.
-/
noncomputable section

namespace Hilbert16.ChildIsolation

open Set
open Hilbert16.Blueprint

/-- The real part of a band scale is at most the path scale times `exp(error)`. -/
theorem scale_re_le_exp_error_mul_path_scale {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j i : Fin m) (z : ℂ)
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    ((G.determination sign j).scale i z).re ≤
      Real.exp (G.error.value z.re) * P.scale i z.re := by
  have hreal := G.angular_real sign j i z hji hz
  have hupper : ((G.determination sign j).logarithm i z).re ≤
      P.referenceLog i z.re + G.error.value z.re := by
    linarith [(abs_le.mp hreal).2]
  rw [BandDetermination.scale, Complex.exp_re]
  calc Real.exp (((G.determination sign j).logarithm i z).re) *
        Real.cos (((G.determination sign j).logarithm i z).im)
      ≤ Real.exp (((G.determination sign j).logarithm i z).re) * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.exp_pos _).le
    _ = Real.exp (((G.determination sign j).logarithm i z).re) := mul_one _
    _ ≤ Real.exp (P.referenceLog i z.re + G.error.value z.re) :=
        Real.exp_le_exp.mpr hupper
    _ = Real.exp (G.error.value z.re) * Real.exp (P.referenceLog i z.re) := by
        rw [Real.exp_add, mul_comm]
    _ = Real.exp (G.error.value z.re) * P.scale i z.re := by rw [FreePath.scale]

/-- A point of the level-`j` collar lies in the next band, whose own scale
obeys the same path-scale bound. -/
theorem next_scale_re_on_parent_collar {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (h : j.val + 1 < m) (z : ℂ) (hz : z ∈ (G.room sign j).collar) :
    ((G.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z).re ≤
      Real.exp (G.error.value z.re) * P.scale ⟨j.val + 1, h⟩ z.re := by
  have hdom : z ∈ (G.room sign ⟨j.val + 1, h⟩).domain :=
    G.fringe_overlap sign j h (BandRoom.collar_subset_fringe _ hz)
  exact scale_re_le_exp_error_mul_path_scale G sign ⟨j.val + 1, h⟩ ⟨j.val + 1, h⟩ z
    le_rfl hdom

/-- The next path scale over the current join cost is the current rate times
the exponential of the negative reference gap. -/
theorem later_path_scale_div_joinCost {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j i : Fin m) (u : ℝ) :
    P.scale i u / P.joinCost j u =
      P.rate j u * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) := by
  rw [FreePath.joinCost]
  have hmul : Real.exp (P.referenceLog i u) * Real.exp (-P.referenceLog j u) =
      Real.exp (P.referenceLog i u - P.referenceLog j u) := by
    rw [← Real.exp_add]
    ring_nf
  calc P.scale i u / (P.scale j u / P.rate j u)
      = P.scale i u * P.rate j u / P.scale j u := by
        rw [div_div_eq_mul_div]
    _ = Real.exp (P.referenceLog i u) * P.rate j u /
          Real.exp (P.referenceLog j u) := by
        rw [FreePath.scale, FreePath.scale]
    _ = Real.exp (P.referenceLog i u) * P.rate j u * Real.exp (-P.referenceLog j u) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
    _ = P.rate j u * (Real.exp (P.referenceLog i u) * Real.exp (-P.referenceLog j u)) := by
        ring
    _ = P.rate j u * Real.exp (P.referenceLog i u - P.referenceLog j u) := by
        rw [hmul]
    _ = P.rate j u * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) := by
        congr 1
        ring_nf

/-- A free node has the same scale on every room that contains the point. -/
theorem free_scale_on_common_domain {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j i : Fin m)
    (l : Fin k) (z : ℂ) (hj : z ∈ (G.room sign j).domain)
    (hi : z ∈ (G.room sign i).domain) :
    (G.determination sign j).scale (F.freeNode l) z =
      (G.determination sign i).scale (F.freeNode l) z := by
  simp only [BandDetermination.scale,
    (G.determination sign j).free_identity z (G.domain_inside sign j hj) l,
    (G.determination sign i).free_identity z (G.domain_inside sign i hi) l]

/-- On a parent collar, a later free band's own real part is at most the
vanishing error times the parent join cost. -/
theorem free_node_scale_re_le_error_joinCost {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (l : Fin k) (hji : j < F.freeNode l) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar)
    (hroom : z ∈ (G.room sign (F.freeNode l)).domain) :
    |((G.determination sign (F.freeNode l)).scale (F.freeNode l) z).re| ≤
      G.error.value z.re * P.joinCost j z.re := by
  have hscale := free_scale_on_common_domain G sign j (F.freeNode l) l z hz.1 hroom
  rw [← hscale]
  exact G.later_join_cost sign j (F.freeNode l) z hji hz

/-- If the next index is free, its own real part on the parent collar is at
most the vanishing error times the parent join cost. -/
theorem free_next_scale_re_le_error_joinCost {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m)
    (h : j.val + 1 < m) (l : Fin k) (hl : ⟨j.val + 1, h⟩ = F.freeNode l)
    (z : ℂ) (hz : z ∈ (G.room sign j).collar) :
    |((G.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z).re| ≤
      G.error.value z.re * P.joinCost j z.re := by
  have hji : j < F.freeNode l := by
    rw [← hl, Fin.lt_def]
    exact Nat.lt_succ_self j.val
  have hroom : z ∈ (G.room sign (F.freeNode l)).domain := by
    rw [← hl]
    exact G.fringe_overlap sign j h (BandRoom.collar_subset_fringe _ hz)
  have hbound := free_node_scale_re_le_error_joinCost G sign j l hji z hz hroom
  rw [← hl] at hbound
  exact hbound

/-- The modulus of a band scale is at most the path scale times `exp(error)`. -/
theorem scale_norm_le_exp_error_mul_path_scale {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j i : Fin m) (z : ℂ)
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    ‖(G.determination sign j).scale i z‖ ≤
      Real.exp (G.error.value z.re) * P.scale i z.re := by
  have hreal := G.angular_real sign j i z hji hz
  have hupper : ((G.determination sign j).logarithm i z).re ≤
      P.referenceLog i z.re + G.error.value z.re := by
    linarith [(abs_le.mp hreal).2]
  rw [BandDetermination.scale, Complex.norm_exp]
  calc Real.exp (((G.determination sign j).logarithm i z).re)
      ≤ Real.exp (P.referenceLog i z.re + G.error.value z.re) :=
        Real.exp_le_exp.mpr hupper
    _ = Real.exp (G.error.value z.re) * Real.exp (P.referenceLog i z.re) := by
        rw [Real.exp_add, mul_comm]
    _ = Real.exp (G.error.value z.re) * P.scale i z.re := by rw [FreePath.scale]

/-- Moving a logarithm by at most `δ ≤ 1` changes the scale's real part by at
most twice `δ` times the original modulus. -/
theorem scale_re_le_of_close_log (logP logC : ℂ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hclose : ‖logC - logP‖ ≤ δ) :
    (Complex.exp logC).re ≤
      |(Complex.exp logP).re| + 2 * δ * ‖Complex.exp logP‖ := by
  set w := logC - logP with hwdef
  have hw1 : ‖w‖ ≤ 1 := hclose.trans hδ1
  have hsum : logP + w = logC := by
    rw [hwdef]
    ring
  have hprod : Complex.exp logC = Complex.exp logP * Complex.exp w := by
    rw [← hsum, Complex.exp_add]
  have hsplit : Complex.exp logC =
      Complex.exp logP + Complex.exp logP * (Complex.exp w - 1) := by
    rw [hprod, mul_sub, mul_one]
    ring
  rw [hsplit, Complex.add_re]
  refine add_le_add (le_abs_self _) ?_
  have hre : (Complex.exp logP * (Complex.exp w - 1)).re ≤
      ‖Complex.exp logP * (Complex.exp w - 1)‖ :=
    le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
  have hlip : ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le hw1
  calc (Complex.exp logP * (Complex.exp w - 1)).re
      ≤ ‖Complex.exp logP * (Complex.exp w - 1)‖ := hre
    _ = ‖Complex.exp logP‖ * ‖Complex.exp w - 1‖ := by rw [norm_mul]
    _ ≤ ‖Complex.exp logP‖ * (2 * ‖w‖) :=
        mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
    _ ≤ ‖Complex.exp logP‖ * (2 * δ) := by
        have htwo : (0 : ℝ) ≤ 2 := by norm_num
        have _ : 0 ≤ 2 * δ := mul_nonneg htwo hδ0
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left hclose htwo
    _ = 2 * δ * ‖Complex.exp logP‖ := by ring

/-- A later band's own real part stays within a small logarithm gap of the
parent contour hierarchy. -/
theorem child_scale_re_le_parent_of_log_gap {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j i : Fin m)
    (hji : j < i) (z : ℂ) (hz : z ∈ (G.room sign j).collar)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hgap : ‖(G.determination sign i).logarithm i z -
        (G.determination sign j).logarithm i z‖ ≤ δ) :
    ((G.determination sign i).scale i z).re ≤
      G.error.value z.re * P.joinCost j z.re +
        2 * δ * Real.exp (G.error.value z.re) * P.scale i z.re := by
  have hparent := G.later_join_cost sign j i z hji hz
  have hclose := scale_re_le_of_close_log
    ((G.determination sign j).logarithm i z)
    ((G.determination sign i).logarithm i z) hδ0 hδ1 hgap
  have hnorm := scale_norm_le_exp_error_mul_path_scale G sign j i z hji.le hz.1
  have hstep : 2 * δ * ‖(G.determination sign j).scale i z‖ ≤
      2 * δ * (Real.exp (G.error.value z.re) * P.scale i z.re) :=
    mul_le_mul_of_nonneg_left hnorm (by nlinarith)
  calc ((G.determination sign i).scale i z).re
      ≤ |(Complex.exp ((G.determination sign j).logarithm i z)).re| +
          2 * δ * ‖Complex.exp ((G.determination sign j).logarithm i z)‖ := hclose
    _ = |((G.determination sign j).scale i z).re| +
          2 * δ * ‖(G.determination sign j).scale i z‖ := by
        rw [BandDetermination.scale]
    _ ≤ G.error.value z.re * P.joinCost j z.re +
          2 * δ * ‖(G.determination sign j).scale i z‖ :=
        add_le_add hparent le_rfl
    _ ≤ G.error.value z.re * P.joinCost j z.re +
          2 * δ * (Real.exp (G.error.value z.re) * P.scale i z.re) :=
        add_le_add le_rfl hstep
    _ = G.error.value z.re * P.joinCost j z.re +
          2 * δ * Real.exp (G.error.value z.re) * P.scale i z.re := by ring

#print axioms scale_re_le_exp_error_mul_path_scale
#print axioms next_scale_re_on_parent_collar
#print axioms later_path_scale_div_joinCost
#print axioms free_scale_on_common_domain
#print axioms free_node_scale_re_le_error_joinCost
#print axioms free_next_scale_re_le_error_joinCost
#print axioms scale_norm_le_exp_error_mul_path_scale
#print axioms scale_re_le_of_close_log
#print axioms child_scale_re_le_parent_of_log_gap

end Hilbert16.ChildIsolation

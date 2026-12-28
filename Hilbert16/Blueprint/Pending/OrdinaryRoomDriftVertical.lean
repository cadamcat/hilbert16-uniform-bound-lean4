import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Vertical drift of a family whose ordinary derivatives are bounded below the rooms -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Increment bound along a vertical segment. If a function is complex differentiable at every
point of the segment `x + i·s·y` (`s ∈ [0, 1]`) and its derivative there has norm at most `D`, then
its increment between the two endpoints of the segment is at most `D` times the height `|y|`. -/
private theorem vertical_increment_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (x y D : ℝ)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℂ f ((x : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I))
    (hD' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv f ((x : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I)‖ ≤ D) :
    ‖f ((x : ℂ) + ((1 * y : ℝ) : ℂ) * Complex.I) - f ((x : ℂ) + ((0 * y : ℝ) : ℂ) * Complex.I)‖ ≤
      D * |y| := by
  set g : ℝ → E := fun s => f ((x : ℂ) + ((s * y : ℝ) : ℂ) * Complex.I) with hg
  have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g
      ((((y : ℝ) : ℂ) * Complex.I) • deriv f ((x : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => s * y) y t := by
      simpa using (hasDerivAt_id t).mul_const y
    have h2 : HasDerivAt (fun s : ℝ => ((s * y : ℝ) : ℂ)) ((y : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
    have hl : HasDerivAt (fun s : ℝ => (x : ℂ) + ((s * y : ℝ) : ℂ) * Complex.I)
        (((y : ℝ) : ℂ) * Complex.I) t :=
      (h2.mul_const Complex.I).const_add (x : ℂ)
    exact HasDerivAt.scomp t (hf t ht).hasDerivAt hl
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv g t‖ ≤ D * |y| := by
    intro t ht
    rw [(hgd t ht).deriv, norm_smul]
    have hn : ‖((y : ℝ) : ℂ) * Complex.I‖ = |y| := by simp
    rw [hn, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hD' t ht) (abs_nonneg y)
  have hdiffg : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ g t :=
    fun t ht => (hgd t ht).differentiableAt
  have key := Convex.norm_image_sub_le_of_norm_deriv_le hdiffg hbound (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  rwa [sub_zero, norm_one, mul_one] at key

/- Proof sketch. Take `C := D`. Fix `i sign j z` with `z` in the room and `|z.im| ≤ 1`; write
`x := z.re`, `y := z.im` and `γ t := (x : ℂ) + ((t * y : ℝ) : ℂ) * Complex.I`, so `γ 0 = x` and
`γ 1 = z` (`Complex.re_add_im`). By `hD` every `γ t`, `t ∈ [0, 1]`, lies in the ordinary domain,
where the value is analytic (`(test i).ordinary.holomorphic`), hence differentiable at `γ t`. The
segment `segment ℝ (x : ℂ) z` is `γ '' [0, 1]` (`segment_eq_image_lineMap`), and on it
`‖deriv f‖ ≤ D`, so the mean value inequality (`Convex.norm_image_sub_le_of_norm_deriv_le` with
`convex_segment`) gives `‖f z - f x‖ ≤ D * ‖z - x‖ = D * |y|`. Finally
`f x = fun l => ((test i).ordinary.real_reference x l : ℂ)` by `real_agreement` at `x` (`γ 0 = x`
lies in the domain).
source: 04-calculus.tex:49–52,780–783 (first-order Taylor error on the forward domain).
constants: C = D. -/
/-- Vertical drift on the rooms follows from one bound for the ordinary derivatives on the vertical
segments from the real axis to the room points of the forward ranges within unit height, when those
segments lie in the ordinary domains.
Source: 04-calculus.tex:49–52,780–783. -/
theorem OrdinaryRoomDrift.of_vertical_deriv {R : PacketRequest m n k b} {ι : Type}
    (test : ι → PacketTest F n b R) (D : ℝ)
    (hD : ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((test i).geometry.room sign j).domain → (test i).workingAnchor - R.backstep ≤ z.re →
      |z.im| ≤ 1 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I ∈ (test i).ordinary.domain ∧
          ‖deriv (test i).ordinary.value ((z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I)‖ ≤ D) :
    OrdinaryRoomDrift test := by
  unfold OrdinaryRoomDrift
  refine ⟨D, fun i sign j z hz hf hzim => ?_⟩
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I ∈ (test i).ordinary.domain :=
    fun t ht => (hD i sign j z hz hf hzim t ht).1
  have hbd := vertical_increment_le (test i).ordinary.value z.re z.im D
    (fun t ht => ((test i).ordinary.holomorphic _ (hmem t ht)).differentiableAt)
    (fun t ht => (hD i sign j z hz hf hzim t ht).2)
  have h1 : (z.re : ℂ) + ((1 * z.im : ℝ) : ℂ) * Complex.I = z := by
    rw [one_mul]
    exact Complex.re_add_im z
  have h0 : (z.re : ℂ) + ((0 * z.im : ℝ) : ℂ) * Complex.I = (z.re : ℂ) := by
    simp
  rw [h1, h0] at hbd
  have hzre : (z.re : ℂ) ∈ (test i).ordinary.domain := by
    have h := hmem 0 (Set.left_mem_Icc.2 zero_le_one)
    rwa [h0] at h
  rw [(test i).ordinary.real_agreement z.re hzre] at hbd
  exact hbd

end Hilbert16.Blueprint

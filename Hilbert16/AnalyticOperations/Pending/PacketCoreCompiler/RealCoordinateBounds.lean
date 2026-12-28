import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentAdmission
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RemainderGrowth
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-! # Real coordinate jets and multilinear operator bounds -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Filter
open scoped Topology BigOperators

variable {d p : ℕ}

/-- The actual real or imaginary unit direction of an independent slot. -/
def realSlotDirection (a : ComplexDerivativeSlot d) : ComplexSpace d :=
  Pi.single a.1 (if a.2 then Complex.I else 1)

/-- Real coordinates of a complex vector in the independent slot basis. -/
def realSlotCoefficient (v : ComplexSpace d) (a : ComplexDerivativeSlot d) : ℝ :=
  if a.2 then (v a.1).im else (v a.1).re

/-- Each real coordinate is bounded by the norm of the actual vector. -/
theorem norm_realSlotCoefficient_le (v : ComplexSpace d) (a : ComplexDerivativeSlot d) :
    ‖realSlotCoefficient v a‖ ≤ ‖v‖ := by
  rcases a with ⟨j, b⟩
  cases b
  · exact (Complex.abs_re_le_norm (v j)).trans (norm_le_pi_norm v j)
  · exact (Complex.abs_im_le_norm (v j)).trans (norm_le_pi_norm v j)

/-- Real and imaginary coordinates reconstruct the same complex vector. -/
theorem sum_realSlotCoefficient (v : ComplexSpace d) :
    (∑ a : ComplexDerivativeSlot d, realSlotCoefficient v a • realSlotDirection a) = v := by
  classical
  ext j
  simp [Fintype.sum_prod_type, realSlotCoefficient, realSlotDirection, Pi.single_apply,
    Complex.real_smul, Complex.re_add_im, add_comm, Finset.sum_add_distrib]

/-- Ordered independent coordinate words give the corresponding real
multilinear derivative, with no holomorphy assumption on the raw map. -/
theorem complexIndependentJet_ofFn {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : ComplexSpace d} (hx : x ∈ U)
    (color : Fin p → ComplexDerivativeSlot d) :
    complexIndependentJet (List.ofFn color) f x =
      iteratedFDeriv ℝ p f x (fun q => realSlotDirection (color q)) := by
  induction p generalizing x with
  | zero => simp [complexIndependentJet]
  | succ p ih =>
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ p f) x :=
      (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top p)
    have hev : complexIndependentJet (List.ofFn (fun q : Fin p => color q.succ)) f =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ p f y (fun q => realSlotDirection (color q.succ)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy (fun q => color q.succ)
    rw [List.ofFn_succ]
    simp only [complexIndependentJet]
    rw [hev.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply hdiff]
    rfl

/-- Bounds on every finite coloring of real coordinate directions control
the full multilinear operator norm, including zero orders and dimensions. -/
theorem multilinear_norm_le_real_coordinates {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : ContinuousMultilinearMap ℝ (fun _ : Fin p => ComplexSpace d) G)
    {B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ color : Fin p → ComplexDerivativeSlot d,
      ‖L (fun q => realSlotDirection (color q))‖ ≤ B) :
    ‖L‖ ≤ (2 * (d : ℝ)) ^ p * B := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have hm : m = fun q => ∑ a : ComplexDerivativeSlot d,
      realSlotCoefficient (m q) a • realSlotDirection a := by
    funext q
    exact (sum_realSlotCoefficient (m q)).symm
  have hexpand : L m = ∑ color : Fin p → ComplexDerivativeSlot d,
      (∏ q : Fin p, realSlotCoefficient (m q) (color q)) •
        L (fun q => realSlotDirection (color q)) := by
    calc
      L m = L (fun q => ∑ a : ComplexDerivativeSlot d,
          realSlotCoefficient (m q) a • realSlotDirection a) := congrArg L hm
      _ = ∑ color : Fin p → ComplexDerivativeSlot d,
          L (fun q => realSlotCoefficient (m q) (color q) • realSlotDirection (color q)) :=
        L.toMultilinearMap.map_sum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro color _
        exact L.toMultilinearMap.map_smul_univ _ _
  rw [hexpand]
  calc
    _ ≤ ∑ color : Fin p → ComplexDerivativeSlot d,
        ‖(∏ q : Fin p, realSlotCoefficient (m q) (color q)) •
          L (fun q => realSlotDirection (color q))‖ := norm_sum_le _ _
    _ ≤ ∑ _color : Fin p → ComplexDerivativeSlot d, (∏ q : Fin p, ‖m q‖) * B := by
      apply Finset.sum_le_sum
      intro color _
      rw [norm_smul, norm_prod]
      exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun q _ => norm_realSlotCoefficient_le (m q) (color q))) (hL color)
        (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
      ring

/-- A finite list of scalar independent coordinate-jet bounds controls
its full real derivative operator norm. -/
theorem norm_iteratedFDeriv_le_coordinate_jets {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {x : ComplexSpace d} (hx : x ∈ U) (p : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hjets : ∀ color : Fin p → ComplexDerivativeSlot d,
      ‖complexIndependentJet (List.ofFn color) f x‖ ≤ B) :
    ‖iteratedFDeriv ℝ p f x‖ ≤ (2 * (d : ℝ)) ^ p * B := by
  apply multilinear_norm_le_real_coordinates _ hB
  intro color
  rw [← complexIndependentJet_ofFn hU hf hx color]
  exact hjets color

end Hilbert16.AnalyticOperations

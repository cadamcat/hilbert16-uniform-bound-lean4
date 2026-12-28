import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FamilyGoodSlopes
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SeamDerivativeSupport
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SeamDerivatives
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SeamValues
/-!
# One logarithmic derivative bound for the actual seam rules

The original common phase controls and the actual smooth-width bounds
control both directional derivatives of the selected cutoff. One finite
comparison threshold and one exponent serve all original collar points.
Source: 03-separation.tex:270–294,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint
open scoped Topology

private theorem exp_prefactor_bound {K L : ℝ} (hK : 0 < K) (hL : 1 ≤ L) (c : ℝ) :
    K * Real.exp (c * L) ≤ Real.exp ((|Real.log K| + c) * L) := by
  rw [show K * Real.exp (c * L) = Real.exp (Real.log K + c * L) by
    rw [Real.exp_add, Real.exp_log hK]]
  apply Real.exp_le_exp.mpr
  nlinarith [le_abs_self (Real.log K), abs_nonneg (Real.log K)]

/-- The actual upper-half cutoff has one common logarithmic derivative
exponent, independently of the member, side, band and original collar point. -/
theorem leaf_family_seam_derivative_bounds {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b}
    (A : ControlledPacketTests F b R ℕ) (U : UniformFamilyControls A)
    (phase : UniformHorizontalPhase A) (dw : ℝ) (hdw : 0 < dw)
    (w : ℕ → Fin m → ℝ → ℝ) (hw : ∀ q j, ContDiff ℝ (⊤ : ℕ∞) (w q j))
    (hwidth : ∀ q sign j u, ((A.test q).geometry.room sign j).start < u →
      0 < w q j u ∧
      |deriv (w q j) u| ≤ Real.exp (dw * (A.test q).path.referenceLog j u) ∧
      1 / w q j u ≤ Real.exp (dw * (A.test q).path.referenceLog j u))
    (rule : ∀ q sign j, SeamCutoff ((A.test q).geometry.room sign j).collar)
    (literal : ∀ q sign j, (rule q sign j).value = leafSeamValue sign
      (fun u => ((A.test q).geometry.room sign j).good u + w q j u / 4)
      (fun u => w q j u / 2)) :
    ∃ (H : RateThreshold m) (d : ℝ), 0 < d ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign j z, z ∈ ((A.test q).geometry.room sign j).collar →
        H.Ready (A.test q).path z.re →
        ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
        logPlusNorm (fderiv ℝ (rule q sign j).value z direction) ≤
          d * (A.test q).path.referenceLog j z.re := by
  obtain ⟨H, dg, hdg, hH, hgood⟩ := leaf_family_good_slopes A U phase
  obtain ⟨M₀, hM₀, hM⟩ := leaf_transition_deriv_bounded
  let M := M₀ + 1
  have hMpos : 0 < M := by dsimp [M]; linarith
  have hMbound : ∀ t, |deriv Real.smoothTransition t| ≤ M := fun t => by
    have := hM t
    dsimp [M]
    linarith
  let t := max dg dw
  have ht : 0 < t := hdg.trans_le (le_max_left _ _)
  let d := |Real.log (8 * M)| + 2 * t + 1
  refine ⟨H, d, by dsimp [d]; positivity, hH, ?_⟩
  intro q sign j z hz hready direction hdir
  let B := (A.test q).geometry.room sign j
  let g : ℝ → ℝ := fun u => B.good u + w q j u / 4
  let v : ℝ → ℝ := fun u => w q j u / 2
  let L := (A.test q).path.referenceLog j z.re
  let E := Real.exp (t * L)
  have hL : 1 ≤ L := ((A.test q).geometry.reference_positive sign j j z.re hz.1.1).le
  have hL0 : 0 ≤ L := by linarith
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg ht.le hL0)
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Ioi B.start) :=
    B.smooth_good.add ((hw q j).div_const 4).contDiffOn
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Ioi B.start) := ((hw q j).div_const 2).contDiffOn
  have hvpos : ∀ u, B.start < u → 0 < v u := fun u hu => half_pos (hwidth q sign j u hu).1
  have hgood' : |deriv B.good z.re| ≤ E :=
    (hgood q sign j z.re hz.1.1 hready).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0))
  have hw' : |deriv (w q j) z.re| ≤ E :=
    (hwidth q sign j z.re hz.1.1).2.1.trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hL0))
  have hi : 1 / w q j z.re ≤ E :=
    (hwidth q sign j z.re hz.1.1).2.2.trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hL0))
  have hgd : deriv g z.re = deriv B.good z.re + deriv (w q j) z.re / 4 := by
    exact (((B.smooth_good.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds hz.1.1)).hasDerivAt.add
      (((hw q j).differentiable (by simp) z.re).hasDerivAt.div_const 4)).deriv
  have hgbound : |deriv g z.re| ≤ 2 * E := by
    rw [hgd]
    have hsum := abs_add_le (deriv B.good z.re) (deriv (w q j) z.re / 4)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hsum
    linarith [abs_nonneg (deriv (w q j) z.re)]
  have hvbound : |deriv v z.re| ≤ E := by
    rw [show deriv v z.re = deriv (w q j) z.re / 2 by dsimp [v]; rw [deriv_div_const]]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (deriv (w q j) z.re)]
  have hvInv : 1 / v z.re ≤ 2 * E := by
    have heq : 1 / v z.re = 2 * (1 / w q j z.re) := by dsimp [v]; ring
    rw [heq]
    linarith
  have hscalar : M * (1 + |deriv g z.re| + |deriv v z.re|) / v z.re ≤
      (8 * M) * Real.exp ((2 * t) * L) := by
    have hsum : 1 + |deriv g z.re| + |deriv v z.re| ≤ 4 * E := by linarith
    have hmul := mul_le_mul
      (mul_le_mul_of_nonneg_left hsum hMpos.le) hvInv
      (one_div_nonneg.mpr (hvpos z.re hz.1.1).le)
      (mul_nonneg hMpos.le (by linarith : 0 ≤ 4 * E))
    calc
      _ = (M * (1 + |deriv g z.re| + |deriv v z.re|)) * (1 / v z.re) := by ring
      _ ≤ (M * (4 * E)) * (2 * E) := hmul
      _ = (8 * M) * Real.exp ((2 * t) * L) := by
        calc
          _ = (8 * M) * (Real.exp (t * L) * Real.exp (t * L)) := by dsimp [E]; ring
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hfinal : M * (1 + |deriv g z.re| + |deriv v z.re|) / v z.re ≤ Real.exp (d * L) := by
    refine hscalar.trans ((exp_prefactor_bound (by linarith : 0 < 8 * M) hL (2 * t)).trans ?_)
    apply Real.exp_le_exp.mpr
    dsimp [d]
    nlinarith
  have hmax : max 1 (M * (1 + |deriv g z.re| + |deriv v z.re|) / v z.re) ≤ Real.exp (d * L) := by
    apply max_le _ hfinal
    exact Real.one_le_exp (mul_nonneg (by dsimp [d]; positivity) hL0)
  rw [literal]
  exact (leaf_seam_directional_log_bound_tight hMpos.le hMbound hg hv hvpos hz.1.1 hdir).trans
    (by have hlog := Real.log_le_log (by positivity : (0 : ℝ) < max 1
        (M * (1 + |deriv g z.re| + |deriv v z.re|) / v z.re)) hmax
        simpa only [Real.log_exp] using hlog)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies

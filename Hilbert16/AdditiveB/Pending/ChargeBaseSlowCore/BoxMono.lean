import Hilbert16.AdditiveB.ChargeCoreFraction
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Monotonicity of the bounded boxes and charge rooms -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Larger radii give a larger bounded box. -/
theorem additiveBBoundedBox_mono (S : AdditiveBSpec) {r r' σ σ' ρ ρ' : ℝ} (hr : r ≤ r') (hσ : σ ≤ σ')
    (hρ : ρ ≤ ρ') : additiveBBoundedBox S r σ ρ ⊆ additiveBBoundedBox S r' σ' ρ' := by
  intro y hy
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hy
  exact ⟨h1.trans_le hr, h2.trans_le hr, h3.trans_le hr, h4.trans_le hr, h5.trans_le hσ, h6.trans_le hρ⟩

/-- Larger radii give a larger charge room. -/
theorem additiveBChargeRoom_mono {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    {r r' σ σ' ρ ρ' : ℝ} (hr : r ≤ r') (hσ : σ ≤ σ') (hρ : ρ ≤ ρ') :
    additiveBChargeRoom C r σ ρ ⊆ additiveBChargeRoom C r' σ' ρ' :=
  fun _ hw => additiveBBoundedBox_mono S hr hσ hρ hw

/-- The complexified bounded-point map is additive. -/
theorem additiveBComplexBounded_add {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (w v : ComplexSpace a) :
    additiveBComplexBounded C (w + v) =
      additiveBComplexBounded C w + additiveBComplexBounded C v := by
  unfold additiveBComplexBounded
  have hre : (fun j : Fin a => ((w + v) j).re) =
      (fun j => (w j).re) + (fun j => (v j).re) := by
    ext j; simp
  have him : (fun j : Fin a => ((w + v) j).im) =
      (fun j => (w j).im) + (fun j => (v j).im) := by
    ext j; simp
  rw [hre, him, C.layout.map_add, C.layout.map_add]
  ext <;> simp [complexify] <;> ring

/-- The complexified bounded-point map is `ℂ`-homogeneous. -/
theorem additiveBComplexBounded_smul {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (z : ℂ) (w : ComplexSpace a) :
    additiveBComplexBounded C (z • w) = z • additiveBComplexBounded C w := by
  unfold additiveBComplexBounded
  have hre : (fun j : Fin a => ((z • w) j).re) =
      z.re • (fun j => (w j).re) - z.im • (fun j => (w j).im) := by
    ext j; simp [smul_eq_mul]
  have him : (fun j : Fin a => ((z • w) j).im) =
      z.im • (fun j => (w j).re) + z.re • (fun j => (w j).im) := by
    ext j; simp [smul_eq_mul]; ring
  rw [hre, him, C.layout.map_sub, C.layout.map_smul, C.layout.map_smul,
    C.layout.map_add, C.layout.map_smul, C.layout.map_smul]
  ext <;> apply Complex.ext <;>
    simp [complexify, smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring

/-- The complexified bounded-point map is analytic. -/
theorem additiveBComplexBounded_analytic {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) :
    AnalyticOnNhd ℂ (additiveBComplexBounded C) Set.univ := by
  classical
  let B : ComplexSpace a →ₗ[ℂ] AdditiveBBoundedPoint S :=
    { toFun := additiveBComplexBounded C
      map_add' := additiveBComplexBounded_add C
      map_smul' := additiveBComplexBounded_smul C }
  let L : ComplexSpace a →L[ℂ] AdditiveBBoundedPoint S :=
    ⟨B, B.continuous_of_finiteDimensional⟩
  change AnalyticOnNhd ℂ B Set.univ
  exact L.analyticOnNhd _

/-- The bounded box is open. -/
theorem additiveBBoundedBox_isOpen (S : AdditiveBSpec) (r σ ρ : ℝ) : IsOpen (additiveBBoundedBox S r σ ρ) := by
  unfold additiveBBoundedBox
  refine (isOpen_lt (by fun_prop) continuous_const).and ((isOpen_lt (by fun_prop) continuous_const).and
    ((isOpen_lt (by fun_prop) continuous_const).and ((isOpen_lt (by fun_prop) continuous_const).and
      ((isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const)))))

/-- The charge room is open. -/
theorem additiveBChargeRoom_isOpen {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    (r σ ρ : ℝ) : IsOpen (additiveBChargeRoom C r σ ρ) :=
  (continuousOn_univ.mp (additiveBComplexBounded_analytic C).continuousOn).isOpen_preimage _
    (additiveBBoundedBox_isOpen S r σ ρ)

end Hilbert16.AdditiveB

import Hilbert16.AdditivePrimitives.Holomorphy
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Conjugation of holomorphic functions of several variables

If `f` is holomorphic on an open set of `ℂ^n`, then `z ↦ conj (f (conj z))`
is holomorphic on the conjugate set. Hence every bounded holomorphic field has
a real-symmetric version on the intersection of its domain with the conjugate
domain, with the same bound, agreeing with the field at real points.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Filter Asymptotics Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Topology ComplexConjugate

variable {n : ℕ}

/-- Coordinatewise conjugation. -/
def conjV (z : ComplexSpace n) : ComplexSpace n := fun i => conj (z i)

@[simp] theorem conjV_conjV (z : ComplexSpace n) : conjV (conjV z) = z := by
  funext i; simp [conjV]

theorem conjV_add (z w : ComplexSpace n) : conjV (z + w) = conjV z + conjV w := by
  funext i; simp [conjV]

theorem conjV_smul (c : ℂ) (z : ComplexSpace n) : conjV (c • z) = conj c • conjV z := by
  funext i; simp [conjV]

theorem norm_conjV (z : ComplexSpace n) : ‖conjV z‖ = ‖z‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => by
      simpa [conjV] using norm_le_pi_norm z i
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg (conjV z))).mpr fun i => by
      simpa [conjV] using norm_le_pi_norm (conjV z) i

theorem continuous_conjV : Continuous (conjV : ComplexSpace n → ComplexSpace n) :=
  continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)

theorem conjV_complexify (x : Space n) : conjV (complexify x) = complexify x := by
  funext i; simp [conjV, complexify]

/-- The conjugated derivative. -/
def conjCLM (D : ComplexSpace n →L[ℂ] ℂ) : ComplexSpace n →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun h => conj (D (conjV h))
      map_add' := fun h k => by simp [conjV_add]
      map_smul' := fun c h => by simp [conjV_smul] }
    ‖D‖ (fun h => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.norm_conj]
      calc ‖D (conjV h)‖ ≤ ‖D‖ * ‖conjV h‖ := D.le_opNorm _
        _ = ‖D‖ * ‖h‖ := by rw [norm_conjV])

theorem conj_hasFDerivAt {f : ComplexSpace n → ℂ} {D : ComplexSpace n →L[ℂ] ℂ}
    {z : ComplexSpace n} (hf : HasFDerivAt f D (conjV z)) :
    HasFDerivAt (fun w => conj (f (conjV w))) (conjCLM D) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  have htend : Tendsto (conjV : ComplexSpace n → ComplexSpace n) (𝓝 0) (𝓝 0) := by
    have := continuous_conjV.tendsto (0 : ComplexSpace n)
    have h0 : conjV (0 : ComplexSpace n) = 0 := by funext; simp [conjV]
    rwa [h0] at this
  have h1 := hf.comp_tendsto htend
  refine IsLittleO.of_norm_norm ?_
  have h2 := h1.norm_norm
  refine (h2.congr' ?_ ?_)
  · filter_upwards with h
    simp only [Function.comp_apply, conjV_add, conjCLM, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Complex.norm_conj]
    simp [map_sub]
  · filter_upwards with h
    simp [norm_conjV]

/-- Conjugation preserves holomorphy on open sets. -/
theorem analyticOnNhd_conj_conj {f : ComplexSpace n → ℂ} {D : Set (ComplexSpace n)}
    (hD : IsOpen D) (hf : AnalyticOnNhd ℂ f D) :
    AnalyticOnNhd ℂ (fun w => conj (f (conjV w))) (conjV ⁻¹' D) := by
  apply analyticOnNhd_of_differentiableOn_complexSpace (hD.preimage continuous_conjV)
  intro z hz
  exact (conj_hasFDerivAt (hf _ hz).differentiableAt.hasFDerivAt).differentiableAt.differentiableWithinAt

/-- The real-symmetric version of a bounded holomorphic field. -/
def symmField (F : BoundedAnalyticField n) : BoundedAnalyticField n where
  domain := F.domain ∩ conjV ⁻¹' F.domain
  domain_open := F.domain_open.inter (F.domain_open.preimage continuous_conjV)
  value := fun z => (F.value z + conj (F.value (conjV z))) / 2
  analytic := by
    intro z hz
    have h1 := F.analytic z hz.1
    have h2 := analyticOnNhd_conj_conj F.domain_open F.analytic z hz.2
    exact (h1.add h2).div_const
  bound := F.bound
  bound_positive := F.bound_positive
  bounded := by
    intro z hz
    have h1 := F.bounded z hz.1
    have h2 := F.bounded _ hz.2
    calc ‖(F.value z + conj (F.value (conjV z))) / 2‖
        ≤ (‖F.value z‖ + ‖conj (F.value (conjV z))‖) / 2 := by
          rw [norm_div, Complex.norm_ofNat]
          exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ ≤ (F.bound + F.bound) / 2 := by
          rw [Complex.norm_conj]; gcongr
      _ = F.bound := by ring
  real_values := by
    intro x hx
    have h0 := F.real_values x hx.1
    have hc : conjV (fun j => (x j : ℂ)) = fun j => (x j : ℂ) := by
      funext j; simp [conjV]
    rw [hc]
    simp [Complex.conj_im, h0]

/-- The symmetric version is real-symmetric. -/
theorem symmField_conj (F : BoundedAnalyticField n) (z : ComplexSpace n) :
    (symmField F).value (conjV z) = conj ((symmField F).value z) := by
  simp only [symmField, conjV_conjV, map_div₀, map_add, Complex.conj_conj,
    map_ofNat]
  ring

/-- At real points the symmetric version agrees with the field. -/
theorem symmField_real (F : BoundedAnalyticField n) (x : Space n)
    (hx : complexify x ∈ F.domain) :
    (symmField F).value (complexify x) = F.value (complexify x) := by
  have h0 := F.real_values x hx
  have hre : conj (F.value (complexify x)) = F.value (complexify x) := by
    apply Complex.ext
    · simp
    · simp only [Complex.conj_im]
      have : (F.value (complexify x)).im = 0 := h0
      rw [this]; simp
  simp only [symmField, conjV_complexify, hre]
  ring

theorem symmField_realValue (F : BoundedAnalyticField n) (x : Space n)
    (hx : complexify x ∈ F.domain) : (symmField F).realValue x = F.realValue x := by
  have := symmField_real F x hx
  show ((symmField F).value (complexify x)).re = (F.value (complexify x)).re
  rw [this]

#print axioms analyticOnNhd_conj_conj
#print axioms symmField
#print axioms symmField_conj
#print axioms symmField_realValue

end Hilbert16.TerminalAnnuli

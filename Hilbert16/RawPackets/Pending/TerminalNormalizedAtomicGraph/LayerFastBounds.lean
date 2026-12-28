import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFastHalfline
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripProfiles
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedField
/-! # Exponential decay of the original limiting fast field -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

theorem layerFastField_as_strip (S : LayerSpec) (p : LayerFiniteParameters S) (u z : ℝ) :
    layerFastField S p u z = layerStripField S 1 true
      ((0, layerProfiles S.left 1 u p.2.1, 0, S.base.stateCenter, p.2.2.2.2), 0, z) := by
  have he : layerProfiles S.left 1 0 (layerProfiles S.left 1 u p.2.1) =
      layerProfiles S.left 1 u p.2.1 := by ext j; simp [layerProfiles]
  have hd : layerProfiles S.right 1 (1 - 0) 0 = 0 := by ext j; simp [layerProfiles]
  simp only [layerFastField, layerStripField, layerStripArgument, layerStripTime,
    ite_true, mul_zero, zero_mul, zero_add, one_mul, he, hd]

theorem layerFastField_zero (S : LayerSpec) (p : LayerFiniteParameters S) (u z : ℝ)
    (he : p.2.1 = 0) : layerFastField S p u z = 0 := by
  have hE : layerProfiles S.left 1 u p.2.1 = 0 := by ext j; simp [layerProfiles, he]
  have ht : complexify (fun _ : Fin 1 => (0 : ℝ)) = (fun _ : Fin 1 => (0 : ℂ)) := rfl
  have hz : complexify (fun _ : Fin 1 => z + S.base.stateCenter) =
      (fun _ : Fin 1 => ((z + S.base.stateCenter : ℝ) : ℂ)) := rfl
  have hleft : complexify (0 : Space S.left.count) = 0 := by ext j; simp [complexify]
  have hright : complexify (0 : Space S.right.count) = 0 := by ext j; simp [complexify]
  unfold layerFastField
  rw [hE]
  change (S.field.value (complexify _)).re = 0
  simpa only [complexify_append, ht, hz, hleft, hright, Complex.zero_re] using
    congrArg Complex.re (S.zero_layers 0 ((z + S.base.stateCenter : ℝ) : ℂ) (complexify p.2.2.2.2))

/-- A single compact independent field box bounds every fast-time tail.
The zero-layer identity and positive charges provide exponential decay;
the constant may depend on the original fixed family and working room.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem layerFastField_exponential_bound {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (p : LayerFiniteParameters S) (r : ℝ)
    (hr : 0 < r) (hrS : r < S.base.stateBound)
    (hp : p ∈ layerFiniteParameterBox S 0 C.amplitude r C.parameterSlack) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ici (0 : ℝ), ∀ z : ℝ, |z| ≤ r →
      |layerFastField S p u z| ≤ M * Real.exp (-u) := by
  let R := (r + S.base.stateBound) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hRS : R < S.base.stateBound := by dsimp [R]; linarith
  obtain ⟨L, B, hB, hL, hb⟩ := layerStripField_bounds S 1 true C.amplitude r C.parameterSlack R
    zero_lt_one C.amplitude_small C.parameterSlack_small hRS
  let w : Space S.left.count → ℝ → LayerFinitePoint S := fun e z =>
    ((0, e, 0, S.base.stateCenter, p.2.2.2.2), 0, z)
  have hmem (e : Space S.left.count) (he : ‖e‖ ≤ C.amplitude) (z : ℝ) (hz : |z| ≤ r) :
      w e z ∈ layerFiniteParameterBox S (1 / 1) C.amplitude r C.parameterSlack ×ˢ
        Icc (0 : ℝ) 1 ×ˢ Icc (-R) R := by
    refine ⟨⟨by norm_num [w], ?_, ?_, ?_, hp.2.2.2.2⟩, by norm_num [w], ?_⟩
    · simpa [w, mem_closedBall, dist_zero_right] using he
    · simpa [w, mem_closedBall] using C.amplitude_positive.le
    · simpa [w, mem_closedBall] using hr.le
    · have h := abs_le.mp hz
      constructor <;> dsimp [w] <;> linarith
  refine ⟨L * C.amplitude, mul_nonneg L.coe_nonneg C.amplitude_positive.le, ?_⟩
  intro u hu z hz
  let e := layerProfiles S.left 1 u p.2.1
  have he₀ : ‖p.2.1‖ ≤ C.amplitude := by
    simpa only [mem_closedBall, dist_zero_right] using hp.2.1
  have he : ‖e‖ ≤ C.amplitude :=
    (layerProfiles_norm_le S.left 1 u p.2.1 zero_le_one hu).trans he₀
  have hzero : layerStripField S 1 true (w 0 z) = 0 := by
    have h := (layerFastField_as_strip S (0, 0, 0, S.base.stateCenter, p.2.2.2.2) 0 z).symm.trans
      (layerFastField_zero S (0, 0, 0, S.base.stateCenter, p.2.2.2.2) 0 z rfl)
    have he : layerProfiles S.left 1 0 0 = 0 := by ext j; simp [layerProfiles]
    simpa only [he, w] using h
  have hdist := hL.dist_le_mul _ (hmem e he z hz) _
    (hmem 0 (by simpa using C.amplitude_positive.le) z hz)
  have hbound : |layerFastField S p u z| ≤ L * ‖e‖ := by
    rw [layerFastField_as_strip S p u z]
    rw [hzero, dist_zero_right] at hdist
    simpa only [w, e, Real.norm_eq_abs, Prod.dist_eq, dist_self, dist_zero_right,
      max_self, max_eq_left (norm_nonneg _), max_eq_right (norm_nonneg _)] using hdist
  have hedecay : ‖e‖ ≤ C.amplitude * Real.exp (-u) := by
    have hid : e = layerProfiles S.left u 1 p.2.1 := by
      ext j
      simp only [e, layerProfiles]
      congr 2
      ring
    rw [hid]
    exact (layerProfiles_norm_le_exponential S.left u p.2.1 hu).trans
      (mul_le_mul_of_nonneg_right he₀ (Real.exp_nonneg _))
  exact hbound.trans (by nlinarith [mul_le_mul_of_nonneg_left hedecay L.coe_nonneg])

end Hilbert16.RawPackets

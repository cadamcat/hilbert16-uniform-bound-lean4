import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerIndependentField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripProfiles
import Hilbert16.TerminalAnnuli.LayerField
/-! # Independent and original layer forcing bounds at all physical times -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- The field bound uses independent amplitude copies, including zero
copies at the same time, state and ordinary parameters.
Source: 10-terminal.tex:973–1029. -/
theorem layer_independent_amplitude_bounds {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (r : ℝ) (hr : 0 < r) (hrS : r < S.base.stateBound) :
    ∃ L B : ℝ, 0 ≤ L ∧ 0 ≤ B ∧
      ∀ (e : Space S.left.count) (d : Space S.right.count) (η : Space S.ordinaryDimension)
        (t z : ℝ), ‖e‖ ≤ C.amplitude → ‖d‖ ≤ C.amplitude →
        ‖η - S.base.parameterCenter‖ ≤ C.parameterSlack → t ∈ Icc (0 : ℝ) 1 → |z| ≤ r →
        |S.base.field.realValue (Fin.append (Fin.append (fun _ : Fin 1 => t)
          (fun _ : Fin 1 => z + S.base.stateCenter)) η)| ≤ B ∧
        |layerIndependentField S ((0, e, d, S.base.stateCenter, η), t, z)| ≤ L * (‖e‖ + ‖d‖) := by
  obtain ⟨L, hL⟩ := layerIndependentField_lipschitz S C.amplitude r C.parameterSlack r
    C.amplitude_small C.parameterSlack_small hrS
  obtain ⟨L₀, B, hB, hL₀, hb⟩ := layerFiniteField_bounds S 0 C.amplitude r C.parameterSlack r
    C.amplitude_small C.parameterSlack_small hrS
  let w : Space S.left.count → Space S.right.count → Space S.ordinaryDimension → ℝ → ℝ → LayerFinitePoint S :=
    fun e d η t z => ((0, e, d, S.base.stateCenter, η), t, z)
  have hmem (e : Space S.left.count) (d : Space S.right.count) (η : Space S.ordinaryDimension)
      (t z : ℝ) (he : ‖e‖ ≤ C.amplitude) (hd : ‖d‖ ≤ C.amplitude)
      (hη : ‖η - S.base.parameterCenter‖ ≤ C.parameterSlack)
      (ht : t ∈ Icc (0 : ℝ) 1) (hz : |z| ≤ r) :
      w e d η t z ∈ layerFiniteParameterBox S 0 C.amplitude r C.parameterSlack ×ˢ
        Icc (0 : ℝ) 1 ×ˢ Icc (-r) r := by
    refine ⟨⟨by norm_num [w], ?_, ?_, ?_, ?_⟩, ht, abs_le.mp hz⟩
    · simpa only [w, mem_closedBall, dist_zero_right] using he
    · simpa only [w, mem_closedBall, dist_zero_right] using hd
    · simpa only [w, mem_closedBall, dist_self] using hr.le
    · simpa only [w, mem_closedBall, dist_eq_norm] using hη
  refine ⟨L, B, L.coe_nonneg, hB, ?_⟩
  intro e d η t z he hd hη ht hz
  have hm := hmem e d η t z he hd hη ht hz
  have hm₀ := hmem 0 0 η t z (by simpa using C.amplitude_positive.le)
    (by simpa using C.amplitude_positive.le) hη ht hz
  constructor
  · simpa only [layerFiniteField, layerFiniteBaseArgument, w, mul_zero, zero_mul, add_zero]
      using hb _ hm
  · have hzero : layerIndependentField S (w 0 0 η t z) = 0 :=
      layerIndependentField_zero S _ t z rfl rfl
    have hdist : dist (w e d η t z) (w 0 0 η t z) ≤ ‖e‖ + ‖d‖ := by
      simp only [w, Prod.dist_eq, dist_self, dist_zero_right, max_le_iff]
      exact ⟨⟨add_nonneg (norm_nonneg _) (norm_nonneg _),
        le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _),
        add_nonneg (norm_nonneg _) (norm_nonneg _)⟩, add_nonneg (norm_nonneg _) (norm_nonneg _)⟩
    have h := (hL.dist_le_mul _ hm _ hm₀).trans
      (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
    simpa only [hzero, dist_zero_right, Real.norm_eq_abs] using h

/-- The actual layer forcing decays from each endpoint with its original
clock. Its constant is independent of that clock and physical time.
Source: 10-terminal.tex:973–1029. -/
theorem layer_original_field_bounds {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (r : ℝ) (hr : 0 < r) (hrS : r < S.base.stateBound) :
    ∃ B N : ℝ, 0 ≤ B ∧ 0 ≤ N ∧ ∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1,
      |K.solution x t - S.base.stateCenter| ≤ r →
      |K.field (x, t, K.solution x t)| ≤ B + (C.layout x).1 * N *
        (Real.exp (-((C.layout x).1 * t)) + Real.exp (-((C.layout x).1 * (1 - t)))) := by
  obtain ⟨L, B, hL, hB, hb⟩ := layer_independent_amplitude_bounds C r hr hrS
  refine ⟨B, L * C.amplitude, hB, mul_nonneg hL C.amplitude_positive.le, ?_⟩
  intro x hx t ht hz
  have h := (C.admitted x).mp hx
  have hq : 0 < (C.layout x).1 := C.threshold_positive.trans h.1
  let e := layerProfiles S.left (C.layout x).1 t (C.layout x).2.1
  let d := layerProfiles S.right (C.layout x).1 (1 - t) (C.layout x).2.2.1
  have he := (layerProfiles_norm_le S.left (C.layout x).1 t (C.layout x).2.1 hq.le ht.1).trans h.2.1.le
  have hd := (layerProfiles_norm_le S.right (C.layout x).1 (1 - t) (C.layout x).2.2.1 hq.le
    (sub_nonneg.mpr ht.2)).trans h.2.2.1.le
  obtain ⟨hbase, hfield⟩ := hb e d (C.layout x).2.2.2.2 t (K.solution x t - S.base.stateCenter)
    he hd h.2.2.2.2.le ht hz
  have norm_profile (E : ChargeList) (s : ℝ) (es : Space E.count) (hs : 0 ≤ s)
      (hes : ‖es‖ ≤ C.amplitude) :
      ‖layerProfiles E (C.layout x).1 s es‖ ≤ C.amplitude * Real.exp (-((C.layout x).1 * s)) := by
    have hid : layerProfiles E (C.layout x).1 s es = layerProfiles E ((C.layout x).1 * s) 1 es := by
      ext j
      simp only [layerProfiles]
      congr 2
      ring
    rw [hid]
    exact (layerProfiles_norm_le_exponential E _ es (mul_nonneg hq.le hs)).trans
      (mul_le_mul_of_nonneg_right hes (Real.exp_nonneg _))
  have hedecay := norm_profile S.left t (C.layout x).2.1 ht.1 h.2.1.le
  have hddecay := norm_profile S.right (1 - t) (C.layout x).2.2.1 (sub_nonneg.mpr ht.2) h.2.2.1.le
  have hf := C.field_identity x t (K.solution x t) (K.solution_room x hx t ht) hx
  dsimp only at hf
  rw [hf]
  rw [layerIndependentField_formula] at hfield
  simp only [sub_add_cancel] at hbase hfield
  calc
    |_ + (C.layout x).1 * _| ≤ |_| + |(C.layout x).1 * _| := abs_add_le _ _
    _ ≤ B + (C.layout x).1 * (L * (‖e‖ + ‖d‖)) := by
      rw [abs_mul, abs_of_pos hq]
      exact add_le_add hbase (mul_le_mul_of_nonneg_left hfield hq.le)
    _ ≤ _ := by dsimp [e, d] at *; nlinarith [mul_nonneg hq.le hL]

end Hilbert16.RawPackets

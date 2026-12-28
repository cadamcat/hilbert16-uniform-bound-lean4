import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RateDefects
/-!
The common exponential envelope for the full coupled value's actual defect,
and its area correction on forward cut domains. The finite source sum is
estimated before its zero extension is integrated, as in §3, lines 337–377
and 833–853.
-/

open Set Filter MeasureTheory Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual full value defect has the common spare-cost exponential
bound in the forward window, independently of the chosen lateral source enumeration.
Source: 03-separation.tex:91–112,321–433. -/
theorem norm_fullCoupledValue_defect_le (Q : CoupledQuantitativeControl G)
    (S : CoupledSourceEnvelope G) {i : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hanchor : (A.test i).workingAnchor - R.backstep ≤ z.re)
    (hready : S.far.threshold.Ready (A.test i).path z.re) :
    ‖pathDefect (fullCoupledValue G i) z‖ ≤
      ((G.sourceCount : ℝ) * G.commonBound * S.amplitude) * Real.exp (-z.re) := by
  have hpacket := S.far.packet_ready i z.re hready
  have hterm (q : Fin (G.packet i sign).sourceCount) :
      ‖((G.packet i sign).source q).value z‖ ≤
        G.commonBound * S.amplitude * Real.exp (-z.re) := by
    by_cases hzero : ((G.packet i sign).source q).value z = 0
    · rw [hzero, norm_zero]
      exact mul_nonneg (mul_nonneg G.commonBound_positive.le S.amplitude_positive.le)
        (Real.exp_pos _).le
    · have hband := (G.packet i sign).source_in_band q hzero
      have hcost := ((G.packet i sign).source q).cost_positive z hband hpacket hzero
      have hprecision : G.sourcePrecision / 2 ≤ ((G.packet i sign).source q).precision := by
        linarith [G.source_precision i sign q, G.sourcePrecision_positive]
      have hexp : Real.exp (-((G.packet i sign).source q).precision *
          ((G.packet i sign).source q).cost z) ≤
          Real.exp (-(G.sourcePrecision / 2) * ((G.packet i sign).source q).cost z) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hprecision) hcost.le)
      calc
        _ ≤ ((G.packet i sign).source q).prefactor *
            Real.exp (-((G.packet i sign).source q).precision * ((G.packet i sign).source q).cost z) :=
          ((G.packet i sign).source q).estimate z hband hpacket
        _ ≤ G.commonBound *
            Real.exp (-(G.sourcePrecision / 2) * ((G.packet i sign).source q).cost z) :=
          mul_le_mul (G.source_prefactor i sign q) hexp (Real.exp_pos _).le G.commonBound_positive.le
        _ ≤ G.commonBound * (S.amplitude * Real.exp (-z.re)) :=
          mul_le_mul_of_nonneg_left (S.spare_cost i sign q z hz hready hzero) G.commonBound_positive.le
        _ = _ := by ring
  rw [show pathDefect (fullCoupledValue G i) z =
      ∑ q, ((G.packet i sign).source q).value z from fullCoupledValue_exact_defect Q hz ⟨hanchor, hpacket⟩]
  calc
    _ ≤ ∑ q, ‖((G.packet i sign).source q).value z‖ := norm_sum_le _ _
    _ ≤ ∑ _q : Fin (G.packet i sign).sourceCount,
        G.commonBound * S.amplitude * Real.exp (-z.re) := Finset.sum_le_sum fun q _ => hterm q
    _ = ((G.packet i sign).sourceCount : ℝ) *
        (G.commonBound * S.amplitude * Real.exp (-z.re)) := by simp
    _ ≤ (G.sourceCount : ℝ) * (G.commonBound * S.amplitude * Real.exp (-z.re)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast G.source_count i sign)
        (mul_nonneg (mul_nonneg G.commonBound_positive.le S.amplitude_positive.le)
          (Real.exp_pos _).le)
    _ = _ := by ring

/-- One numerical threshold and one common constant control the Cauchy
correction of every full value on every sufficiently far forward cut.
Each member may have its own starting time; the correction constant does not. -/
theorem exists_fullCoupledValue_correction_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → S.far.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ start : ℝ, ∀ ub : ℝ, start ≤ ub →
        let U := fullCoupledDomain (A.test i).geometry p ∩ {z : ℂ | ub < z.re}
        let a := zeroExtendedPathDefect U (fullCoupledValue G i)
        Integrable a ∧
        DifferentiableOn ℂ (fun z => fullCoupledValue G i z -
          (Complex.I / 2) * areaCauchyTransform a z) U ∧
        Continuous (fun z => (Complex.I / 2) * areaCauchyTransform a z) ∧
        (∀ z, ‖(Complex.I / 2) * areaCauchyTransform a z‖ ≤ K * Real.exp (-ub)) ∧
        Tendsto (fun z => (Complex.I / 2) * areaCauchyTransform a z)
          (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨far, hbase, hcontrol⟩ := exists_coupled_threshold_error_and_height S.far zero_lt_one
  obtain ⟨C₀, hC₀, hcorrection⟩ := exists_zeroExtendedPathDefect_correction_bound
  let M := (G.sourceCount : ℝ) * G.commonBound * S.amplitude
  have hM : 0 ≤ M :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le) S.amplitude_positive.le
  let K := C₀ * 3 * M + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨far, K, hK, hbase, ?_⟩
  intro i
  obtain ⟨start, hstart⟩ := eventually_atTop.mp (eventually_ready_coupledFarThreshold far i)
  refine ⟨max start ((A.test i).workingAnchor - R.backstep), ?_⟩
  intro ub hub
  let U := fullCoupledDomain (A.test i).geometry p ∩ {z : ℂ | ub < z.re}
  have hU : IsOpen U :=
    (fullCoupledDomain_isOpen Q i).inter (isOpen_lt continuous_const Complex.continuous_re)
  have hready {z : ℂ} (hz : z ∈ U) : far.threshold.Ready (A.test i).path z.re :=
    hstart z.re (((le_max_left _ _).trans hub).trans hz.2.le)
  have hanchor {z : ℂ} (hz : z ∈ U) : (A.test i).workingAnchor - R.backstep ≤ z.re :=
    ((le_max_right _ _).trans hub).trans hz.2.le
  have hstrip : ∀ z ∈ U, ub < z.re ∧ z.im ∈ Icc (-1 : ℝ) 1 := by
    intro z hz
    obtain ⟨sign, hsign⟩ := hz.1
    obtain ⟨j, _, hband, _⟩ := hsign
    have hpath := (A.test i).geometry.commonStart_lt_of_mem_room hband
    have him := (hcontrol i z.re (hready hz) hpath).2 sign j z rfl hband
    exact ⟨hz.2, abs_le.mp him⟩
  have hbound : ∀ z ∈ U, ‖pathDefect (fullCoupledValue G i) z‖ ≤ M * Real.exp (-z.re) := by
    intro z hz
    obtain ⟨sign, hsign⟩ := hz.1
    exact norm_fullCoupledValue_defect_le Q S hsign (hanchor hz) (hbase i z.re (hready hz))
  obtain ⟨hint, hhol, hcont, hnorm, hlim⟩ := hcorrection U (fullCoupledValue G i)
    (-1) 1 ub M hU (fun z hz => (contDiffOn_fullCoupledValue Q i z hz.1
      ⟨hanchor hz, S.far.packet_ready i z.re (hbase i z.re (hready hz))⟩).contDiffWithinAt)
    (by norm_num) hM hstrip hbound
  refine ⟨hint, hhol, hcont, ?_, hlim⟩
  intro z
  have h := hnorm z
  have hfactor : (1 + ((1 : ℝ) - -1)) = 3 := by norm_num
  rw [hfactor] at h
  have hKbound : C₀ * 3 * M ≤ K := by dsimp only [K]; linarith
  exact h.trans (mul_le_mul_of_nonneg_right hKbound (Real.exp_pos _).le)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_fullCoupledValue_defect_le
#print axioms Hilbert16.Separation.exists_fullCoupledValue_correction_threshold

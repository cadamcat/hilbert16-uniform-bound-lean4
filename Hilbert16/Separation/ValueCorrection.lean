import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.DefectCorrection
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

end Hilbert16.Separation

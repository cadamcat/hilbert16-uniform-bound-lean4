import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Common integrable bounds for the actual coupled sources

The original supported costs, precision and prefactor bounds give one
integrable bound for each source and their finite sum. No source is chosen
or renormalized in these estimates.
Source: 03-separation.tex:379–411,765–794,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
open scoped BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- On its ready domain, the same packet's sources have a common
integrable envelope, with the original finite count retained. -/
theorem leaf_packet_source_envelope (G : CoupledFamily A E p ell)
    (source : CoupledSourceEnvelope G) (i : ι) (sign : Bool) (z : ℂ)
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (ready : source.far.threshold.Ready (A.test i).path z.re) :
    (∀ j, ‖((G.packet i sign).source j).value z‖ ≤
      (G.commonBound * source.amplitude) * Real.exp (-z.re)) ∧
    ‖∑ j, ((G.packet i sign).source j).value z‖ ≤
      (((G.sourceCount : ℝ) + 1) * G.commonBound * source.amplitude) * Real.exp (-z.re) := by
  have term (j : Fin (G.packet i sign).sourceCount) :
      ‖((G.packet i sign).source j).value z‖ ≤
        (G.commonBound * source.amplitude) * Real.exp (-z.re) := by
    by_cases active : ((G.packet i sign).source j).value z = 0
    · rw [active, norm_zero]
      positivity [G.commonBound_positive, source.amplitude_positive]
    · have band := (G.packet i sign).source_in_band j active
      have hready := source.far.packet_ready i z.re ready
      have positive := ((G.packet i sign).source j).cost_positive z band hready active
      have precision : G.sourcePrecision / 2 ≤ ((G.packet i sign).source j).precision := by
        linarith [G.source_precision i sign j, G.sourcePrecision_positive]
      have exponent : -((G.packet i sign).source j).precision *
          ((G.packet i sign).source j).cost z ≤
          -(G.sourcePrecision / 2) * ((G.packet i sign).source j).cost z :=
        mul_le_mul_of_nonneg_right (neg_le_neg precision) positive.le
      have decay := (Real.exp_le_exp.mpr exponent).trans
        (source.spare_cost i sign j z hz ready active)
      calc
        _ ≤ ((G.packet i sign).source j).prefactor * Real.exp
            (-((G.packet i sign).source j).precision * ((G.packet i sign).source j).cost z) :=
          ((G.packet i sign).source j).estimate z band hready
        _ ≤ G.commonBound * (source.amplitude * Real.exp (-z.re)) :=
          mul_le_mul (G.source_prefactor i sign j) decay (Real.exp_pos _).le G.commonBound_positive.le
        _ = _ := by ring
  refine ⟨term, ?_⟩
  calc
    _ ≤ ∑ j, ‖((G.packet i sign).source j).value z‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (G.packet i sign).sourceCount,
        (G.commonBound * source.amplitude) * Real.exp (-z.re) :=
      Finset.sum_le_sum (fun j _ => term j)
    _ = ((G.packet i sign).sourceCount : ℝ) *
        (G.commonBound * source.amplitude) * Real.exp (-z.re) := by
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ (((G.sourceCount : ℝ) + 1) * G.commonBound * source.amplitude) * Real.exp (-z.re) := by
      have count : ((G.packet i sign).sourceCount : ℝ) ≤ (G.sourceCount : ℝ) + 1 :=
        (Nat.cast_le.mpr (G.source_count i sign)).trans (by linarith)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right count
        (mul_nonneg (mul_nonneg G.commonBound_positive.le source.amplitude_positive.le)
          (Real.exp_pos (-z.re)).le)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies

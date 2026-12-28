import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-! # A numerical loss cut retaining a fixed source precision fraction -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

/- Proof sketch. Set epsilon=(1-lambda)*B.sourcePrecision/K>0 and take B.sourceLossEvent there.
Choose c=max 0 K0 and H with comparisons H0.comparisons++B.threshold.comparisons.
The event supplies the numerical bounds; its allowed expressions and B.threshold_expressions
supply the threshold clauses. Original source_precision and cost_positive give the final inequality.
No real start or scalar vanishing modulus is chosen.
Source: 03-separation.tex:197–205; 04-calculus.tex:59–70,407–452. -/
/-- A common numerical cut leaves the same fixed fraction of every original
source precision and supplies the factor estimate's fixed prefactor constant.
Source: 03-separation.tex:197–205; 04-calculus.tex:59–70,407–452. -/
theorem retainedFactorNumericalThreshold {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : DifferentiatedPacketBounds A E)
    (lambda : ℝ) (hlambda : 0 < lambda) (hlambda1 : lambda < 1)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ epsilon c : ℝ, 0 < epsilon ∧ 0 ≤ c ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ i u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u) ∧
      NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData epsilon c H ∧
      ∀ (s : PacketSourceIndex B.toUniformPacketBounds) (z : ℂ),
        z ∈ ((A.test s.member).geometry.room s.sign s.band).domain →
        H.Ready (A.test s.member).path z.re → s.term.value z ≠ 0 →
        K * (epsilon * s.term.cost z + c + 1) ≤
          (1 - lambda) * s.term.precision * s.term.cost z + K * (c + 1) := by
  have h1ml : 0 < 1 - lambda := sub_pos.mpr hlambda1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  -- One positive loss level keeps the fraction (1 - lambda) of the source precision.
  let epsilon : ℝ := (1 - lambda) * B.sourcePrecision / K
  have hε : 0 < epsilon := div_pos (mul_pos h1ml B.sourcePrecision_positive) hKpos
  have hKe : K * epsilon = (1 - lambda) * B.sourcePrecision :=
    mul_div_cancel₀ ((1 - lambda) * B.sourcePrecision) hKpos.ne'
  obtain ⟨K₀, H₀, hallowed, hlater⟩ := B.sourceLossEvent epsilon hε
  let c : ℝ := max 0 K₀
  have hc0 : 0 ≤ c := le_max_left 0 K₀
  have hcK : K₀ ≤ c := le_max_right 0 K₀
  -- Keep the event's comparisons and the original threshold, both already allowed.
  let H : RateThreshold m := ⟨H₀.comparisons ++ B.threshold.comparisons⟩
  refine ⟨epsilon, c, hε, hc0, H, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hallowed e he
    · exact B.threshold_expressions e he
  · intro i u hr e he
    exact hr e (List.mem_append_right _ he)
  · rcases hlater c H hcK (fun e he => List.mem_append_left _ he) with ⟨_, hbounds⟩
    exact hbounds (fun e he => List.mem_append_right _ he)
  · intro s z hz hr hv
    have hBready : B.threshold.Ready (A.test s.member).path z.re :=
      fun e he => hr e (List.mem_append_right _ he)
    have hprec : B.sourcePrecision ≤ s.term.precision :=
      B.source_precision s.member s.sign s.band s.atom s.requested s.word s.word_requested
        s.direction s.index
    have hcost : 0 < s.term.cost z := s.term.cost_positive z hz hBready hv
    rw [add_assoc, mul_add]
    refine add_le_add_left ?_ (K * (c + 1))
    rw [← mul_assoc, hKe]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprec h1ml.le) hcost.le

end Hilbert16.ExponentialMonomial

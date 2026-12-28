import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.Bounds
import Hilbert16.OrdinaryPacketPackages.Affine.Coefficients
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.DifferentiatedData
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Jets
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
import Hilbert16.OrdinaryPacketPackages.Pending.AffineRebase
/-! # Ordered source losses under a common affine change -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n}
  (L : Space n ≃L[ℝ] Space n) {C C' : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {E' : ∀ i, PacketEvaluation C' (A.test i)}

/-- The source index is transported on one member and the expanded jets are read from the
other. The same coefficient bound works for every pair because the ordinary map is common. -/
theorem pull_numericalCrossLossAt
    (B : DifferentiatedPacketBounds A E) (B' : DifferentiatedPacketBounds A E')
    (src : PacketSourceIndex (pullBounds b c L B').toUniformPacketBounds)
    {H : RateThreshold m} {ε K w : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (loss : NumericalCrossLossAt B.toUniformPacketBounds B.fixedSourceLossData
      (oldIndex b c L src) H ε K w) :
    NumericalCrossLossAt (pullBounds b c L B).toUniformPacketBounds
      (pullBounds b c L B).fixedSourceLossData src H ε
      (K + Real.log (coeffBound L (pullRequest b c L R).derivatives)) w := by
  have delta : 0 ≤ Real.log (coeffBound L (pullRequest b c L R).derivatives) :=
    Real.log_nonneg (one_le_coeffBound L _)
  have expand := fun (J : List (ComplexDerivativeSlot (n+k)) → ℂ → ℂ)
      {word : List (ComplexDerivativeSlot (n+k))} (hw : word ∈ (pullRequest b c L R).derivatives)
      (z : ℂ) {a : ℝ} (ha : 0 ≤ a + K) => logPlusNorm_expandJet_le_loss' L J hw z ha
  constructor
  · intro hn z hz ready
    have hb := loss.1 ((oldIndex_joinIndex b c L src).symm.trans hn) z (oldIndex_active b c L src hz) ready
    have cost := src.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active hz)
      (PacketSourceIndex.ready_of_mem_active hz) hz.2
    have nonneg : 0 ≤ ε * src.term.cost z + K := add_nonneg (mul_nonneg hε cost.le) hK
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign α dem word hw dom
      exact expand ((E src.member).raw sign α).jet hw z nonneg fun σ hσ =>
        hb.1 sign α dem _ (mem_derivatives_of_pull b c L hw hσ) dom
    · intro sign j α l requested word hw dem dom
      exact expand ((E src.member).backgroundRaw l sign ⟨j.castSucc, α⟩).jet hw z nonneg fun σ hσ =>
        hb.2.1 sign j α l requested _ (mem_derivatives_of_pull b c L hw hσ) dem dom
    · intro l word hw
      exact expand ((E src.member).background src.sign src.band l).jet hw z nonneg fun σ hσ =>
        hb.2.2.1 l _ (mem_derivatives_of_pull b c L hw hσ)
    · intro r hr band word hw
      exact expand (B.normalization src.member src.sign r hr).jet hw z nonneg fun σ hσ =>
        hb.2.2.2 r hr band _ (mem_derivatives_of_pull b c L hw hσ)
  · intro j hj z hz ready
    let old := oldIndex b c L src
    have hb := loss.2 j ((oldIndex_joinIndex b c L src).symm.trans hj) z (oldIndex_active b c L src hz) ready
    refine ⟨?_, ?_, ?_⟩
    · intro r hr band word hw hzroom
      have nonneg := (logPlusNorm_nonneg _).trans (hb.1 r hr band old.word old.word_requested hzroom)
      have pulled := expand (B.normalization src.member src.sign r hr).jet hw z nonneg fun σ hσ =>
        hb.1 r hr band _ (mem_derivatives_of_pull b c L hw hσ) hzroom
      exact pulled
    · intro r hr band word hw hzroom
      have nonneg := (logPlusNorm_nonneg _).trans (hb.2.1 r hr band old.word old.word_requested hzroom)
      exact expand (B.normalization src.member src.sign r hr).jet hw z nonneg fun σ hσ =>
        hb.2.1 r hr band _ (mem_derivatives_of_pull b c L hw hσ) hzroom
    · have hstart := (PacketSourceIndex.mem_room_of_mem_active hz).1
      have hlog := (A.test old.member).geometry.reference_positive old.sign old.band j z.re hstart
      have hrate := ((A.test old.member).geometry.real_rate_bounds old.sign old.band j z.re hstart).1
      have rate := lt_of_lt_of_le
        (div_pos (lt_trans zero_lt_one hlog) (A.test old.member).geometry.constant_positive) hrate
      have nonneg : 0 ≤ ε * (A.test old.member).path.joinCost j z.re + K :=
        add_nonneg (mul_nonneg hε (div_pos (Real.exp_pos _) rate).le) hK
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro sign l α hjl hα word hw hzroom hzdom
        exact expand ((E src.member).raw sign ⟨l.castSucc, α⟩).jet hw z nonneg fun σ hσ =>
          hb.2.2.1 sign l α hjl hα _ (mem_derivatives_of_pull b c L hw hσ) hzroom hzdom
      · intro sign l α l' hjl hl word hw hzroom hdemand hzdom
        exact expand ((E src.member).backgroundRaw l' sign ⟨l.castSucc, α⟩).jet hw z nonneg fun σ hσ =>
          hb.2.2.2.1 sign l α l' hjl hl _ (mem_derivatives_of_pull b c L hw hσ) hzroom hdemand hzdom
      · intro sign l l' hjl word hw hzroom
        exact expand ((E src.member).background sign l l').jet hw z nonneg fun σ hσ =>
          hb.2.2.2.2.1 sign l l' hjl _ (mem_derivatives_of_pull b c L hw hσ) hzroom
      · intro sign l l' hjl hll hzroom
        have adjust : ε * (A.test src.member).path.joinCost j z.re + K ≤
            ε * (A.test src.member).path.joinCost j z.re +
              (K + Real.log (coeffBound L (pullRequest b c L R).derivatives)) := by
          linarith only [delta]
        exact (hb.2.2.2.2.2 sign l l' hjl hll hzroom).trans adjust

#print axioms pull_numericalCrossLossAt

end Hilbert16.OrdinaryPacketPackages

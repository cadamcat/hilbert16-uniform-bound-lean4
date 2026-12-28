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
/-!
# Pointwise consequences of numerical source losses

Cutoff factors and scales are read at one fixed numerical loss level, from
the same source data and at points ready for the selected threshold.
-/

noncomputable section

namespace Hilbert16.Blueprint.SourceControlledPacketBounds

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Pointwise factor and scale bounds at a fixed numerical loss level and
additive constant. Each scale is read only in a room containing the point.
Source: 04-calculus.tex:407–415,455–489. -/
def LossControlledAt (B : SourceControlledPacketBounds A E) (epsilon K : ℝ)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (cost : ℝ) : Prop :=
  NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData epsilon K
    i sign j z cost ∧
  (∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((A.test i).geometry.room sign' j').domain →
    |(((A.test i).geometry.determination sign' j').scale l z).re| +
        logPlusNorm (((A.test i).geometry.determination sign' j').scale l z) ≤
      epsilon * cost + K)

/-- The selected numerical source bounds control the factors and scales at
every ready active point of their own cutoff sources.
Source: 04-calculus.tex:407–415,455–489. -/
theorem lossControlledAt_of_source (B : SourceControlledPacketBounds A E)
    {epsilon K : ℝ} {H : RateThreshold m}
    (hB : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData
      epsilon K H)
    (s : PacketSourceIndex B.toUniformPacketBounds) (hs : s.term.mechanism.joinIndex = none)
    {z : ℂ} (hz : z ∈ s.active) (hH : H.Ready (A.test s.member).path z.re) :
    B.LossControlledAt epsilon K s.member s.sign s.band z (s.term.cost z) :=
  ⟨⟨fun sign' α hα word hw hd => hB.cutoff_raw_loss s hs sign' α word hw z hz hH hα hd,
      fun sign' j' α l hl word hw hdem hd =>
        hB.cutoff_background_raw_loss s hs sign' j' α l hl word hw z hz hH hdem hd,
      fun l word hw => hB.cutoff_background_loss s hs l word hw z hz hH,
      fun r hr hb word hw => hB.cutoff_normalization_loss s hs r hr hb word hw z hz hH⟩,
    fun sign' j' l hjl hd => hB.cutoff_scale_loss s hs sign' j' l hjl z hz hH hd⟩

end Hilbert16.Blueprint.SourceControlledPacketBounds

namespace Hilbert16.Blueprint.DifferentiatedPacketBounds

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Numerical factor and scale bounds through the differentiated-bounds name. -/
abbrev LossControlledAt (B : DifferentiatedPacketBounds A E) (epsilon K : ℝ)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (cost : ℝ) : Prop :=
  SourceControlledPacketBounds.LossControlledAt B epsilon K i sign j z cost

/-- Read the same numerical source estimates through the differentiated-bounds name. -/
abbrev lossControlledAt_of_source (B : DifferentiatedPacketBounds A E)
    {epsilon K : ℝ} {H : RateThreshold m}
    (hB : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData
      epsilon K H)
    (s : PacketSourceIndex B.toUniformPacketBounds) (hs : s.term.mechanism.joinIndex = none)
    {z : ℂ} (hz : z ∈ s.active) (hH : H.Ready (A.test s.member).path z.re) :
    B.LossControlledAt epsilon K s.member s.sign s.band z (s.term.cost z) :=
  SourceControlledPacketBounds.lossControlledAt_of_source B hB s hs hz hH

end Hilbert16.Blueprint.DifferentiatedPacketBounds

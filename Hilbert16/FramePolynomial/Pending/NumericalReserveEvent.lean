import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-! # Numerical source events under a change of reserve

Source: 03-separation.tex:187–204; 04-calculus.tex:407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint

/- Proof sketch. Unfold the two fixed events. Reuse every original real floor,
comparison list, allowed-expression witness and later baseline implication.
At a later pair, reconstruct NumericalSourceLossBounds field by field; only
normalization and joinWeight occur in those fields, and their equalities
identify them. The source family, all costs and scale losses stay the same. -/
theorem frameFixedSourceLossEvent_changeReserve {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (U : UniformPacketBounds A E) (D D' : FixedSourceLossData A E U)
    (hnorm : D'.normalization = D.normalization) (hweight : D'.joinWeight = D.joinWeight)
    (h : FixedSourceLossEvent A E U D) : FixedSourceLossEvent A E U D' := by
  intro epsilon heps
  obtain ⟨K₀, H₀, hH₀, hP⟩ := h epsilon heps
  refine ⟨K₀, H₀, hH₀, fun K H hK hH => ?_⟩
  have ⟨hK_nonneg, h_bounds⟩ := hP K H hK hH
  refine ⟨hK_nonneg, fun hcomp => ?_⟩
  have NB := h_bounds hcomp
  refine ⟨NB.cost_large, NB.cutoff_raw_loss, NB.cutoff_background_raw_loss,
    NB.cutoff_background_loss, NB.cutoff_rule_loss, ?_, NB.cutoff_scale_loss,
    ?_, ?_, NB.join_factor_loss⟩
  · intro s hs r hr hrband word hword z hz hready
    rw [hnorm]
    exact NB.cutoff_normalization_loss s hs r hr hrband word hword z hz hready
  · intro s j hs r hr hrband word hword z hz hready hzcollar
    rw [hnorm, hweight]
    exact NB.join_normalization_loss s j hs r hr hrband word hword z hz hready hzcollar
  · intro s j hs r hr hrband word hword z hz hready hzdomain
    rw [hnorm]
    exact NB.later_join_normalization_loss s j hs r hr hrband word hword z hz hready hzdomain

end Hilbert16.FramePolynomial

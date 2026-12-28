import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Replacing normalization evaluations when source lists are empty -/

noncomputable section

namespace Hilbert16.Blueprint

/-- If the uniform source-count bound is zero, every source index of the bounds
is impossible: its index lies in a finite type of size at most that bound. -/
private theorem noPacketSourceIndex_of_sourceCount_zero
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : UniformPacketBounds A E} (hzero : B.sourceCount = 0)
    (s : PacketSourceIndex B) : False := by
  have hlt := s.index.isLt
  have hle := B.source_count s.member s.sign s.band s.atom s.requested s.word
    s.word_requested s.direction
  omega

/-- Empty source lists allow arbitrary valid normalization evaluations.
Update only normalization in the bounds record and discharge cutoff_normalization_loss,
join_normalization_loss and later_join_normalization_loss by the impossible source index:
its strict bound is at most D.sourceCount=0 by source_count. All other fields are copied.
Source: `04-calculus.tex:101–127,407–429`. -/
theorem DifferentiatedPacketBounds.exists_normalization_of_sourceCount_zero
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {core : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation core (T.test i)} (D : DifferentiatedPacketBounds T Ev)
    (hzero : D.sourceCount = 0)
    (norm : ∀ i sign r, r ∈ R.normalizations →
      FormulaEvaluation (Ev i) (PacketFormula.normalization sign r.band r.exponent)
        ((T.test i).geometry.room sign r.band).domain) :
    ∃ D' : DifferentiatedPacketBounds T Ev,
      D'.threshold = D.threshold ∧ D'.constant = D.constant ∧
      D'.normalization = norm ∧ D'.sourceCount = 0 := by
  let L : FixedSourceLossData T Ev D.toUniformPacketBounds :=
    { D.fixedSourceLossData with normalization := norm }
  have hL : FixedSourceLossEvent T Ev D.toUniformPacketBounds L := by
    intro epsilon hepsilon
    obtain ⟨K₀, H₀, hH₀, htail⟩ := D.sourceLossEvent epsilon hepsilon
    refine ⟨K₀, H₀, hH₀, ?_⟩
    intro K H hK hH
    refine ⟨(htail K H hK hH).1, fun _ => ?_⟩
    exact {
      cost_large := fun s => (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      cutoff_raw_loss := fun s => (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      cutoff_background_raw_loss := fun s =>
        (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      cutoff_background_loss := fun s =>
        (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      cutoff_rule_loss := fun s => (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      cutoff_normalization_loss := fun s =>
        (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      cutoff_scale_loss := fun s => (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      join_normalization_loss := fun s =>
        (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      later_join_normalization_loss := fun s =>
        (noPacketSourceIndex_of_sourceCount_zero hzero s).elim
      join_factor_loss := fun s => (noPacketSourceIndex_of_sourceCount_zero hzero s).elim }
  refine ⟨{ D with fixedSourceLossData := L, sourceLossEvent := hL },
    rfl, rfl, rfl, hzero⟩

end Hilbert16.Blueprint

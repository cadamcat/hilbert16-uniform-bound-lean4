import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Empty source lists for vanishing packet defects -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- When every requested defect vanishes, differentiated bounds can use empty source lists
without changing their constant, threshold or normalization evaluations.
Replace each source decomposition by count zero and `Fin.elim0`, using the old decomposition's
atom-domain inclusion and the given defect identity for its exact sum. Copy every other bound
and transition. Every field indexed by a new source is vacuous, by its index in `Fin 0`.
Source: `03-separation.tex:174–204`; `04-calculus.tex:101–127,407–429`. -/
theorem DifferentiatedPacketBounds.exists_without_sources_on_region {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation core (T.test i)} (D : DifferentiatedPacketBounds T Ev)
    (hzero : ∀ i sign j a, RequestedSourceObject R sign j a →
      ∀ w ∈ R.derivatives, ∀ direction z, z ∈ (T.test i).sourceRegion D.threshold sign j a →
        liftedDefect (a.evaluation (Ev i)) w direction z = 0) :
    ∃ D' : DifferentiatedPacketBounds T Ev,
      D'.threshold = D.threshold ∧ D'.constant = D.constant ∧
      D'.normalization = D.normalization ∧ D'.sourceCount = 0 := by
  let U : UniformPacketBounds T Ev := { D.toUniformPacketBounds with
      sourceCount := 0
      sources := fun i sign j a ha word hw direction =>
        { count := 0
          source := fun q => q.elim0
          atom_domain := (D.sources i sign j a ha word hw direction).atom_domain
          exact_sum := fun z hz => by
            refine (hzero i sign j a ha word hw direction z hz).trans ?_
            exact (Fin.sum_univ_zero _).symm
          root_count := fun _ => rfl }
      source_count := fun _ _ _ _ _ _ _ _ => le_refl _
      source_precision := fun _ _ _ _ _ _ _ _ q => q.elim0
      source_prefactor := fun _ _ _ _ _ _ _ _ q => q.elim0
      source_cost_lower := fun _ _ _ _ _ _ _ _ q => q.elim0 }
  let L : FixedSourceLossData T Ev U := {
    normalization := D.normalization
    joinWeight := D.joinWeight
    joinWeight_nonnegative := D.joinWeight_nonnegative
    joinReserve := D.joinReserve
    joinReserve_positive := D.joinReserve_positive
    joinReserve_lt_one := D.joinReserve_lt_one
    join_precision_room := fun s => (Nat.not_lt_zero _ s.index.isLt).elim }
  have hL : FixedSourceLossEvent T Ev U L := by
    intro epsilon hepsilon
    obtain ⟨K₀, H₀, hH₀, htail⟩ := D.sourceLossEvent epsilon hepsilon
    refine ⟨K₀, H₀, hH₀, ?_⟩
    intro K H hK hH
    refine ⟨(htail K H hK hH).1, fun _ => ?_⟩
    exact {
      cost_large := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      cutoff_raw_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      cutoff_background_raw_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      cutoff_background_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      cutoff_rule_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      cutoff_normalization_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      cutoff_scale_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      join_normalization_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      later_join_normalization_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim
      join_factor_loss := fun s => (Nat.not_lt_zero _ s.index.isLt).elim }
  refine ⟨{
      toUniformPacketBounds := U
      fixedSourceLossData := L
      sourceLossEvent := hL
      background_transition := D.background_transition
      background_label_transition := D.background_label_transition
      differentiated_background_join := D.differentiated_background_join },
    rfl, rfl, rfl, rfl⟩

/-- Whole-room vanishing implies vanishing at each admitted source point.
Source: 03-separation.tex:174–205 and 04-calculus.tex:101–127. -/
theorem DifferentiatedPacketBounds.exists_without_sources {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation core (T.test i)} (D : DifferentiatedPacketBounds T Ev)
    (hzero : ∀ i sign j a, RequestedSourceObject R sign j a →
      ∀ w ∈ R.derivatives, ∀ direction z, z ∈ ((T.test i).geometry.room sign j).domain →
        D.threshold.Ready (T.test i).path z.re →
        liftedDefect (a.evaluation (Ev i)) w direction z = 0) :
    ∃ D' : DifferentiatedPacketBounds T Ev,
      D'.threshold = D.threshold ∧ D'.constant = D.constant ∧
      D'.normalization = D.normalization ∧ D'.sourceCount = 0 :=
  D.exists_without_sources_on_region fun i sign j a ha w hw direction z hz =>
    hzero i sign j a ha w hw direction z (BandRoom.belowSide_subset_domain _ hz.1.1) hz.1.2.2

end Hilbert16.Blueprint

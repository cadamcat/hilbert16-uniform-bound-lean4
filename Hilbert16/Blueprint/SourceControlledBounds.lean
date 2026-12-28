import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FixedSourceLossEventReindex
import Hilbert16.Blueprint.SourceLossReindexData
import Hilbert16.Blueprint.Systems
/-!
# Differentiated packet bounds with fixed source data

The source decompositions, normalizations and join reserve are chosen once.
Loss estimates use a numerical threshold event for each positive loss level.
-/

noncomputable section

namespace Hilbert16.Blueprint

/-- Restrict differentiated bounds while preserving the fixed source data and
every numerical source-loss event. Source: 03-separation.tex:91–112,1335–1374. -/
def SourceControlledPacketBounds.reindex {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι κ : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : SourceControlledPacketBounds A E) (index : κ → ι) :
    SourceControlledPacketBounds (A.reindex index) (fun j => E (index j)) where
  toUniformPacketBounds := B.toUniformPacketBounds.reindex index
  fixedSourceLossData := B.fixedSourceLossData.reindex index
  sourceLossEvent := fixedSourceLossEvent_reindex B.toUniformPacketBounds
    B.fixedSourceLossData B.sourceLossEvent index
  background_transition := fun l sign j t ht matchAt => {
    truncation := (B.background_transition l sign j t ht matchAt).truncation
    truncation_terms := (B.background_transition l sign j t ht matchAt).truncation_terms
    cutoff_positive := (B.background_transition l sign j t ht matchAt).cutoff_positive
    evaluation := fun k => (B.background_transition l sign j t ht matchAt).evaluation (index k)
    estimate := fun k word hw z hz =>
      (B.background_transition l sign j t ht matchAt).estimate (index k) word hw z hz
    zero_child := fun k h word hw z hz =>
      (B.background_transition l sign j t ht matchAt).zero_child (index k) h word hw z hz
  }
  background_label_transition := fun l sign j α t ht hα hl => {
    truncation := (B.background_label_transition l sign j α t ht hα hl).truncation
    truncation_terms := (B.background_label_transition l sign j α t ht hα hl).truncation_terms
    evaluation := fun k => (B.background_label_transition l sign j α t ht hα hl).evaluation (index k)
    estimate := fun k word hw z hz =>
      (B.background_label_transition l sign j α t ht hα hl).estimate (index k) word hw z hz
  }
  differentiated_background_join := fun k sign j h l word hw z hz hr =>
    B.differentiated_background_join (index k) sign j h l word hw z hz hr

/-- Restrict the same differentiated bounds to an original subfamily.
Source: 03-separation.tex:91–112,1335–1374. -/
abbrev SourceControlledPacketBounds.onSubfamily {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι κ : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : SourceControlledPacketBounds A E) (index : κ → ι) := B.reindex index

/-- Reindex numerical differentiated bounds through their canonical source data. -/
abbrev DifferentiatedPacketBounds.reindex {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι κ : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (index : κ → ι) :=
  SourceControlledPacketBounds.reindex B index

/-- Restrict numerical differentiated bounds through their canonical source data. -/
abbrev DifferentiatedPacketBounds.onSubfamily {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι κ : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (index : κ → ι) :=
  SourceControlledPacketBounds.onSubfamily B index

end Hilbert16.Blueprint

namespace Hilbert16.Blueprint.DifferentiatedPacketBounds

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

abbrev toUniformPacketBounds (B : DifferentiatedPacketBounds A E) :=
  SourceControlledPacketBounds.toUniformPacketBounds B

abbrev normalization (B : DifferentiatedPacketBounds A E) :=
  SourceControlledPacketBounds.normalization B

abbrev joinWeight (B : DifferentiatedPacketBounds A E) :=
  SourceControlledPacketBounds.joinWeight B

abbrev joinWeight_nonnegative (B : DifferentiatedPacketBounds A E) :=
  SourceControlledPacketBounds.joinWeight_nonnegative B

abbrev joinReserve (B : DifferentiatedPacketBounds A E) :=
  SourceControlledPacketBounds.joinReserve B

abbrev joinReserve_positive (B : DifferentiatedPacketBounds A E) :=
  SourceControlledPacketBounds.joinReserve_positive B

abbrev joinReserve_lt_one (B : DifferentiatedPacketBounds A E) :=
  SourceControlledPacketBounds.joinReserve_lt_one B

abbrev join_precision_room (B : DifferentiatedPacketBounds A E) :=
  SourceControlledPacketBounds.join_precision_room B

/-- Read the background expansion for the matched band and zero prefix.
See 03-separation.tex:115–147 and 04-calculus.tex:141–158. -/
abbrev background_transition (B : DifferentiatedPacketBounds A E) :=
  SourceControlledPacketBounds.background_transition B

/-- Read the indicated coefficient expansion at its requested background use.
See 03-separation.tex:115–147 and 04-calculus.tex:141–158. -/
abbrev background_label_transition (B : DifferentiatedPacketBounds A E) :=
  SourceControlledPacketBounds.background_label_transition B

abbrev differentiated_background_join (B : DifferentiatedPacketBounds A E) :=
  SourceControlledPacketBounds.differentiated_background_join B

end Hilbert16.Blueprint.DifferentiatedPacketBounds

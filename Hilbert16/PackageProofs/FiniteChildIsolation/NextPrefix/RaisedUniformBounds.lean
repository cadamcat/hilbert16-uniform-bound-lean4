import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.ThresholdTransport
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Thresholds
/-!
# Uniform packet bounds with unchanged source indices

A common refinement retains every original constant and source term.
Each active source at the higher threshold maps to the same original source.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

def raisedUniformBounds {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {H : RateThreshold m} (hH : familyGate A H) :
    UniformPacketBounds A E :=
  let H' : RateThreshold m := ⟨B.threshold.comparisons ++ H.comparisons⟩
  let hH'_gate : familyGate A H' := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact B.threshold_expressions e he
    · exact hH e he
  let hAbove_B : ThresholdAbove A H' B.threshold := (fun i u hr e he => hr e (List.mem_append_left _ he))
  {
    constant := B.constant
    constant_positive := B.constant_positive
    threshold := H'
    threshold_expressions := hH'_gate
    comparisons_diverge := by
      intro i e he
      obtain ⟨t, ht, heq⟩ := hH'_gate e he
      have ht_div := A.comparisons_diverge i t ht
      have he_eval : e.1.eval (A.test i).path = t.1.eval (A.test i).path := by rw [heq]
      rw [he_eval]
      exact ht_div
    coverage := fun i z hwin => B.coverage i z ⟨hwin.1, hAbove_B i z.re hwin.2⟩
    raw_growth := fun i sign j α word hw z hz =>
      B.raw_growth i sign j α word hw z
        (PacketTest.mainRegion_mono (fun _ _ _ _ h => h) le_rfl (hAbove_B i) hz)
    side_growth := fun i sign j α word hw z hz hdem =>
      B.side_growth i sign j α word hw z
        (PacketTest.admittedRegion_mono (fun _ h => h) le_rfl (hAbove_B i) hz) hdem
    background_raw_growth := fun i sign j α l hl word hw z hz hwin hdem =>
      B.background_raw_growth i sign j α l hl word hw z hz ⟨hwin.1, hAbove_B i z.re hwin.2⟩ hdem
    background_raw_side := fun i sign j α l hl word hw z hz hwin hdem =>
      B.background_raw_side i sign j α l hl word hw z hz ⟨hwin.1, hAbove_B i z.re hwin.2⟩ hdem
    background_jets := by
      obtain ⟨K, hK⟩ := B.background_jets
      refine ⟨K, fun i sign j l word hw z hz hr => hK i sign j l word hw z hz (hAbove_B i z.re hr)⟩
    safe_columns := by
      intro i a ha hIcc
      obtain ⟨u, hu, hsc⟩ := B.safe_columns i a ha (fun u hu => hAbove_B i u (hIcc u hu))
      refine ⟨u, hu, safeColumnRaiseThreshold hsc (fun v hv => hAbove_B i v hv)⟩
    transition := fun t ht => uniformTransitionRaiseThreshold (B.transition t ht) hAbove_B
    joinPrecision := B.joinPrecision
    joinPrecision_positive := B.joinPrecision_positive
    fringePrecision := B.fringePrecision
    fringePrecision_positive := B.fringePrecision_positive
    background_join := fun i sign j h l z hz hr =>
      B.background_join i sign j h l z hz (hAbove_B i z.re hr)
    background_fringe := fun i sign j h l z hz hr =>
      B.background_fringe i sign j h l z hz (hAbove_B i z.re hr)
    sourceCount := B.sourceCount
    sourcePrecision := B.sourcePrecision
    sourcePrecision_positive := B.sourcePrecision_positive
    sources := fun i sign j a ha word hw direction =>
      sourceDecompositionRaiseThreshold (B.sources i sign j a ha word hw direction) (fun v hv => hAbove_B i v hv)
    source_count := fun i sign j a ha word hw direction =>
      B.source_count i sign j a ha word hw direction
    source_precision := fun i sign j a ha word hw direction q =>
      B.source_precision i sign j a ha word hw direction q
    source_prefactor := fun i sign j a ha word hw direction q =>
      B.source_prefactor i sign j a ha word hw direction q
    source_cost_lower := fun i sign j a ha word hw direction q =>
      B.source_cost_lower i sign j a ha word hw direction q
  }

def raisedSourceIndexToLower {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {H : RateThreshold m} (hH : familyGate A H)
    (s : PacketSourceIndex (raisedUniformBounds B hH)) :
    PacketSourceIndex B.toUniformPacketBounds where
  member := s.member
  sign := s.sign
  band := s.band
  atom := s.atom
  requested := s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

theorem raisedSourceIndexToLower_active {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {H : RateThreshold m} (hH : familyGate A H)
    (s : PacketSourceIndex (raisedUniformBounds B hH)) {z : ℂ}
    (hz : z ∈ s.active) : z ∈ (raisedSourceIndexToLower B hH s).active := by
  exact ⟨PacketTest.sourceRegion_mono (fun _ _ _ _ h => h) le_rfl
    (fun u hr e he => hr e (List.mem_append_left _ he)) hz.1, hz.2⟩

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

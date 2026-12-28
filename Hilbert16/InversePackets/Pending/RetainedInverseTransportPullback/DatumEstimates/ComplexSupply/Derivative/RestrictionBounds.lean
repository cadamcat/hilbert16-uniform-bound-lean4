import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictionFormulas
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
/-! # Uniform bounds under source-domain restriction

Source: 03-separation.tex:91–112,149–205; 04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b} {W O : PacketRequest m n k b} {ι : Type}

/-- All uniform constants, truncations, safe columns and source lists are
retained on the common interval. The transition atoms are requested
at their actual owner. Source: 03-separation.tex:91–147,149–205 and
04-calculus.tex:46–77,95–109,141–158. -/
def derivativeSourceIntersection_uniform (h : W.Refines O) (ht : W.taylorOrder = O.taylorOrder)
    (A : ControlledPacketTests F b O ι) (source : ∀ i, PacketEvaluation C (A.test i))
    (E : ∀ i, PacketEvaluation Q ((A.test i).weaken h))
    (hbg : ∀ i l sign α, (E i).backgroundRawDomain l sign α ⊆
      (source i).backgroundRawDomain l sign α)
    (B : UniformPacketBounds (A.weaken h ht) E)
    (J : RateThreshold m)
    (selected : ∀ e ∈ J.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (covered : ∀ i (z : ℂ), (A.test i).InWindow J z.re →
      (A.test i).CoverAt (source i).domain (source i).backgroundRawDomain z)
    (hmain : ∀ t (hu : t ∈ W.transitions) i sign α,
      PacketAtom.raw sign α ∈ (PacketFormula.transition (C := Q) t.sign t.band t.prefixValues
        (B.transition t hu).truncation.terms.toList).atoms →
      ∀ z ∈ ((A.test i).geometry.room t.sign t.band).fringe,
        ((A.test i).weaken h).MainDemandAt W sign α z) :
    UniformPacketBounds (A.weaken h ht)
      (fun i => derivativeSourceIntersection h (source i) (E i)) where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := intersectionThreshold B.threshold J
  threshold_expressions e he := (List.mem_append.mp he).elim (B.threshold_expressions e) (selected e)
  coverage := fun i z time => derivativeSourceIntersection_coverAt h (source i) (E i)
    ((covered i z (intersectionSourceWindow h time)).weaken h)
    (B.coverage i z ⟨time.1, intersectionReady_left time.2⟩)
  comparisons_diverge := by
    intro i e he
    rcases List.mem_append.mp he with he | he
    · exact B.comparisons_diverge i e he
    · obtain ⟨t, ht, eq⟩ := selected e he
      rw [eq]
      exact A.comparisons_diverge i t ht
  raw_growth i s j α w hw z hz :=
    B.raw_growth i s j α w hw z ⟨intersectionRegion_left hz.1, hz.2⟩
  side_growth i s j α w hw z hz := B.side_growth i s j α w hw z (intersectionRegion_left hz)
  background_raw_growth i s j α l hl w hw z hz time :=
    B.background_raw_growth i s j α l hl w hw z hz ⟨time.1, intersectionReady_left time.2⟩
  background_raw_side i s j α l hl w hw z hz time :=
    B.background_raw_side i s j α l hl w hw z hz ⟨time.1, intersectionReady_left time.2⟩
  background_jets := by
    obtain ⟨K, hK⟩ := B.background_jets
    exact ⟨K, fun i s j l w hw z hz hr => hK i s j l w hw z hz (intersectionReady_left hr)⟩
  safe_columns := by
    intro i a ha hr
    obtain ⟨u, hu, S⟩ := B.safe_columns i a ha (fun x hx => intersectionReady_left (hr x hx))
    exact ⟨u, hu, {
      growth s j α w hw z hz e time :=
        S.growth s j α w hw z hz e ⟨time.1, intersectionReady_left time.2⟩
      entering s j hj α gap w hw z hcol hz time :=
        S.entering s j hj α gap w hw z hcol hz ⟨time.1, intersectionReady_left time.2⟩
      background_growth s j α l hl w hw z hz e time :=
        S.background_growth s j α l hl w hw z hz e ⟨time.1, intersectionReady_left time.2⟩
      background_entering s j hj α l hl gap w hw z hcol hz time :=
        S.background_entering s j hj α l hl gap w hw z hcol hz ⟨time.1, intersectionReady_left time.2⟩ }⟩
  transition := fun t hu => {
    truncation := (B.transition t hu).truncation
    truncation_terms := (B.transition t hu).truncation_terms
    evaluation := fun i => derivativeSourceIntersection_formula h (source i) (E i)
      (hbg i) (((B.transition t hu).evaluation i).restrict intersectionRegion_left)
      (fun sign α mem z hz =>
        ((covered i z (intersectionSourceWindow h hz.2)).weaken h).1 sign α
          (hmain t hu i sign α mem z ((A.test i).weaken_fringe_subset h hz.1)))
    estimate i w hw z hz := (B.transition t hu).estimate i w hw z (intersectionRegion_left hz) }
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join i s j hj l z hz hr :=
    B.background_join i s j hj l z hz (intersectionReady_left hr)
  background_fringe i s j hj l z hz hr :=
    B.background_fringe i s j hj l z hz (intersectionReady_left hr)
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := fun i sign j a ha word hw direction =>
    derivativeSourceIntersection_decomposition h (source i) (E i) (hbg i) (covered i) ha
      (B.sources i sign j a ha word hw direction)
  source_count := B.source_count
  source_precision := B.source_precision
  source_prefactor := B.source_prefactor
  source_cost_lower := B.source_cost_lower

/-- An index names the same source term, derivative and family member after
the restriction. -/
def derivativeSourceIntersection_index (h : W.Refines O) (ht : W.taylorOrder = O.taylorOrder)
    (A : ControlledPacketTests F b O ι) (source : ∀ i, PacketEvaluation C (A.test i))
    (E : ∀ i, PacketEvaluation Q ((A.test i).weaken h))
    (hbg : ∀ i l sign α, (E i).backgroundRawDomain l sign α ⊆
      (source i).backgroundRawDomain l sign α)
    (B : UniformPacketBounds (A.weaken h ht) E)
    (J : RateThreshold m)
    (selected : ∀ e ∈ J.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (covered : ∀ i (z : ℂ), (A.test i).InWindow J z.re →
      (A.test i).CoverAt (source i).domain (source i).backgroundRawDomain z)
    (hmain : ∀ t (hu : t ∈ W.transitions) i sign α,
      PacketAtom.raw sign α ∈ (PacketFormula.transition (C := Q) t.sign t.band t.prefixValues
        (B.transition t hu).truncation.terms.toList).atoms →
      ∀ z ∈ ((A.test i).geometry.room t.sign t.band).fringe,
        ((A.test i).weaken h).MainDemandAt W sign α z)
    (s : PacketSourceIndex (derivativeSourceIntersection_uniform h ht A source E hbg B J selected covered hmain)) :
    PacketSourceIndex B where
  member := s.member
  sign := s.sign
  band := s.band
  atom := s.atom
  requested := s.requested
  word := s.word
  word_requested := s.word_requested
  direction := s.direction
  index := s.index

/-- Request-level growth bounds keep their constants and numerical threshold
because every independent jet is retained globally. -/
theorem derivativeSourceIntersection_growth (h : W.Refines O) (ht : W.taylorOrder = O.taylorOrder)
    (A : ControlledPacketTests F b O ι) (source : ∀ i, PacketEvaluation C (A.test i))
    (E : ∀ i, PacketEvaluation Q ((A.test i).weaken h))
    (L : PacketRequest m n k b) (K : ℝ) (G : PacketLabelGrowth (A.weaken h ht) E L K) :
    PacketLabelGrowth (A.weaken h ht)
      (fun i => derivativeSourceIntersection h (source i) (E i)) L K := by
  obtain ⟨H, hH, G⟩ := G
  exact ⟨H, hH, {
    raw_growth := G.raw_growth
    side_growth := G.side_growth
    background_raw_growth := G.background_raw_growth
    background_raw_side := G.background_raw_side }⟩

end Hilbert16.InversePackets.DatumEstimates

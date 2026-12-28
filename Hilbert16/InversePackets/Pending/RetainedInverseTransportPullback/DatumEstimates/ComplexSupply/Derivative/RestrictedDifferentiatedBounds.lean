import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictionBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictionFormulas
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictionLosses
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
/-! # Full differentiated bounds on source-restricted evaluations

Source: 03-separation.tex:91–112,174–205; 04-calculus.tex:95–158,407–489.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b} {W O : PacketRequest m n k b} {ι : Type}

/-- Restriction preserves the whole differentiated contract, including the
same finite sources and numerical loss tails. The two sets of
comparisons apply to the same member of the chosen family.
Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:95–109,407–429. -/
def derivativeSourceIntersection_bounds (h : W.Refines O) (ht : W.taylorOrder = O.taylorOrder)
    (A : ControlledPacketTests F b O ι) (source : ∀ i, PacketEvaluation C (A.test i))
    (E : ∀ i, PacketEvaluation Q ((A.test i).weaken h))
    (hbg : ∀ i l sign α, (E i).backgroundRawDomain l sign α ⊆
      (source i).backgroundRawDomain l sign α)
    (B : DifferentiatedPacketBounds (A.weaken h ht) E)
    (J : RateThreshold m)
    (selected : ∀ e ∈ J.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (covered : ∀ i (z : ℂ), (A.test i).InWindow J z.re →
      (A.test i).CoverAt (source i).domain (source i).backgroundRawDomain z)
    (hmain : ∀ t (hu : t ∈ W.transitions) i sign α,
      PacketAtom.raw sign α ∈ (PacketFormula.transition (C := Q) t.sign t.band t.prefixValues
        (B.transition t hu).truncation.terms.toList).atoms →
      ∀ z ∈ ((A.test i).geometry.room t.sign t.band).fringe,
        ((A.test i).weaken h).MainDemandAt W sign α z) :
    DifferentiatedPacketBounds (A.weaken h ht)
      (fun i => derivativeSourceIntersection h (source i) (E i)) where
  toUniformPacketBounds := derivativeSourceIntersection_uniform h ht A source E hbg
    B.toUniformPacketBounds J selected covered hmain
  fixedSourceLossData := derivativeSourceIntersection_lossData h ht A source E hbg
    B.toUniformPacketBounds J selected covered hmain B.fixedSourceLossData
  sourceLossEvent := derivativeSourceIntersection_lossEvent h ht A source E hbg
    B.toUniformPacketBounds J selected covered hmain B.fixedSourceLossData B.sourceLossEvent
  background_transition := fun l sign j t hu matchAt => {
    truncation := (B.background_transition l sign j t hu matchAt).truncation
    cutoff_positive := (B.background_transition l sign j t hu matchAt).cutoff_positive
    truncation_terms := (B.background_transition l sign j t hu matchAt).truncation_terms
    evaluation := fun i => derivativeSourceIntersection_formula h (source i) (E i) (hbg i)
      (((B.background_transition l sign j t hu matchAt).evaluation i).restrict
        intersectionRegion_left) (fun s α ha =>
        False.elim ((derivativeFormula_no_main_raw sign s j α l 0 _ 0).1 ha))
    estimate i w hw z hz :=
      (B.background_transition l sign j t hu matchAt).estimate i w hw z (intersectionRegion_left hz)
    zero_child i hj w hw z hz :=
      (B.background_transition l sign j t hu matchAt).zero_child i hj w hw z (intersectionRegion_left hz) }
  background_label_transition := fun l sign j β t hu hβ hlabel => {
    truncation := (B.background_label_transition l sign j β t hu hβ hlabel).truncation
    truncation_terms := (B.background_label_transition l sign j β t hu hβ hlabel).truncation_terms
    evaluation := fun i => derivativeSourceIntersection_formula h (source i) (E i) (hbg i)
      (((B.background_label_transition l sign j β t hu hβ hlabel).evaluation i).restrict
        intersectionRegion_left)
      (fun s α ha =>
        False.elim ((derivativeFormula_no_main_raw sign s j α l β _ 0).2.1 ha))
    estimate i w hw z hz :=
      (B.background_label_transition l sign j β t hu hβ hlabel).estimate i w hw z (intersectionRegion_left hz) }
  differentiated_background_join i s j hj l w hw z hz hr :=
    B.differentiated_background_join i s j hj l w hw z hz (intersectionReady_left hr)

end Hilbert16.InversePackets.DatumEstimates

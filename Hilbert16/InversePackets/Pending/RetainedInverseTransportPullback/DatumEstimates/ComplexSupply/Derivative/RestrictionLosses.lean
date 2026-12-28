import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictionBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictionFormulas
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
/-! # Numerical source losses on restricted derivative domains

Source: 03-separation.tex:187–204; 04-calculus.tex:101–127,147–158,407–489.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Q : PacketCore Tag F n b} {W O : PacketRequest m n k b} {ι : Type}
  (h : W.Refines O) (ht : W.taylorOrder = O.taylorOrder)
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

local notation "Ar" => A.weaken h ht
local notation "Er" => (fun i => derivativeSourceIntersection h (source i) (E i))
local notation "Ur" => derivativeSourceIntersection_uniform h ht A source E hbg B J selected covered hmain
local notation "oldIndex" => derivativeSourceIntersection_index h ht A source E hbg B J selected covered hmain

/-- The same fixed normalizations and join reserves are chosen before every
numerical loss level. -/
def derivativeSourceIntersection_lossData (D : FixedSourceLossData Ar E B) :
    FixedSourceLossData Ar Er Ur where
  normalization := fun i sign r hr =>
    derivativeSourceIntersection_formula h (source i) (E i) (hbg i)
      (D.normalization i sign r hr) (fun s α ha =>
        False.elim ((derivativeFormula_no_main_raw sign s r.band α r.band 0 [] r.exponent).2.2 ha))
  joinWeight := D.joinWeight
  joinWeight_nonnegative := D.joinWeight_nonnegative
  joinReserve := D.joinReserve
  joinReserve_positive := D.joinReserve_positive
  joinReserve_lt_one := D.joinReserve_lt_one
  join_precision_room := fun s j hs => D.join_precision_room (oldIndex s) j hs

/-- The extra threshold only shrinks the active set of each term.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
private theorem derivativeSourceIntersection_active (s : PacketSourceIndex Ur) :
    s.active ⊆ (oldIndex s).active :=
  fun _ hz => ⟨⟨intersectionRegion_left hz.1.1, hz.1.2⟩, hz.2⟩

local notation "earlierActive" => derivativeSourceIntersection_active h ht A source E hbg B J selected covered hmain

/-- Restriction only shrinks terminal and background loss domains. The
active source values and costs, and every numerical loss level, are retained. -/
theorem derivativeSourceIntersection_numericalLosses (D : FixedSourceLossData Ar E B)
    {epsilon K : ℝ} {H : RateThreshold m}
    (V : NumericalSourceLossBounds Ar E B D epsilon K H) :
    NumericalSourceLossBounds Ar Er Ur
      (derivativeSourceIntersection_lossData h ht A source E hbg B J selected covered hmain D) epsilon K H where
  cost_large s z hz := V.cost_large (oldIndex s) z (earlierActive s hz)
  cutoff_raw_loss := by
    intro s hs sign α word hw z hz hr demand hd
    exact V.cutoff_raw_loss (oldIndex s) hs sign α word hw z (earlierActive s hz) hr demand
      (PacketEvaluation.lossDomain_mono (E s.member) (Er s.member)
        (fun _ => subset_rfl) inter_subset_left hd)
  cutoff_background_raw_loss := by
    intro s hs sign j α l hl word hw z hz hr demand hd
    exact V.cutoff_background_raw_loss (oldIndex s) hs sign j α l hl word hw z (earlierActive s hz) hr demand hd.1
  cutoff_background_loss s hs l w hw z hz :=
    V.cutoff_background_loss (oldIndex s) hs l w hw z (earlierActive s hz)
  cutoff_rule_loss s c r hr hd hl co hc hmech w hw z hz :=
    V.cutoff_rule_loss (oldIndex s) c r hr hd hl co hc hmech w hw z (earlierActive s hz)
  cutoff_normalization_loss s hs r hr hb w hw z hz :=
    V.cutoff_normalization_loss (oldIndex s) hs r hr hb w hw z (earlierActive s hz)
  cutoff_scale_loss s hs sign j l hj z hz :=
    V.cutoff_scale_loss (oldIndex s) hs sign j l hj z (earlierActive s hz)
  join_normalization_loss s j hs r hr hb w hw z hz :=
    V.join_normalization_loss (oldIndex s) j hs r hr hb w hw z (earlierActive s hz)
  later_join_normalization_loss s j hs r hr hb w hw z hz :=
    V.later_join_normalization_loss (oldIndex s) j hs r hr hb w hw z (earlierActive s hz)
  join_factor_loss := by
    intro s j hs z hz hr
    obtain ⟨hraw, hbgraw, hbackground, hscale⟩ := V.join_factor_loss (oldIndex s) j hs z (earlierActive s hz) hr
    exact ⟨fun sign l α hjl used word hw hz hd => hraw sign l α hjl used word hw hz hd.1,
      fun sign l α l' hjl hl word hw hz used hd => hbgraw sign l α l' hjl hl word hw hz used hd.1,
      hbackground, hscale⟩

/-- Numerical tails keep their original family comparison expressions and
their original constants. -/
theorem derivativeSourceIntersection_lossEvent (D : FixedSourceLossData Ar E B)
    (V : FixedSourceLossEvent Ar E B D) :
    FixedSourceLossEvent Ar Er Ur
      (derivativeSourceIntersection_lossData h ht A source E hbg B J selected covered hmain D) := by
  intro epsilon hepsilon
  obtain ⟨K₀, H₀, hH, htail⟩ := V epsilon hepsilon
  refine ⟨K₀, H₀, hH, ?_⟩
  intro K H hK hcomp
  obtain ⟨hKnn, hV⟩ := htail K H hK hcomp
  exact ⟨hKnn, fun hbase =>
    derivativeSourceIntersection_numericalLosses h ht A source E hbg B J selected covered hmain D
      (hV (fun _ he => hbase _ (List.mem_append_left _ he)))⟩

end Hilbert16.InversePackets.DatumEstimates

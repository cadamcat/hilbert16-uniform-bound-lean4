import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.Tails
/-!
# Restriction of tail bounds to smaller demands

Source: 03-separation.tex:91–205; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A list inclusion preserves the original owner of each use.
Source: 03-separation.tex:91–147 and 04-calculus.tex:101–127. -/
theorem tail_requested_inclusion {S S' : PacketRequest m n k b}
    (hl : S'.labels ⊆ S.labels) (hu : ∀ u ∈ S'.domainUses, u ∈ S.domainUses)
    {sign : Bool} {α : PacketLabel m} (h : S'.RequestedMainLabel sign α) :
    S.RequestedMainLabel sign α :=
  h.imp (fun h => hl h) fun ⟨v, hv, d⟩ => ⟨v, hu v hv, d⟩

/-- Inclusion of the items keeps pointwise main demands on the same geometry.
Source: 03-separation.tex:91–147 and 04-calculus.tex:101–127. -/
theorem tail_demand_inclusion {S S' R : PacketRequest m n k b} {T : PacketTest F n b R}
    (hl : S'.labels ⊆ S.labels) (hu : ∀ u ∈ S'.domainUses, u ∈ S.domainUses)
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (h : T.MainDemandAt S' sign α z) :
    T.MainDemandAt S sign α z := by
  rcases h with ⟨j, v, rfl, h, hz⟩ | ⟨v, hv, d⟩
  · exact Or.inl ⟨j, v, rfl, hl h, hz⟩
  · exact Or.inr ⟨v, hu v hv, d⟩

/-- Terminal loss demands also pass to a request listing the same items.
Source: 04-calculus.tex:101–127,407–429. -/
theorem tail_loss_inclusion {S S' R : PacketRequest m n k b} {T : PacketTest F n b R}
    (hl : S'.labels ⊆ S.labels) (hu : ∀ u ∈ S'.domainUses, u ∈ S.domainUses)
    {sign : Bool} {α : PacketLabel m} {z : ℂ} (h : T.MainLossDemandAt S' sign α z) :
    T.MainLossDemandAt S sign α z :=
  h.imp (tail_demand_inclusion hl hu) fun h => ⟨h.1, hl h.2⟩

/-- The same label and threshold on a shorter backward interval only use
points already admitted by the original tail.
Source: 03-separation.tex:91–147,1380–1392 and 04-calculus.tex:46–77,101–127. -/
theorem tail_region_inclusion {S S' R : PacketRequest m n k b} {T : PacketTest F n b R}
    {h : T.TailRoom S} {h' : T.TailRoom S'}
    (hl : S'.labels ⊆ S.labels) (hu : ∀ u ∈ S'.domainUses, u ∈ S.domainUses)
    (hb : S'.backstep ≤ S.backstep)
    {H : RateThreshold m} {sign : Bool} {j : Fin m} {α : Space j.val} :
    (T.onTail S' h').mainRegion S' H sign j α ⊆ (T.onTail S h).mainRegion S H sign j α :=
  fun _ hz => ⟨⟨T.ownerRegion_onTail_mono hb _ _ _ hz.1.1,
    (sub_le_sub_left hb T.workingAnchor).trans hz.1.2.1, hz.1.2.2⟩,
    tail_demand_inclusion hl hu (PacketTest.mainDemandAt_mono (T.ownerRegion_onTail_mono hb) hz.2)⟩

/-- A defect decomposition is unchanged when the evaluation is restricted: `domain`
and `raw` are the same fields. -/
private def restrictTailSources {S S' : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {L : TailEvalOn S V E} (hl : S'.labels ⊆ S.labels)
    (hu : ∀ u ∈ S'.domainUses, u ∈ S.domainUses) (hb : S'.backstep ≤ S.backstep)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {word : List (ComplexDerivativeSlot (n + k))} {direction : DefectDirection (n + k)}
    {H : RateThreshold m} (src : TailSourcesOn L sign j α word direction H) :
    TailSourcesOn (L.restrict hl hu hb) sign j α word direction H where
  count := src.count
  cutoff := src.cutoff
  source := src.source
  domain := fun _ hz => src.domain (tail_region_inclusion hl hu hb hz)
  exact_sum := fun z hz => src.exact_sum z (tail_region_inclusion hl hu hb hz)
  root_count := src.root_count

/-- A tail transition on fewer derivative words. Restriction keeps `raw`, so each
retained child stays at that raw's lift, and the remainder is the original one. -/
private def TailTransitionOn.restrict {S S' : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn S V (E i)}
    (hl : S'.labels ⊆ S.labels) (hu : ∀ u ∈ S'.domainUses, u ∈ S.domainUses)
    (hb : S'.backstep ≤ S.backstep) (hd : S'.derivatives ⊆ S.derivatives) {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (tr : TailTransitionOn S V A E L t H K) :
    TailTransitionOn S' V A E (fun i => (L i).restrict hl hu hb) t H K where
  truncation := tr.truncation
  truncation_terms := tr.truncation_terms
  remainder := tr.remainder
  local_remainder := fun i z hz => tr.local_remainder i z
    ⟨(A.test i).ownerRegion_onTail_mono hb _ _ _ hz.1,
      (sub_le_sub_left hb (A.test i).workingAnchor).trans hz.2.1, hz.2.2⟩
  estimate := fun i word hw z hz => tr.estimate i word (hd hw) z
    ⟨(A.test i).ownerRegion_onTail_mono hb _ _ _ hz.1,
      (sub_le_sub_left hb (A.test i).workingAnchor).trans hz.2.1, hz.2.2⟩

/-- Tail bounds on a demand restrict to every request with fewer labels, words and
transitions, with no larger backward allowance. Source: 03-separation.tex:91–205; 04-calculus.tex:101–127. -/
def TailBoundsOn.restrictData {S S' : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E} {L : ∀ i, TailEvalOn S V (E i)}
    (hl : S'.labels ⊆ S.labels) (hu : ∀ u ∈ S'.domainUses, u ∈ S.domainUses)
    (hb : S'.backstep ≤ S.backstep) (hd : S'.derivatives ⊆ S.derivatives) (ht : ∀ t ∈ S'.transitions, t ∈ S.transitions)
    (TB : TailBoundsOn S V A E B L) :
    TailBoundsOn S' V A E B (fun i => (L i).restrict hl hu hb) where
    constant := TB.constant
    constant_positive := TB.constant_positive
    threshold := TB.threshold
    threshold_expressions := TB.threshold_expressions
    threshold_base := TB.threshold_base
    cap_control := by
      intro d e c hde hec hlead hf ε hε
      obtain ⟨U, hU⟩ := TB.cap_control d e c hde hec hlead hf ε hε
      exact ⟨U, fun i u hu hs => hU i u hu ((sub_le_sub_left hb (A.test i).workingAnchor).trans hs)⟩
    coverage := fun i sign α z hw h => TB.coverage i sign α z
      ⟨(sub_le_sub_left hb (A.test i).workingAnchor).trans hw.1, hw.2⟩
      (tail_demand_inclusion hl hu h)
    growth := fun i sign j α word hw z hz =>
      TB.growth i sign j α word (hd hw) z (tail_region_inclusion hl hu hb hz)
    side_growth := fun i sign j α word hw z hz hdemand =>
      TB.side_growth i sign j α word (hd hw) z
        ⟨(A.test i).ownerRegion_onTail_mono hb _ _ _ hz.1,
          (sub_le_sub_left hb (A.test i).workingAnchor).trans hz.2.1, hz.2.2⟩
        (tail_demand_inclusion hl hu hdemand)
    safe_columns := fun i u col sign j α word hw z hz point =>
      TB.safe_columns i u col sign j α word (hd hw) z
        (tail_region_inclusion hl hu hb hz) point
    sourceCount := TB.sourceCount
    sourcePrecision := TB.sourcePrecision
    sourcePrecision_positive := TB.sourcePrecision_positive
    sources := fun i sign j α hα word hw direction =>
      restrictTailSources hl hu hb (TB.sources i sign j α (tail_requested_inclusion hl hu hα) word (hd hw) direction)
    source_count := fun i sign j α hα word hw direction =>
      TB.source_count i sign j α (tail_requested_inclusion hl hu hα) word (hd hw) direction
    source_precision := fun i sign j α hα word hw direction q =>
      TB.source_precision i sign j α (tail_requested_inclusion hl hu hα) word (hd hw) direction q
    source_prefactor := fun i sign j α hα word hw direction q =>
      TB.source_prefactor i sign j α (tail_requested_inclusion hl hu hα) word (hd hw) direction q
    source_cost := fun i sign j α hα word hw direction q =>
      TB.source_cost i sign j α (tail_requested_inclusion hl hu hα) word (hd hw) direction q
    lossFactor := TB.lossFactor
    lossFactor_nonnegative := TB.lossFactor_nonnegative
    lossOffset := TB.lossOffset
    lossOffset_nonnegative := TB.lossOffset_nonnegative
    losses := fun eta c hEta hc i sign j z U hz hU hsc sign' α hα word hw hzL =>
      TB.losses eta c hEta hc i sign j z U
        hz
        hU hsc sign' α (tail_loss_inclusion hl hu hα) word (hd hw) hzL
    join_losses := fun eta c hEta hc i j z hJ sign l α hjl hα word hw hzdom hzL =>
      TB.join_losses eta c hEta hc i j z
        hJ sign l α hjl (tail_demand_inclusion hl hu hα) word (hd hw) hzdom hzL
    transitionThreshold := TB.transitionThreshold
    transitionThreshold_expressions := TB.transitionThreshold_expressions
    transitionConstant := TB.transitionConstant
    transition := fun t hmem => (TB.transition t (ht t hmem)).restrict hl hu hb hd

/-- Forgetting the chosen transitions gives existence on the smaller request.
Source: 03-separation.tex:91–147 and 04-calculus.tex:101–127,356–402. -/
theorem TailBoundsOn.restrict {S S' : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E} {L : ∀ i, TailEvalOn S V (E i)}
    (hl : S'.labels ⊆ S.labels) (hu : ∀ u ∈ S'.domainUses, u ∈ S.domainUses)
    (hb : S'.backstep ≤ S.backstep) (hd : S'.derivatives ⊆ S.derivatives) (ht : ∀ t ∈ S'.transitions, t ∈ S.transitions)
    (TB : TailBoundsOn S V A E B L) :
    Nonempty (TailBoundsOn S' V A E B (fun i => (L i).restrict hl hu hb)) := by
  exact ⟨TB.restrictData hl hu hb hd ht⟩

end Hilbert16.OwningSymbols

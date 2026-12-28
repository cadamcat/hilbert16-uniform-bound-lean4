import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Tails
/-!
# Tail bounds with one threshold and one constant

Label bounds and transitions of a tail, each with its own threshold and
constant, give the shared tail bounds with the joined threshold and the larger
constant. Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def packetSource_weaken {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {H H' : RateThreshold m} (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (S : PacketSource E sign j H) : PacketSource E sign j H' where
  mechanism := S.mechanism
  value := S.value
  support := S.support
  cost := S.cost
  costLower := S.costLower
  costLower_positive := S.costLower_positive
  cost_comparison := fun z hz hR hne => S.cost_comparison z hz (hready z.re hR) hne
  cost_positive := fun z hz hR hne => S.cost_positive z hz (hready z.re hR) hne
  prefactor := S.prefactor
  prefactor_positive := S.prefactor_positive
  precision := S.precision
  precision_positive := S.precision_positive
  estimate := fun z hz hR => S.estimate z hz (hready z.re hR)

private def tailSourcesOn_weaken {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {L : TailEvalOn S V E} {sign : Bool} {j : Fin m} {α : Space j.val}
    {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)}
    {H H' : RateThreshold m} (hready : ∀ u, H'.Ready T.path u → H.Ready T.path u)
    (src : TailSourcesOn L sign j α word direction H) :
    TailSourcesOn L sign j α word direction H' where
  count := src.count
  cutoff := src.cutoff
  source := fun q => packetSource_weaken hready (src.source q)
  domain := fun z hz => src.domain ⟨⟨hz.1.1, hz.1.2.1, hready z.re hz.1.2.2⟩, hz.2⟩
  exact_sum := fun z hz => src.exact_sum z ⟨⟨hz.1.1, hz.1.2.1, hready z.re hz.1.2.2⟩, hz.2⟩
  root_count := src.root_count

private def tailTransitionOn_toShared {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn S V (E i)}
    {t : TransitionRequest m} {H H' : RateThreshold m} {K K' : ℝ}
    (hready : ∀ i u, H'.Ready (A.test i).path u → H.Ready (A.test i).path u)
    (hK : K ≤ K')
    (tr : TailTransitionOn S V A E L t H K) :
    Blueprint.TailTransitionOn S V A E L t H' K' where
  truncation := tr.truncation
  truncation_terms := tr.truncation_terms
  remainder := tr.remainder
  local_remainder := fun i z hz =>
    tr.local_remainder i z ⟨hz.1, hz.2.1, hready i z.re hz.2.2⟩
  estimate := fun i word hw z hz => by
    have h1 := tr.estimate i word hw z ⟨hz.1, hz.2.1, hready i z.re hz.2.2⟩
    have hpos : 0 ≤ Real.exp (-t.budget * (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
      (Real.exp_pos _).le
    exact h1.trans (mul_le_mul_of_nonneg_right hK hpos)

/-- The selected terms pass to the joined threshold with their exact
local cutoff evaluations. Source: 03-separation.tex:91–147,174–205 and
04-calculus.tex:101–127,356–402. -/
def TailBoundsOn.toSharedData {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E} {L : ∀ i, TailEvalOn S V (E i)}
    (h : TailBoundsOn S V A E B L) : Blueprint.TailBoundsOn S V A E B L := by
  let K := max h.constant h.transitionConstant
  let H : RateThreshold m := ⟨h.threshold.comparisons ++ h.transitionThreshold.comparisons⟩
  have hready_label : ∀ i u, H.Ready (A.test i).path u → h.threshold.Ready (A.test i).path u :=
    fun i u hR e he => hR e (List.mem_append_left _ he)
  have hready_trans : ∀ i u, H.Ready (A.test i).path u → h.transitionThreshold.Ready (A.test i).path u :=
    fun i u hR e he => hR e (List.mem_append_right _ he)
  have h_const_le : h.constant ≤ K := le_max_left _ _
  have h_trans_le : h.transitionConstant ≤ K := le_max_right _ _
  refine {
    constant := K
    constant_positive := h.constant_positive.trans_le h_const_le
    threshold := H
    threshold_expressions := fun e he => by
      rcases List.mem_append.mp he with he1 | he2
      · exact h.threshold_expressions e he1
      · exact h.transitionThreshold_expressions e he2
    threshold_base := fun e he => List.mem_append_left _ (h.threshold_base e he)
    cap_control := h.cap_control
    coverage := fun i sign α z hw =>
      h.coverage i sign α z ⟨hw.1, hready_label i z.re hw.2⟩
    growth := fun i sign j α word hword z hz => by
      have hg := h.growth i sign j α word hword z
        ⟨⟨hz.1.1, hz.1.2.1, hready_label i z.re hz.1.2.2⟩, hz.2⟩
      have hzdom : z ∈ ((A.test i).geometry.room sign j).domain :=
        (A.test i).geometry.restrictStart_domain_subset _ (L i).room.angles hz.1.1.1
      have hs : 0 ≤ (((A.test i).geometry.determination sign j).scale j z).re :=
        ((A.test i).geometry.scale_re_positive le_rfl hzdom).le
      have he : 0 ≤ (A.test i).path.enteringExceptional j :=
        (A.test i).path.enteringExceptional_nonnegative j
      have h1 : h.constant * (((A.test i).geometry.determination sign j).scale j z).re ≤
          K * (((A.test i).geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_right h_const_le hs
      have h2 : h.constant * (A.test i).path.enteringExceptional j ≤
          K * (A.test i).path.enteringExceptional j :=
        mul_le_mul_of_nonneg_right h_const_le he
      exact hg.trans (add_le_add h1 h2)
    side_growth := fun i sign j α word hword z hz hd => by
      have hsg := h.side_growth i sign j α word hword z
        ⟨hz.1, hz.2.1, hready_label i z.re hz.2.2⟩ hd
      have hzdom : z ∈ ((A.test i).geometry.room sign j).domain :=
        (A.test i).geometry.restrictStart_domain_subset _ (L i).room.angles hz.1.1
      have hs : 0 ≤ (((A.test i).geometry.determination sign j).scale j z).re :=
        ((A.test i).geometry.scale_re_positive le_rfl hzdom).le
      have h1 : h.constant * (((A.test i).geometry.determination sign j).scale j z).re ≤
          K * (((A.test i).geometry.determination sign j).scale j z).re :=
        mul_le_mul_of_nonneg_right h_const_le hs
      exact hsg.trans h1
    transition := fun t ht =>
      tailTransitionOn_toShared hready_trans h_trans_le (h.transition t ht)
    sourceCount := h.sourceCount
    sourcePrecision := h.sourcePrecision
    sourcePrecision_positive := h.sourcePrecision_positive
    sources := fun i sign j α ha word hw direction =>
      tailSourcesOn_weaken (hready_label i) (h.sources i sign j α ha word hw direction)
    source_count := fun i sign j α ha word hw direction =>
      h.source_count i sign j α ha word hw direction
    source_precision := fun i sign j α ha word hw direction q =>
      h.source_precision i sign j α ha word hw direction q
    source_prefactor := fun i sign j α ha word hw direction q =>
      (h.source_prefactor i sign j α ha word hw direction q).trans h_const_le
    source_cost := fun i sign j α ha word hw direction q =>
      h.source_cost i sign j α ha word hw direction q
    lossFactor := h.lossFactor
    lossFactor_nonnegative := h.lossFactor_nonnegative
    lossOffset := h.lossOffset
    lossOffset_nonnegative := h.lossOffset_nonnegative
    losses := fun eta c hη hc i sign j z cost hz =>
      h.losses eta c hη hc i sign j z cost
        ((A.test i).geometry.restrictStart_domain_subset _ (L i).room.angles hz.1.1)
    join_losses := fun eta c hη hc i j z _ =>
      h.join_losses eta c hη hc i j z }

/-- Split tail bounds give the shared tail bounds.
Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,356–402. -/
theorem TailBoundsOn.toShared {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E} {L : ∀ i, TailEvalOn S V (E i)}
    (h : TailBoundsOn S V A E B L) : Nonempty (Blueprint.TailBoundsOn S V A E B L) :=
  ⟨h.toSharedData⟩

end Hilbert16.OwningSymbols

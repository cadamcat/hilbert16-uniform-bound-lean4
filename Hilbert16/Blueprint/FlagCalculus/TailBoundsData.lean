import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-!
# Uniform bounds of fixed tails on supplied packet families

Each tail is evaluated along the given packet family at its retained lifts.
Its thresholds use that family's comparison expressions. Joint estimates use
columns shared by the requested tails and packet factors. Each tail source retains
its support, cost and positive precision on the tail request. Finite formulas may
enlarge the common logarithmic loss by a nonnegative factor and offset.
Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,356–402,407–489.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The loss of a nonterminal tail factor is read where that factor
is evaluated on the usable part of its own band.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429,455–489. -/
def TailEvalOn.lossDomain {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} (L : TailEvalOn S V E) (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  if h : α.1.val < m then
    (T.geometry.room sign ⟨α.1.val, h⟩).belowSide ∩ L.domain sign α
  else L.domain sign α

/-- The loss domain lies in the tail domain.
See 03-separation.tex:174–205 and 04-calculus.tex:407–452,456–489. -/
theorem TailEvalOn.lossDomain_subset {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} (L : TailEvalOn S V E) {sign : Bool} {α : PacketLabel m}
    (_hα : (sign, α) ∈ S.labels) : L.lossDomain sign α ⊆ L.domain sign α := by
  unfold TailEvalOn.lossDomain
  split_ifs with h
  · exact Set.inter_subset_right
  · exact subset_rfl

/-- A point lies in the loss domain of a tail label when it lies at or below the side of the
label's band (band labels) and in the tail domain, as `PacketEvaluation.mem_lossDomain`.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
theorem TailEvalOn.mem_lossDomain {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {L : TailEvalOn S V E} {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (hband : ∀ h : α.1.val < m, z ∈ (T.geometry.room sign ⟨α.1.val, h⟩).belowSide)
    (hdom : z ∈ L.domain sign α) : z ∈ L.lossDomain sign α := by
  unfold TailEvalOn.lossDomain
  split_ifs with h
  · exact ⟨hband h, hdom⟩
  · exact hdom

theorem TailEvalOn.mem_room_of_mem_lossDomain {S : PacketRequest m n k b}
    {V : PacketAtlas Tag F n b} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {L : TailEvalOn S V E} {sign : Bool}
    {α : PacketLabel m} {z : ℂ} (h : α.1.val < m) (hz : z ∈ L.lossDomain sign α) :
    z ∈ (T.geometry.room sign ⟨α.1.val, h⟩).domain := by
  unfold TailEvalOn.lossDomain at hz
  rw [dif_pos h] at hz
  exact hz.1.1

theorem TailEvalOn.mem_domain_of_mem_lossDomain {S : PacketRequest m n k b}
    {V : PacketAtlas Tag F n b} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {L : TailEvalOn S V E} {sign : Bool}
    {α : PacketLabel m} {z : ℂ} (h : ¬ α.1.val < m) (hz : z ∈ L.lossDomain sign α) :
    z ∈ L.domain sign α := by
  unfold TailEvalOn.lossDomain at hz
  rwa [dif_neg h] at hz

/-- Safe-column and entering-collar estimates for a tail's actual
occurrences at a specified column of the prepared request `S`.
Source: 03-separation.tex:149–172,1380–1392 and 04-calculus.tex:46–77,101–104. -/
structure TailSafeColumnOn {D S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {T : PacketTest F n b S}
    {E : PacketEvaluation C T} (L : TailEvalOn D V E)
    (H : RateThreshold m) (K u : ℝ) : Prop where
  /-- On the chosen column each requested occurrence has the improved growth bound.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  growth : ∀ sign (j : Fin m) α, ∀ word ∈ D.derivatives,
    ∀ z ∈ T.mainRegion D H sign j α, z.re = u →
      z ∈ L.domain sign ⟨j.castSucc, α⟩ ∧
      logPlusNorm ((L.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((T.geometry.determination sign j).scale j z).re
  /-- The same improvement holds in the entering collar when the exceptional term requires it.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  entering : ∀ sign (j : Fin m) (hj : 0 < j.val) α,
    T.path.scale j u / Real.rpow (T.path.referenceLog j u) (T.geometry.sidePower + 3) <
      T.path.enteringExceptional j →
    ∀ word ∈ D.derivatives, ∀ z,
    z ∈ (T.geometry.room sign ⟨j.val - 1, by omega⟩).collar →
    z ∈ (T.geometry.room sign j).belowSide →
    T.InWindow H z.re →
    T.MainDemandAt D sign ⟨j.castSucc, α⟩ z →
    |T.path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
      T.path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
      S.collarWindowConstant * Real.log (2 + T.path.enteringExceptional j) →
      z ∈ L.domain sign ⟨j.castSucc, α⟩ ∧
      logPlusNorm ((L.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        K * ((T.geometry.determination sign j).scale j z).re

/-- Every ready interval of a jointly prepared request contains one column
for the packet factors and the finite set of prepared tail occurrences.
Source: 03-separation.tex:91–112,149–172,1380–1392 and 04-calculus.tex:46–77,101–104. -/
structure JointTailSafeColumnsOn (S : PacketRequest m n k b)
    {C : PacketCore Tag F n b} {ι : Type}
    (A : ControlledPacketTests F b S ι) (E : ∀ i, PacketEvaluation C (A.test i))
    {σ : Type} [Finite σ] (demand : σ → PacketRequest m n k b) (V : σ → PacketAtlas Tag F n b)
    (L : ∀ t i, TailEvalOn (demand t) (V t) (E i)) where
  /-- One comparison list serves all the selected tails on the column.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  columnThreshold : RateThreshold m
  /-- Each comparison uses a rate or gap of the controlled family.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  columnThreshold_expressions : ∀ e ∈ columnThreshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  /-- One growth constant works for those finitely many tails.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  columnConstant : ℝ
  /-- The common growth constant can be taken strictly positive.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  columnConstant_positive : 0 < columnConstant
  /-- The chosen column works simultaneously for the packet and all the selected tails.
  See 03-separation.tex:149–172 and 04-calculus.tex:59–71,101–109. -/
  safe_columns : ∀ i a, (A.test i).geometry.commonStart < a →
    (∀ u ∈ Icc a (a + S.safeIntervalLength), (A.test i).InWindow columnThreshold u) →
    ((∀ z, (A.test i).InWindow columnThreshold z.re →
        (A.test i).CoverAt (E i).domain (E i).backgroundRawDomain z) ∧
      ∀ t sign (j : Fin m) α,
        (A.test i).mainRegion (demand t) columnThreshold sign j α ⊆
          (L t i).domain sign ⟨j.castSucc, α⟩) →
    ∃ u ∈ Icc a (a + S.safeIntervalLength),
      SafeColumn (E i) columnThreshold columnConstant u ∧
      ∀ t, TailSafeColumnOn (L t i) columnThreshold columnConstant u

/-- Uniform bounds of a tail on the finite demand `S`, along a family with the
packet's differentiated bounds `B`. The finite demand sets the paid window.
Source: 03-separation.tex:91–205; 04-calculus.tex:101–127,356–402. -/
structure TailBoundsOn (S : PacketRequest m n k b) (V : PacketAtlas Tag F n b)
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (L : ∀ i, TailEvalOn S V (E i)) where
  constant : ℝ
  constant_positive : 0 < constant
  threshold : RateThreshold m
  threshold_expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  /-- The common flag comparison must hold on S's own forward interval.
  Source: 02-flags.tex:470–487 and 04-calculus.tex:46–57,766–786. -/
  cap_control : FamilyCapControl (fun i => (A.test i).onTail S (L i).room)
  /-- One threshold covers all tail uses on the interval prescribed by S.
  Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,356–402. -/
  coverage : ∀ i sign α (z : ℂ), ((A.test i).onTail S (L i).room).InWindow threshold z.re →
    (A.test i).MainDemandAt S sign α z → z ∈ (L i).domain sign α
  threshold_base : ∀ e ∈ B.threshold.comparisons, e ∈ threshold.comparisons
  /-- The estimate uses the time cut of this finite tail demand.
  Source: 03-separation.tex:91–112,149–172 and 04-calculus.tex:46–77. -/
  growth : ∀ i sign (j : Fin m) α, ∀ word ∈ S.derivatives,
    ∀ z ∈ ((A.test i).onTail S (L i).room).mainRegion S threshold sign j α,
      logPlusNorm (((L i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        constant * (((A.test i).geometry.determination sign j).scale j z).re +
          constant * (A.test i).path.enteringExceptional j
  /-- The estimate uses the time cut of this finite tail demand.
  Source: 03-separation.tex:91–112,149–172 and 04-calculus.tex:46–77. -/
  side_growth : ∀ i sign (j : Fin m) α, ∀ word ∈ S.derivatives,
    ∀ z ∈ ((A.test i).onTail S (L i).room).admittedRegion threshold sign j .fringe,
    (A.test i).MainDemandAt S sign ⟨j.castSucc, α⟩ z →
      logPlusNorm (((L i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
        constant * (((A.test i).geometry.determination sign j).scale j z).re
  transition : ∀ t ∈ S.transitions, TailTransitionOn S V A E L t threshold constant
  sourceCount : ℕ
  sourcePrecision : ℝ
  sourcePrecision_positive : 0 < sourcePrecision
  /-- Decompose the differentiated defect wherever the tail label is requested, including an
  owned use.
  See 03-separation.tex:174–205 and 04-calculus.tex:101–109,407–429. -/
  sources : ∀ i sign (j : Fin m) α, S.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
    ∀ word ∈ S.derivatives, ∀ direction,
      TailSourcesOn (L i) sign j α word direction threshold
  source_count : ∀ i sign j α ha word hw direction,
    (sources i sign j α ha word hw direction).count ≤ sourceCount
  source_precision : ∀ i sign j α ha word hw direction q,
    sourcePrecision ≤ ((sources i sign j α ha word hw direction).source q).precision
  source_prefactor : ∀ i sign j α ha word hw direction q,
    ((sources i sign j α ha word hw direction).source q).prefactor ≤ constant
  source_cost : ∀ i sign j α ha word hw direction q,
    sourcePrecision ≤ ((sources i sign j α ha word hw direction).source q).costLower
  /-- A common finite factor for the logarithmic losses of the fixed formulas.
  Source: 04-calculus.tex:407–415,435–448. -/
  lossFactor : ℝ
  lossFactor_nonnegative : 0 ≤ lossFactor
  /-- A common additive logarithmic loss for the fixed formulas.
  Source: 03-separation.tex:93–103; 04-calculus.tex:407–415,435–448. -/
  lossOffset : ℝ
  lossOffset_nonnegative : 0 ≤ lossOffset
  /-- Tail factors are loss-controlled wherever the packet's factors are: a tail
  function is a local formula in the packet's functions and current scales.
  Source: 04-calculus.tex:407–415,455–489. -/
  losses : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
    ∀ i sign (j : Fin m) z cost,
    z ∈ ((A.test i).onTail S (L i).room).admittedRegion threshold sign j .band →
    NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData
      eta c i sign j z cost →
    (∀ sign' (j' l : Fin m), j' ≤ l →
      z ∈ ((A.test i).geometry.room sign' j').domain →
      |(((A.test i).geometry.determination sign' j').scale l z).re| +
        logPlusNorm (((A.test i).geometry.determination sign' j').scale l z) ≤ eta * cost + c) →
    ∀ sign' α, (A.test i).MainLossDemandAt S sign' α z →
    ∀ word ∈ S.derivatives, z ∈ (L i).lossDomain sign' α →
      logPlusNorm (((L i).raw sign' α).jet word z) ≤
        lossFactor * (eta * cost + c) + lossOffset
  /-- Later-band tail factors have the same fixed factor and offset at every
  numerical loss level. Source: 03-separation.tex:197–202; 04-calculus.tex:425–429. -/
  join_losses : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
    ∀ i (j : Fin m) (z : ℂ), ((A.test i).onTail S (L i).room).InWindow threshold z.re →
    JoinFactorsBoundedAt A E i j z (eta * (A.test i).path.joinCost j z.re + c) →
    ∀ sign (l : Fin m) (α : Space l.val), j < l →
    (A.test i).MainDemandAt S sign ⟨l.castSucc, α⟩ z →
    ∀ word ∈ S.derivatives, z ∈ ((A.test i).geometry.room sign l).domain →
    z ∈ (L i).domain sign ⟨l.castSucc, α⟩ →
      logPlusNorm (((L i).raw sign ⟨l.castSucc, α⟩).jet word z) ≤
        lossFactor * (eta * (A.test i).path.joinCost j z.re + c) + lossOffset

/-- The individual estimates and simultaneous safe columns of a finite
collection are for the same tail evaluations.
Source: 03-separation.tex:91–112,149–172; 04-calculus.tex:46–77,101–104,291–312. -/
structure JointTailBoundsOn (S : PacketRequest m n k b)
    {C : PacketCore Tag F n b} {ι : Type}
    (A : ControlledPacketTests F b S ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E)
    {σ : Type} [Finite σ] (demand : σ → PacketRequest m n k b) (V : σ → PacketAtlas Tag F n b)
    (L : ∀ t i, TailEvalOn (demand t) (V t) (E i)) extends JointTailSafeColumnsOn S A E demand V L where
  /-- Each individual tail retains its estimates with the same evaluations used for the joint
  columns.
  See 04-calculus.tex:46–71,101–109,356–402. -/
  tail : ∀ t, TailBoundsOn (demand t) (V t) A E B (L t)

end Hilbert16.Blueprint

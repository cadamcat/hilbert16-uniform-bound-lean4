import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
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

end Hilbert16.Blueprint

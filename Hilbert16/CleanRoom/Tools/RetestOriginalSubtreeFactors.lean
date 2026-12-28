import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.IdentityBoundsTransport
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestOriginalSubtreeCore
import Hilbert16.CleanRoom.Tools.RetestOriginalSubtreeSources
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.RootBackstep
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
/-! # Original relative source factors of literal raw subtrees -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Filter Classical Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open private preparedSubtreeBounds preparedTailDomain from Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {hp : 0 < p.val} {π : Space p.val}
  {R W : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
  (hW : (tailRequested p π R).Refines W) {ι : Type} (A : ControlledPacketTests F b W ι)
  (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
  (X : TailBoundsOn (tailRequested p π R) (originalSubtreeCore C D p hp π).atlas A E B
    (fun i => (originalSubtreeCore C D p hp π).evaluate R hR W hW (A.test i) (E i)))

/-- The selected source list of the literal subtree, reading precisely
the original terms at the retained prefix and no terms elsewhere. -/
def originalSubtreeSources (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (ha : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc,α⟩)
    (word : List (ComplexDerivativeSlot (n+k))) (hw : word ∈ (tailRequested p π R).derivatives)
    (direction : DefectDirection (n+k)) :
    TailSourcesOn ((originalSubtreeCore C D p hp π).evaluate R hR W hW (A.test i) (E i))
      sign j α word direction X.threshold :=
  if h : UnderPrefix p π ⟨j.castSucc,α⟩ then
    originalSubtreeSourcesUnder hR hW A E B X.threshold X.threshold_base i sign j α ha word hw direction h
  else originalSubtreeSourcesOutside hR hW A E X.threshold i sign j α word direction h

theorem originalSubtreeSources_under (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (ha : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc,α⟩)
    (word : List (ComplexDerivativeSlot (n+k))) (hw : word ∈ (tailRequested p π R).derivatives)
    (direction : DefectDirection (n+k)) (h : UnderPrefix p π ⟨j.castSucc,α⟩) :
    originalSubtreeSources hR hW A E B X i sign j α ha word hw direction =
      originalSubtreeSourcesUnder hR hW A E B X.threshold X.threshold_base i sign j α ha word hw direction h := by
  simp [originalSubtreeSources,h]

theorem originalSubtreeSources_outside (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (ha : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc,α⟩)
    (word : List (ComplexDerivativeSlot (n+k))) (hw : word ∈ (tailRequested p π R).derivatives)
    (direction : DefectDirection (n+k)) (h : ¬ UnderPrefix p π ⟨j.castSucc,α⟩) :
    originalSubtreeSources hR hW A E B X i sign j α ha word hw direction =
      originalSubtreeSourcesOutside hR hW A E X.threshold i sign j α word direction h := by
  simp [originalSubtreeSources,h]

/-- Retain all the actual quantitative subtree bounds and use the exact
original relative source factors on the very same selected evaluation. -/
def originalSubtreeBoundsWithSources (constant : B.constant ≤ X.constant) :
    TailBoundsOn (tailRequested p π R) (originalSubtreeCore C D p hp π).atlas A E B
      (fun i => (originalSubtreeCore C D p hp π).evaluate R hR W hW (A.test i) (E i)) where
  __ := X
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := originalSubtreeSources hR hW A E B X
  source_count := by
    intro i sign j α ha word hw direction
    by_cases h : UnderPrefix p π ⟨j.castSucc,α⟩
    · rw [originalSubtreeSources_under hR hW A E B X i sign j α ha word hw direction h]
      exact B.source_count i sign j (.raw sign ⟨j.castSucc,α⟩) _ word _ direction
    · rw [originalSubtreeSources_outside hR hW A E B X i sign j α ha word hw direction h]
      exact Nat.zero_le _
  source_precision := by
    intro i sign j α ha word hw direction
    by_cases h : UnderPrefix p π ⟨j.castSucc,α⟩
    · rw [originalSubtreeSources_under hR hW A E B X i sign j α ha word hw direction h]
      intro s
      exact B.source_precision i sign j (.raw sign ⟨j.castSucc,α⟩) _ word _ direction s
    · rw [originalSubtreeSources_outside hR hW A E B X i sign j α ha word hw direction h]
      exact fun q => Fin.elim0 q
  source_prefactor := by
    intro i sign j α ha word hw direction
    by_cases h : UnderPrefix p π ⟨j.castSucc,α⟩
    · rw [originalSubtreeSources_under hR hW A E B X i sign j α ha word hw direction h]
      intro s
      exact (B.source_prefactor i sign j (.raw sign ⟨j.castSucc,α⟩) _ word _ direction s).trans constant
    · rw [originalSubtreeSources_outside hR hW A E B X i sign j α ha word hw direction h]
      exact fun q => Fin.elim0 q
  source_cost := by
    intro i sign j α ha word hw direction
    by_cases h : UnderPrefix p π ⟨j.castSucc,α⟩
    · rw [originalSubtreeSources_under hR hW A E B X i sign j α ha word hw direction h]
      intro s
      exact B.source_cost_lower i sign j (.raw sign ⟨j.castSucc,α⟩) _ word _ direction s
    · rw [originalSubtreeSources_outside hR hW A E B X i sign j α ha word hw direction h]
      exact fun q => Fin.elim0 q

/-- A paid subtree source is the very same original packet source on a
possibly smaller region, with identical mechanism, cost and precision. -/
theorem originalSubtreeSource_origin (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (ha : (tailRequested p π R).RequestedMainLabel sign ⟨j.castSucc,α⟩)
    (word : List (ComplexDerivativeSlot (n+k))) (hw : word ∈ (tailRequested p π R).derivatives)
    (direction : DefectDirection (n+k))
    (q : Fin (originalSubtreeSources hR hW A E B X i sign j α ha word hw direction).count) :
    let src := originalSubtreeSources hR hW A E B X i sign j α ha word hw direction
    ∃ s : PacketSourceIndex B.toUniformPacketBounds,
      s.member = i ∧ s.sign = sign ∧ s.band = j ∧
      HEq (src.source q).mechanism s.term.mechanism ∧ (src.source q).cost = s.term.cost ∧
      (src.source q).precision = s.term.precision ∧ (src.source q).costLower = s.term.costLower ∧
      src.active q ⊆ s.active := by
  dsimp only
  revert q
  by_cases h : UnderPrefix p π ⟨j.castSucc,α⟩
  · rw [originalSubtreeSources_under hR hW A E B X i sign j α ha word hw direction h]
    intro q
    let s : PacketSourceIndex B.toUniformPacketBounds :=
      ⟨i,sign,j,.raw sign ⟨j.castSucc,α⟩,
        Or.inl ⟨α,rfl,tail_requested_inclusion hW.1 hW.2.2.2.1 ha⟩,
        word,hW.2.2.1 hw,direction,q⟩
    refine ⟨s,rfl,rfl,rfl,HEq.rfl,rfl,rfl,rfl,?_⟩
    intro z hz
    exact ⟨originalSubtree_mainRegion (D := D) (hp := hp) hR hW A E B X.threshold i sign j α X.threshold_base hz.1,hz.2⟩
  · rw [originalSubtreeSources_outside hR hW A E B X i sign j α ha word hw direction h]
    exact fun q => Fin.elim0 q

/-- The repaired source list has reserve and relative factor exactly one. -/
theorem originalSubtreeBounds_factor (constant : B.constant ≤ X.constant) :
    TailSourceFactorOutput B (originalSubtreeBoundsWithSources hR hW A E B X constant).toTailLabelBoundsOn 1 := by
  let TB := originalSubtreeBoundsWithSources hR hW A E B X constant
  refine ⟨zero_le_one,by change 1 * B.sourcePrecision ≤ B.sourcePrecision; simp,?_,?_⟩
  · refine ⟨B.joinReserve,le_rfl,B.joinReserve_lt_one,?_⟩
    intro i sign j α ha word hw direction q node hn
    obtain ⟨s,hi,hs,hj,hm,hcost,hprecision,hlower,active⟩ :=
      originalSubtreeSource_origin hR hW A E B X i sign j α ha word hw direction q
    have mechanism : s.term.mechanism.joinIndex = some node := by
      cases hi
      cases hs
      cases hj
      rw [← eq_of_heq hm]
      exact hn
    exact ⟨s,mechanism,hi,hs,hj,active,by dsimp only [originalSubtreeBoundsWithSources]; rw [hprecision,hlower]⟩
  · intro i sign j α ha word hw direction q
    obtain ⟨s,hi,hs,hj,hm,hcost,hprecision,hlower,active⟩ :=
      originalSubtreeSource_origin hR hW A E B X i sign j α ha word hw direction q
    exact ⟨s,hi,hs,hj,hm,hcost,by dsimp only [originalSubtreeBoundsWithSources]; rw [hprecision,one_mul],by dsimp only [originalSubtreeBoundsWithSources]; rw [hlower,one_mul],active⟩

/-- A literal original subtree has the actual original relative
source factor on every controlled family of its prepared demand. -/
theorem originalSubtree_factorTransport (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (π : Space p.val) :
    TailFactorTransport (originalSubtreeCore C D p hp π) (fun _ => 1) := by
  intro R hR hG W hW ι A E B K growth side
  obtain ⟨B',output⟩ := PreparedBoundsTransport.identity C ι (tailRequested p π R) W hW A E K B growth side
  obtain ⟨κ,c,hκ,hc,cut,join⟩ := output.loss_transport
  let X := preparedSubtreeBounds (PreparedPacketEvaluationMap.identity C) p π hR hW A E B B' output rfl
    κ c hκ hc cut join
  exact ⟨originalSubtreeBoundsWithSources hR hW A E B X (le_max_left _ _),
    originalSubtreeBounds_factor hR hW A E B X (le_max_left _ _)⟩

/-- Identity preparation preserves the selected subtree domains at the
same backstep. -/
theorem originalSubtree_backstep (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (π : Space p.val) :
    TailBackstepStable (originalSubtreeCore C D p hp π) where
  demand _ _ _ _ _ := rfl
  domain _ _ _ _ _ _ _ _ _ _ := rfl
  side _ _ _ _ := rfl
  covers R _ W hw T E z cover sign α used := by
    change z ∈ preparedTailDomain ((PreparedPacketEvaluationMap.identity C).evaluateOverlay hw E) p π sign α
    unfold preparedTailDomain
    split
    · exact cover.1 sign α (tail_demand_inclusion hw.1 hw.2.2.2.1 used)
    · exact Set.mem_univ _

#print axioms originalSubtree_factorTransport
#print axioms originalSubtree_backstep

end Hilbert16.OwningSymbols

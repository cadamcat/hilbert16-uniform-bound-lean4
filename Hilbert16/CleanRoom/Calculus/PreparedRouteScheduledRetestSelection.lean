import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestNarrowChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Root
/-! # Synchronized selections in the finite retest -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

def ScheduledPreparedEndpoint.selectAnchors (E : ScheduledPreparedEndpoint source) (s : ℕ → ℕ) (grows : StrictMono s) : ScheduledPreparedEndpoint source :=
  (ScheduledPreparedChain.subsequence E.chain s grows).endpoint

private theorem ScheduledPreparedEndpoint.selectAnchors_path (E : ScheduledPreparedEndpoint source) (s : ℕ → ℕ) (grows : StrictMono s) :
    (E.selectAnchors s grows).path = ScheduledPreparedPosition.append E E.path .select id s grows := by
  cases E
  rfl

/-- Every stage of a calculation remains a stage after a cofinal
selection of its anchors. -/
theorem ScheduledPreparedEndpoint.Earlier.selectAnchors {Q E : ScheduledPreparedEndpoint source} (h : Q.Earlier E) (s : ℕ → ℕ)
    (grows : StrictMono s) : Q.Earlier (E.selectAnchors s grows) := by
  unfold ScheduledPreparedEndpoint.Earlier
  rw [E.selectAnchors_path]
  rcases h with rfl | ⟨q,mem,rfl⟩
  · exact Or.inr ⟨_,List.mem_append_right _ (List.mem_singleton_self _),rfl⟩
  · exact Or.inr ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨q,mem,rfl⟩),rfl⟩

namespace ScheduledPreparedRetention

variable {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {old new anchor before : ℕ → ℕ} (hold : StrictMono old) (hnew : StrictMono new)

def selectAnchors : ScheduledPreparedRetention (E.selectAnchors old hold) (D.selectAnchors new hnew) where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := p.slot
  zero := p.zero
  base := p.base
  original := p.original
  originalFree := p.originalFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

/-- Synchronized subsequences preserve the actual real room and its
signed coefficient germs, with the two anchors compared at the same
old clock. Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–48,256–262`. -/
theorem sameStage_selectAnchors {compare : Fin (E.d + 1) → Prop}
    (matched : p.SameStage before compare) (strict : StrictMono anchor)
    (clock : ∀ᶠ a in atTop, before (new a) = old (anchor a)) :
    (p.selectAnchors hold hnew).SameStage anchor compare := by
  obtain ⟨_, points, indices, room, arrays⟩ := matched
  refine ⟨strict, ?_, ?_, ?_, arrays⟩
  · filter_upwards [hnew.tendsto_atTop.eventually points, clock] with a states same
    change p.project (D.anchors.point (new a)) = E.anchors.point (old (anchor a))
    rw [← same]
    exact states
  · filter_upwards [hnew.tendsto_atTop.eventually indices, clock] with a states same
    change D.chain.index (new a) = E.chain.index (old (anchor a))
    rw [← same]
    exact states
  · obtain ⟨r, hr, room⟩ := room
    refine ⟨r, hr, ?_⟩
    filter_upwards [hnew.tendsto_atTop.eventually room] with a ha
    obtain ⟨ε, positive, checks⟩ := ha
    refine ⟨ε, positive, fun x ordinary free => ?_⟩
    have read := checks x ordinary free
    exact ⟨read.target, read.original, read.map, read.scale, read.value⟩

/-- A synchronized selection is one additional retest instruction: old
prefixes retain their actual maps and clocks, and the final two selected
subsequences still match at the original stage. Source:
`04-calculus.tex:1107–1137`, `05-elimination.tex:254–269`. -/
theorem chronological_selectAnchors_of_stage {compare : SlotComparison source}
    (matched : p.Chronological before compare)
    (clock : ∀ᶠ a in atTop, before (new a) = old (anchor a))
    (stage : let out := p.selectAnchors hold hnew
      out.SameStage anchor (compare _ _ out)) :
    (p.selectAnchors hold hnew).Chronological anchor compare := by
  refine ⟨stage, matched.2.1, ?_⟩
  let oldStep := fun x : ScheduledPreparedPosition source (E.n + E.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ old, x.strict.comp hold⟩ : ScheduledPreparedPosition source (E.n + E.k))
  let newStep := fun x : ScheduledPreparedPosition source (D.n + D.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ new, x.strict.comp hnew⟩ : ScheduledPreparedPosition source (D.n + D.k))
  obtain ⟨skip, bound, selected, matchedSteps⟩ := matched.2.2
  refine ⟨skip, bound, fun hs => ScheduledPreparedPosition.append_preserves_leading_selection (selected hs), ?_⟩
  change List.Forall₂ _ (E.path.map oldStep ++ [⟨E, .select, id, old, hold⟩])
    ((ScheduledPreparedPosition.append D D.path .select id new hnew).drop skip)
  rw [ScheduledPreparedPosition.drop_leading_selection_append bound selected]
  apply List.rel_append
  · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (matchedSteps.imp ?_))
    intro beforeE beforeD receipt
    obtain ⟨g, seq, stage, same, step, indices, deep, maps⟩ := receipt
    refine ⟨g, seq, stage, same, step, ?_, deep, ?_⟩
    · filter_upwards [hnew.tendsto_atTop.eventually indices, clock] with a compatible align
      change seq (beforeD.index (new a)) = beforeE.index (old (anchor a))
      rw [← align]
      exact compatible
    · exact hnew.tendsto_atTop.eventually maps
  · apply List.Forall₂.cons _ List.Forall₂.nil
    refine ⟨p, before, matched.1, ⟨HEq.rfl, HEq.rfl, matched.2.1, rfl⟩, ?_, clock, matched.earlier, ?_⟩
    · simp [ScheduledPreparedRetention.step]
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl

/-- Synchronized subsequences preserve the full signed comparison
and carry their selected earlier positions.
Source: `04-calculus.tex:1121–1133`. -/
theorem chronological_selectAnchors (matched : p.Chronological before) (strict : StrictMono anchor)
    (clock : ∀ᶠ a in atTop, before (new a) = old (anchor a)) :
    (p.selectAnchors hold hnew).Chronological anchor := by
  exact p.chronological_selectAnchors_of_stage hold hnew matched clock
    (p.sameStage_selectAnchors hold hnew matched.1 strict clock)

/-- The refined identity selection matches the old explicit selection
on the clock which already follows its old indices.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:254–269`. -/
theorem reach_retested_selection_chronological_zero {s : ℕ → ℕ} (strict : StrictMono s)
    (prior : p.Chronological (old ∘ s) (fun _ _ g => g.zeroCoefficients)) :
    let out := p.selectAnchors hold strictMono_id
    p.sameInsertion out ∧ out.Chronological s (fun _ _ g => g.zeroCoefficients) := by
  have clock : ∀ᶠ a in atTop, (old ∘ s) (id a) = old (s a) := Eventually.of_forall fun _ => rfl
  have stage := p.sameStage_selectAnchors hold strictMono_id prior.1 strict clock
  exact ⟨⟨HEq.rfl, HEq.rfl, prior.2.1, rfl⟩,
    p.chronological_selectAnchors_of_stage hold strictMono_id prior clock stage⟩

#print axioms reach_retested_selection_chronological_zero

/-- Dropping an initial segment of the refined clock makes the eventual
anchor alignment literal on both synchronized selections.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:35–48,256–262`. -/
theorem exists_literal_selection (matched : p.Chronological before) :
    ∃ (old new : ℕ → ℕ) (ho : StrictMono old) (hn : StrictMono new),
      (p.selectAnchors ho hn).Chronological id ∧
        ∀ a, (p.selectAnchors ho hn).project ((D.selectAnchors new hn).anchors.point a) =
          (E.selectAnchors old ho).anchors.point a := by
  obtain ⟨N, aligned⟩ := eventually_atTop.mp matched.1.anchors
  let new := fun a => a + N
  have hn : StrictMono new := fun _ _ h => Nat.add_lt_add_right h _
  let old := before ∘ new
  have ho : StrictMono old := matched.1.strict.comp hn
  refine ⟨old, new, ho, hn, p.chronological_selectAnchors ho hn matched strictMono_id ?_, ?_⟩
  · exact Eventually.of_forall fun _ => rfl
  · intro a
    change p.project (D.anchors.point (new a)) = E.anchors.point (before (new a))
    exact aligned (new a) (Nat.le_add_left _ _)

#print axioms sameStage_selectAnchors
#print axioms chronological_selectAnchors
#print axioms exists_literal_selection

end ScheduledPreparedRetention

end Hilbert16.CleanRoom

import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
/-! # Synchronized selections in the finite retest -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

def Endpoint.selectAnchors (E : Endpoint source) (s : ℕ → ℕ) (grows : StrictMono s) : Endpoint source :=
  (StageChain.subsequence E.history.chain s grows).endpoint

private theorem Endpoint.selectAnchors_path (E : Endpoint source) (s : ℕ → ℕ) (grows : StrictMono s) :
    (E.selectAnchors s grows).path = Position.append E E.path .select id s := by
  cases E
  rfl

theorem Endpoint.first_selectAnchors (E : Endpoint source) (s : ℕ → ℕ) (grows : StrictMono s) :
    (E.selectAnchors s grows).first = E.first := by
  unfold Endpoint.first
  rw [E.selectAnchors_path]
  cases E.path <;> rfl

/-- Every stage of a calculation remains a stage after a cofinal
selection of its anchors. -/
theorem Endpoint.Earlier.selectAnchors {Q E : Endpoint source} (h : Q.Earlier E) (s : ℕ → ℕ)
    (grows : StrictMono s) : Q.Earlier (E.selectAnchors s grows) := by
  unfold Endpoint.Earlier
  rw [E.selectAnchors_path]
  rcases h with rfl | ⟨q,mem,rfl⟩
  · exact Or.inr ⟨_,List.mem_append_right _ (List.mem_singleton_self _),rfl⟩
  · exact Or.inr ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨q,mem,rfl⟩),rfl⟩

private theorem forall₂_append {X : Type*} {Y : Type*} {rel : X → Y → Prop}
    {xs xs' : List X} {ys ys' : List Y}
    (h : List.Forall₂ rel xs ys) (h' : List.Forall₂ rel xs' ys') :
    List.Forall₂ rel (xs ++ xs') (ys ++ ys') := by
  induction h with
  | nil => exact h'
  | cons hxy _ ih => exact List.Forall₂.cons hxy ih

namespace Retention

variable {E D : Endpoint source} (p : Retention E D)
  {old new anchor before : ℕ → ℕ} (hold : StrictMono old) (hnew : StrictMono new)

def selectAnchors : Retention (E.selectAnchors old hold) (D.selectAnchors new hnew) where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := p.slot
  zero := p.zero
  base := p.base
  original := p.original
  oldFree := p.oldFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

/-- Synchronized subsequences preserve the actual real room and its
signed coefficient germs, with the two anchors compared at the same
old clock. Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–48,256–262`. -/
theorem sameStage_selectAnchors (matched : p.SameStage before) (strict : StrictMono anchor)
    (clock : ∀ᶠ a in atTop, before (new a) = old (anchor a)) :
    (p.selectAnchors hold hnew).SameStage anchor := by
  obtain ⟨_, points, indices, room, arrays⟩ := matched
  refine ⟨strict, ?_, ?_, ?_, arrays⟩
  · filter_upwards [hnew.tendsto_atTop.eventually points, clock] with a states same
    change p.project (D.anchors.point (new a)) = E.anchors.point (old (anchor a))
    rw [← same]
    exact states
  · filter_upwards [hnew.tendsto_atTop.eventually indices, clock] with a states same
    change D.index (new a) = E.index (old (anchor a))
    rw [← same]
    exact states
  · obtain ⟨r, hr, room⟩ := room
    exact ⟨r, hr, hnew.tendsto_atTop.eventually room⟩

/-- A synchronized selection is one additional retest instruction: old
prefixes retain their actual maps and clocks, and the final two selected
subsequences still match at the original stage. Source:
`04-calculus.tex:1107–1137`, `05-elimination.tex:254–269`. -/
theorem chronological_selectAnchors (matched : p.chronological before) (strict : StrictMono anchor)
    (clock : ∀ᶠ a in atTop, before (new a) = old (anchor a)) :
    (p.selectAnchors hold hnew).chronological anchor := by
  refine ⟨p.sameStage_selectAnchors hold hnew matched.1 strict clock, matched.2.1, ?_⟩
  let oldStep := fun x : Position source (E.n + E.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ old⟩ : Position source (E.n + E.k))
  let newStep := fun x : Position source (D.n + D.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ new⟩ : Position source (D.n + D.k))
  obtain ⟨skip, bound, selected, matchedSteps⟩ := matched.2.2
  refine ⟨skip, bound, fun hs => Position.append_preserves_leading_selection (selected hs), ?_⟩
  change List.Forall₂ _ (E.path.map oldStep ++ [⟨E, .select, id, old⟩])
    ((Position.append D D.path .select id new).drop skip)
  rw [Position.drop_leading_selection_append bound selected]
  apply forall₂_append
  · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (matchedSteps.imp ?_))
    intro beforeE beforeD receipt
    obtain ⟨g, seq, stage, same, step, indices, maps⟩ := receipt
    refine ⟨g, seq, stage, same, step, ?_, ?_⟩
    · filter_upwards [hnew.tendsto_atTop.eventually indices, clock] with a compatible align
      change seq (beforeD.index (new a)) = beforeE.index (old (anchor a))
      rw [← align]
      exact compatible
    · exact hnew.tendsto_atTop.eventually maps
  · apply List.Forall₂.cons _ (List.Forall₂.nil)
    refine ⟨p, before, matched.1, ⟨HEq.rfl, HEq.rfl, matched.2.1, rfl⟩, ?_, clock, ?_⟩
    · simp [Retention.step]
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl

/-- Synchronized selection preserves both the ordinary exact replay and
the replay with additional quiet scalar names. -/
theorem general_selectAnchors (matched : p.Chronological before) (strict : StrictMono anchor)
    (clock : ∀ᶠ a in atTop, before (new a) = old (anchor a)) :
    (p.selectAnchors hold hnew).Chronological anchor := by
  rcases matched.2.2 with plain | embedded
  · exact (p.chronological_selectAnchors hold hnew ⟨matched.1,matched.2.1,plain⟩ strict clock).general
  refine ⟨p.sameStage_selectAnchors hold hnew matched.1 strict clock,matched.2.1,Or.inr ?_⟩
  let oldStep := fun x : Position source (E.n + E.k) =>
    (⟨x.before,x.instruction,x.input ∘ id,x.index ∘ old⟩ : Position source (E.n+E.k))
  let newStep := fun x : Position source (D.n + D.k) =>
    (⟨x.before,x.instruction,x.input ∘ id,x.index ∘ new⟩ : Position source (D.n+D.k))
  unfold EmbeddedSteps
  change PairedPaths _ _ (E.path.map oldStep ++ [⟨E,.select,id,old⟩])
    (D.path.map newStep ++ [⟨D,.select,id,new⟩])
  apply PairedPaths.append
  · refine embedded.map oldStep newStep ?_ ?_
    · intro oldPos newPos receipt
      obtain ⟨g,s,stage,same,step,slots,name,indices,maps⟩ := receipt
      refine ⟨g,s,stage,same,step,slots,name,?_,?_⟩
      · filter_upwards [hnew.tendsto_atTop.eventually indices,clock] with a compatible align
        change s (newPos.index (new a)) = oldPos.index (old (anchor a))
        rw [← align]
        exact compatible
      · exact hnew.tendsto_atTop.eventually maps
    · intro b qb
      exact qb
  · refine .pair ?_ .nil
    refine ⟨p,before,matched.1,⟨HEq.rfl,HEq.rfl,matched.2.1,rfl⟩,?_,?_,trivial,clock,?_⟩
    · simp [Retention.step]
    · intro i
      exact ⟨i,rfl,rfl⟩
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl

#print axioms general_selectAnchors

#print axioms sameStage_selectAnchors
#print axioms chronological_selectAnchors

end Retention

end Hilbert16.CleanRoom

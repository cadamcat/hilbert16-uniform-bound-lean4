import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestFiniteCorrection
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedRealRetainedComparison
import Hilbert16.CleanRoom.Tools.ReferenceComparisonBox
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
/-! # Synchronizing physical and refined reference corrections -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}

set_option maxHeartbeats 6000000 in
/-- The suffix maps in the chronological receipt can be generated
from the actual primitive real comparison. -/
theorem StageReceipts.chronological_of_real_primitive {skip : ℕ} (receipt : p.StageReceipts skip)
    (stage : p.SameStage sub) (pass : p.Passive)
    (bound : skip ≤ 1) (selected : skip = 1 → D.instructions[0]? = some .select)
    {g : Retention E.first D.first} {u : ℕ → ℕ} (primitive : g.Primitive u)
    (insertion : p.sameInsertion g) : p.chronological sub := by
  have len : D.path.length = E.path.length + skip := by
    have eq := receipt.length_eq
    rw [List.length_drop] at eq
    by_cases hs : skip ≤ D.path.length
    · omega
    · have : skip = 1 := by omega
      have first := selected this
      have lt := (List.getElem?_eq_some_iff.mp first).choose
      simp [Endpoint.instructions] at lt
      omega
  have base := initial_real_matchesAlongFree primitive insertion bound selected
  apply chronological.of_stageReceipts stage pass receipt bound selected
  intro old new oldMem newMem aligned q t qstage ins step
  obtain ⟨a,oldGet⟩ := List.mem_iff_getElem?.mp oldMem
  obtain ⟨b,newGet⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_drop newMem)
  have same : b = a+skip := by
    rw [D.ordered b new newGet,E.ordered a old oldGet] at aligned
    omega
  subst b
  have oldEq : old.before = E.atStep a := by simp [Endpoint.atStep,oldGet]
  have newEq : new.before = D.atStep (a+skip) := by simp [Endpoint.atStep,newGet]
  have ha := (List.getElem?_eq_some_iff.mp oldGet).choose
  rw [← Endpoint.inputAt_before oldMem,← Endpoint.inputAt_before (List.mem_of_mem_drop newMem)]
  exact receipt.maps_at_endpoints len stage pass (receipt.count_at bound selected) base ha.le oldEq newEq
    (Endpoint.before_earlier oldMem) (Endpoint.before_earlier (List.mem_of_mem_drop newMem)) q ins

set_option backward.isDefEq.respectTransparency false in
/-- The same primitive and the same matched chronological positions
remain after synchronized cofinal selections on both charts. -/
theorem chronological.paired_selected_start (chron : p.chronological sub)
    {g : Retention E.first D.first} {u : ℕ → ℕ} (prim : g.Primitive u) (ins : p.sameInsertion g)
    (t : ℕ → ℕ) (ht : StrictMono t) :
    let q := p.selectAnchors (chron.1.1.comp ht) ht
    q.LiteralStart id ∧ q.chronological id ∧
      ∃ (g' : Retention (E.selectAnchors (sub ∘ t) (chron.1.1.comp ht)).first (D.selectAnchors t ht).first),
        g'.Primitive u ∧ q.sameInsertion g' := by
  dsimp only
  let q := p.selectAnchors (chron.1.1.comp ht) ht
  have next : q.chronological id := p.chronological_selectAnchors (chron.1.1.comp ht) ht chron strictMono_id
    (Eventually.of_forall fun _ => rfl)
  have prim' : ∃ (g' : Retention (E.selectAnchors (sub ∘ t) (chron.1.1.comp ht)).first (D.selectAnchors t ht).first),
      g'.Primitive u ∧ q.sameInsertion g' := by
    rw [E.first_selectAnchors,D.first_selectAnchors]
    exact ⟨g,prim,ins⟩
  obtain ⟨g',proof,ins'⟩ := prim'
  exact ⟨Or.inr ⟨next,next.1.formulas,next.1.leading,g',u,proof,ins'⟩,next,g',proof,ins'⟩

variable {old : ℕ → Space (E.n+E.k)} {new : ℕ → Space (D.n+D.k)}
  (oldSmall : Tendsto old atTop (𝓝 0)) (newSmall : Tendsto new atTop (𝓝 0))
  (oldFixed : ∀ a i, old a (Fin.natAdd E.n (E.oldFree i)) = 0)
  (newFixed : ∀ a i, new a (Fin.natAdd D.n (D.oldFree i)) = 0)
  (oldRoom : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + old a))
  (newRoom : RegimeAt (D.slots 0).core (fun a => D.anchors.point a + new a))

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Both the physical and refined histories can make one actual
correction to matching admitted references. Reconstruct the local
suffix maps from their chronological receipts and the primitive
real comparison at the new references. -/
theorem chronological.paired_adjusted_start (chron : p.chronological sub)
    {g : Retention E.first D.first} {u : ℕ → ℕ} (prim : g.Primitive u) (ins : p.sameInsertion g)
    (points : ∀ᶠ a in atTop, p.project (newRoom.choose.point a) = oldRoom.choose.point (sub a)) :
    let q := p.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom
    q.LiteralStart sub ∧ q.chronological sub ∧
      ∃ (g' : Retention (E.adjustCoordinates old oldSmall oldFixed oldRoom).first
        (D.adjustCoordinates new newSmall newFixed newRoom).first), g'.Primitive u ∧ q.sameInsertion g' := by
  dsimp only
  let q := p.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom
  have free : ∀ᶠ a in atTop, p.FreeAdmitted (newRoom.choose.point a) := by
    filter_upwards [points] with a ha
    unfold FreeAdmitted
    rw [ha]
    exact ((E.field.core.real_domain_product _).mp (oldRoom.choose.admissible _)).2
  have box := (chron.real_matchesAlongFree prim ins).boxAt_ReferenceComparisonBox newRoom.choose free
  have stage : q.SameStage sub := by
    refine ⟨chron.1.1,points,chron.1.2.2.1,box,chron.1.2.2.2.2⟩
  obtain ⟨skip,bound,selected,receipts⟩ := chron.stageReceipts
  have receipts' : q.StageReceipts skip := by
    let past := fun x : Position source (E.n+E.k) =>
      (⟨x.before,x.instruction,x.input ∘ id,x.index ∘ id⟩ : Position source (E.n+E.k))
    let future := fun x : Position source (D.n+D.k) =>
      (⟨x.before,x.instruction,x.input ∘ id,x.index ∘ id⟩ : Position source (D.n+D.k))
    change List.Forall₂ _ (E.path.map past ++ [⟨E,.adjust,id,id⟩])
      ((Position.append D D.path .adjust id id).drop skip)
    rw [Position.drop_leading_selection_append bound selected]
    apply List.rel_append
    · apply List.forall₂_map_left_iff.mpr
      apply List.forall₂_map_right_iff.mpr
      exact receipts
    · apply List.Forall₂.cons _ List.Forall₂.nil
      exact ⟨p,sub,chron.1,⟨HEq.rfl,HEq.rfl,chron.2.1,rfl⟩,by simp [Retention.step]⟩
  have selected' : skip = 1 → (D.adjustCoordinates new newSmall newFixed newRoom).instructions[0]? = some .select := by
    intro h
    exact Position.append_preserves_leading_selection (selected h)
  have prim' : ∃ (g' : Retention (E.adjustCoordinates old oldSmall oldFixed oldRoom).first
      (D.adjustCoordinates new newSmall newFixed newRoom).first), g'.Primitive u ∧ q.sameInsertion g' := by
    rw [E.first_adjustCoordinates,D.first_adjustCoordinates]
    exact ⟨g,prim,ins⟩
  obtain ⟨g',proof,ins'⟩ := prim'
  have next := receipts'.chronological_of_real_primitive stage chron.2.1 bound selected' proof ins'
  exact ⟨Or.inr ⟨next,stage.formulas,stage.leading,g',u,proof,ins'⟩,next,g',proof,ins'⟩

#print axioms StageReceipts.chronological_of_real_primitive
#print axioms chronological.paired_selected_start
#print axioms chronological.paired_adjusted_start

end Hilbert16.CleanRoom.Retention

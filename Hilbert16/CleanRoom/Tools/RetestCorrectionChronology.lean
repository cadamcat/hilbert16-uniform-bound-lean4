import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestFiniteCorrection
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.RetestCorrectionBox
/-! # The complete matched chronology after a synchronized correction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
  {old : ℕ → Space (E.n + E.k)} {new : ℕ → Space (D.n + D.k)}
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
theorem chronological.adjusted_of_primitive (chron : p.chronological sub)
    {g : Retention E.first D.first} {u : ℕ → ℕ} (prim : g.Primitive u) (ins : p.sameInsertion g)
    (points : ∀ᶠ a in atTop, p.project (newRoom.choose.point a) = oldRoom.choose.point (sub a)) :
    let q := p.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom
    q.chronological sub ∧
      ∃ (g' : Retention (E.adjustCoordinates old oldSmall oldFixed oldRoom).first
        (D.adjustCoordinates new newSmall newFixed newRoom).first), g'.Primitive u ∧ q.sameInsertion g' := by
  dsimp only
  let q := p.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom
  have free : ∀ᶠ a in atTop, p.FreeAdmitted (newRoom.choose.point a) := by
    filter_upwards [points] with a ha
    unfold FreeAdmitted
    rw [ha]
    exact ((E.field.core.real_domain_product _).mp (oldRoom.choose.admissible _)).2
  have box := (chron.matchesAlongFree prim ins).boxAt newRoom.choose free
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
  have next := receipts'.chronological_of_primitive stage chron.2.1 bound selected' proof ins'
  exact ⟨next,g',proof,ins'⟩


#print axioms chronological.adjusted_of_primitive

end Hilbert16.CleanRoom.Retention

import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestCofinalCut
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RealRestriction
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
/-! # Retaining a pair of reached ordinary room restrictions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

def Endpoint.narrowTo (E : Endpoint source)
    (U : Set (Space E.n)) (W : Set (Space E.k)) (cut : Stage.cuttable E.slots U W)
    (anchors : ∀ a, E.anchors.point a ∈ productSet U W) : Endpoint source :=
  (StageChain.narrow E.history.chain U W cut anchors).endpoint

variable {E D : Endpoint source} (p : Retention E D)
  {U : Set (Space E.n)} {W : Set (Space E.k)} {U' : Set (Space D.n)} {W' : Set (Space D.k)}
  (oldCut : Stage.cuttable E.slots U W) (newCut : Stage.cuttable D.slots U' W')
  (oldAnchors : ∀ a, E.anchors.point a ∈ productSet U W)
  (newAnchors : ∀ a, D.anchors.point a ∈ productSet U' W')

private def Retention.narrow :
    Retention (E.narrowTo U W oldCut oldAnchors) (D.narrowTo U' W' newCut newAnchors) where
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

/-- Two reached restrictions whose ordinary and free rooms commute
with the retained projection preserve the real stage comparison and
both signed terminal arrays. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:35–58,254–269`. -/
theorem Retention.sameStage_narrow {sub : ℕ → ℕ} (same : p.SameStage sub)
    (ordinary : MapsTo (fun t => t ∘ p.ordinary) U' U)
    (free : MapsTo (fun x => x ∘ p.free) W' W) :
    (p.narrow oldCut newCut oldAnchors newAnchors).SameStage sub := by
  obtain ⟨clock, points, indices, room, arrays⟩ := same
  obtain ⟨r, hr, room⟩ := room
  have inside := newCut.choose 0
  obtain ⟨ρ, hρ, ordinaryBall⟩ := Metric.isOpen_iff.mp inside.1 D.b inside.2.1
  refine ⟨clock, points, indices, ⟨min r ρ, lt_min hr hρ, ?_⟩, arrays⟩
  filter_upwards [room] with a access
  obtain ⟨ε, hε, checked⟩ := access
  have anchor := (newAnchors a).2
  obtain ⟨δ, hδ, freeBall⟩ := Metric.isOpen_iff.mp inside.2.2.1
    (D.field.freeInput (D.anchors.point a)) anchor
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro x ox fx
  have xU : D.field.ordinaryInput x ∈ U' := ordinaryBall (mem_ball.mpr (lt_min_iff.mp ox).2)
  have xW : D.field.freeInput x ∈ W' := freeBall (mem_ball.mpr (lt_min_iff.mp fx).2)
  have xnew : x ∈ productSet U' W' := ⟨xU, xW⟩
  have xold : p.project x ∈ productSet U W := by
    refine ⟨?_, ?_⟩
    · change (fun j => p.project x (Fin.castAdd E.k j)) ∈ U
      rw [show (fun j => p.project x (Fin.castAdd E.k j)) = D.field.ordinaryInput x ∘ p.ordinary from
        funext fun _ => Fin.append_left _ _ _]
      exact ordinary xU
    · change (fun j => p.project x (Fin.natAdd E.n j)) ∈ W
      rw [show (fun j => p.project x (Fin.natAdd E.n j)) = D.field.freeInput x ∘ p.free from
        funext fun _ => Fin.append_right _ _ _]
      exact free xW
  obtain ⟨_, _, input, scale, slots⟩ := checked x (lt_min_iff.mp ox).1 (lt_min_iff.mp fx).1
  refine ⟨xnew, xold, input, ?_, slots⟩
  intro j
  have old := recutField_restriction U W (E.slots 0) (oldCut.choose 0) (oldCut.choose_spec.complex 0)
  have new := recutField_restriction U' W' (D.slots 0) (newCut.choose 0) (newCut.choose_spec.complex 0)
  exact (congrFun (new.scale x xnew) (p.node j)).trans
    ((scale j).trans (congrFun (old.scale (p.project x) xold) j).symm)

private theorem forall₂_snoc {X V : Type*} {rel : X → V → Prop}
    {xs : List X} {ys : List V} {x : X} {y : V}
    (each : List.Forall₂ rel xs ys) (last : rel x y) :
    List.Forall₂ rel (xs ++ [x]) (ys ++ [y]) := by
  induction each with
  | nil => exact List.Forall₂.cons last List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih

/-- The synchronized cut is appended at the same chronological position
and leaves all earlier retained maps and indices in place.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:254–269`. -/
theorem Retention.chronological_narrow {sub : ℕ → ℕ} (same : p.chronological sub)
    (ordinary : MapsTo (fun t => t ∘ p.ordinary) U' U)
    (free : MapsTo (fun x => x ∘ p.free) W' W) :
    (p.narrow oldCut newCut oldAnchors newAnchors).chronological sub := by
  refine ⟨p.sameStage_narrow oldCut newCut oldAnchors newAnchors same.1 ordinary free, same.2.1, ?_⟩
  let oldStep := fun x : Position source (E.n + E.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ id⟩ : Position source (E.n + E.k))
  let newStep := fun x : Position source (D.n + D.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ id⟩ : Position source (D.n + D.k))
  obtain ⟨skip, bound, selected, matchedSteps⟩ := same.2.2
  refine ⟨skip, bound, fun hs => Position.append_preserves_leading_selection (selected hs), ?_⟩
  change List.Forall₂ _ (E.path.map oldStep ++ [⟨E, .narrow U W, id, id⟩])
    ((Position.append D D.path (.narrow U' W') id id).drop skip)
  rw [Position.drop_leading_selection_append bound selected]
  apply forall₂_snoc
  · exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr matchedSteps)
  · refine ⟨p, sub, same.1, ⟨HEq.rfl, HEq.rfl, same.2.1, rfl⟩, ?_, ?_, ?_⟩
    · right; right; right; right; right; left
      exact ⟨U, W, U', W', rfl, rfl, ordinary, free⟩
    · exact Eventually.of_forall fun _ => rfl
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl

/-- A restriction after an exactly matched anchor selection needs only the old cut.
Construct the actual refined product and cut all its slots there. The exact matches
of the selected anchors persist for the next operation.
Source: `04-calculus.tex:34–42,73–77,1107–1137`, `05-elimination.tex:43–48,256–262`. -/
theorem Retention.replay_narrow
    {E₀ D₀ : Endpoint source} (g : Retention E₀ D₀) {s : ℕ → ℕ}
    (same : g.chronological s)
    {U₀ : Set (Space E₀.n)} {W₀ : Set (Space E₀.k)} (cut : Stage.cuttable E₀.slots U₀ W₀)
    (old : ∀ a, E₀.anchors.point a ∈ productSet U₀ W₀)
    (hit : ∀ a, g.project (D₀.anchors.point a) = E₀.anchors.point (s a)) :
    ∃ (V : Set (Space D₀.n)) (S : Set (Space D₀.k)) (refinedCut : Stage.cuttable D₀.slots V S)
      (refined : ∀ a, D₀.anchors.point a ∈ productSet V S),
      let E₁ := E₀.narrowTo U₀ W₀ cut old
      let D₁ := D₀.narrowTo V S refinedCut refined
      ∃ out : Retention E₁ D₁, out.sameInsertion g ∧ out.chronological s ∧
        ∀ a, out.project (D₁.anchors.point a) = E₁.anchors.point (s a) := by
  obtain ⟨V, S, inside, ordinary, free, refined⟩ :=
    g.narrow_rooms (new := id) (old := s) hit (cut.choose 0) old
  let refinedCut := D₀.history.restrictions V S (inside 0) refined
  exact ⟨V, S, refinedCut, refined, g.narrow cut refinedCut old refined,
    ⟨HEq.rfl, HEq.rfl, same.2.1, rfl⟩,
    g.chronological_narrow cut refinedCut old refined same ordinary free, hit⟩

#print axioms Retention.sameStage_narrow
#print axioms Retention.chronological_narrow
#print axioms Retention.replay_narrow

end Hilbert16.CleanRoom

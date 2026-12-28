import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestCofinalCut
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RealRestriction
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # A cofinal selection for retesting a room restriction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

theorem Endpoint.first_narrowTo (E : Endpoint source)
    (U : Set (Space E.n)) (W : Set (Space E.k)) (cut : Stage.cuttable E.slots U W)
    (anchors : ∀ a, E.anchors.point a ∈ productSet U W) :
    (E.narrowTo U W cut anchors).first = E.first := by
  have path : (E.narrowTo U W cut anchors).path = Position.append E E.path (.narrow U W) id id := by
    cases E
    rfl
  unfold Endpoint.first
  rw [path]
  cases E.path <;> rfl

namespace Retention

variable {E J : Endpoint source} (p : Retention E J)
  {choose : ℕ → ℕ} (grows : StrictMono choose)

def selectRefined : Retention E (J.selectAnchors choose grows) where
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

private theorem sameStage_selectRefined {sub : ℕ → ℕ} (same : p.SameStage sub) :
    (p.selectRefined grows).SameStage (sub ∘ choose) := by
  obtain ⟨strict, points, indices, room, arrays⟩ := same
  obtain ⟨r, hr, room⟩ := room
  exact ⟨strict.comp grows, grows.tendsto_atTop.eventually points, grows.tendsto_atTop.eventually indices,
    ⟨r, hr, grows.tendsto_atTop.eventually room⟩, arrays⟩

theorem chronological_initialSelect {sub : ℕ → ℕ} (initial : p.Primitive sub) :
    (p.selectRefined grows).chronological (sub ∘ choose) := by
  have path : (J.selectAnchors choose grows).path = Position.append J J.path .select id choose := by
    cases J
    rfl
  have one : (J.selectAnchors choose grows).path = [⟨J, .select, id, choose⟩] := by
    rw [path, initial.2.1]
    rfl
  refine ⟨p.sameStage_selectRefined grows initial.2.2.2.1, initial.2.2.1, 1, le_rfl, ?_, ?_⟩
  · intro _
    simp [Endpoint.instructions, one]
  · rw [initial.1, one]
    exact List.Forall₂.nil

end Retention

/-- All anchors used in a retest of one restriction can be taken from
one cofinal sequence. The new chronological position records the
actual product and the comparison keeps the retained input maps.
Source: `04-calculus.tex:34–42,73–77,1107–1137`, `05-elimination.tex:43–48,256–262`. -/
theorem retestFiniteRecipe_of_singleNarrow {E J : Endpoint source}
    (empty : E.path = []) (U : Set (Space E.n)) (W : Set (Space E.k))
    (oldCut : Stage.cuttable E.slots U W) (oldAnchors : ∀ a, E.anchors.point a ∈ productSet U W)
    (primitive : Retention (E.narrowTo U W oldCut oldAnchors).first J) (sub : ℕ → ℕ) :
    RetestFiniteRecipe (E.narrowTo U W oldCut oldAnchors) J primitive sub := by
  intro matched
  refine ⟨matched.1.receipt, ?_⟩
  have original : (E.narrowTo U W oldCut oldAnchors).first = E :=
    (E.first_narrowTo U W oldCut oldAnchors).trans (by simp [Endpoint.first, empty])
  let p : Retention E J := original ▸ primitive
  have transport {I I' : Endpoint source} (eq : I = I') (q : Retention I J)
      (h : q.Primitive sub) :
      let q' : Retention I' J := eq ▸ q
      q'.Primitive sub ∧ HEq q'.node q.node ∧ HEq q'.free q.free := by
    subst I'
    exact ⟨h, HEq.rfl, HEq.rfl⟩
  obtain ⟨initial, nodes, frees⟩ := transport original primitive matched.1
  obtain ⟨V, W', N, inside, ordinary, free, cofinal⟩ :=
    p.cofinal_narrow_rooms initial.2.2.2.1 (oldCut.choose 0) oldAnchors
  let choose : ℕ → ℕ := fun a => a + N
  have grows : StrictMono choose := fun a d h => Nat.add_lt_add_right h N
  let J' := J.selectAnchors choose grows
  have newCut : Stage.cuttable J'.slots V W' := by
    apply J'.history.restrictions V W' (inside 0)
    exact fun a => cofinal a
  let D := J'.narrowTo V W' newCut cofinal
  have chronology := (p.selectRefined grows).chronological_narrow oldCut newCut oldAnchors cofinal
    (p.chronological_initialSelect grows initial) ordinary free
  refine D.reached _ ⟨?_, _, sub ∘ choose,
    ⟨nodes.symm, frees.symm, matched.1.2.2.1, ?_⟩, chronology⟩
  · exact (J'.first_narrowTo V W' newCut cofinal).trans
      ((J.first_selectAnchors choose grows).trans (retest_starting_chart p initial).1)
  · change J.n - (E.narrowTo U W oldCut oldAnchors).first.n = J.n - E.n
    rw [original]

#print axioms retestFiniteRecipe_of_singleNarrow

end Hilbert16.CleanRoom

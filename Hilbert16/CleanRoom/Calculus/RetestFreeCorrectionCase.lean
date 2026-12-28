import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestCorrectionLift
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Calculus.RetestFiniteCorrection
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestOrdinaryCorrectionCase
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Retest of a free-coordinate correction at the starting chart

The old recipe corrects its starting anchors, possibly moving a free coordinate that is not
original. The primitive data are retestable at the corrected anchored inputs. The refined
recipe then makes the lifted correction at the same chronological position.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}

theorem Endpoint.path_adjustCoordinates (E : Endpoint source) (offset : ℕ → Space (E.n + E.k))
    (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (room : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a)) :
    (E.adjustCoordinates offset small fixed room).path = Position.append E E.path .adjust id id := by
  cases E
  rfl

/-- The suffix input from an ancestor whose only later steps keep the coordinates is the
identity. -/
theorem Endpoint.inputAt_heq_self {D E : Endpoint source} (h : D.Earlier E) (x : Space (E.n + E.k))
    (single : ∀ q ∈ E.path, q.before = D → HEq (q.input x) x) :
    HEq (D.inputAt E h x) x := by
  by_cases eq : D = E
  · subst eq
    simp [Endpoint.inputAt]
  · have key : ∀ (q : Position source (E.n + E.k)) (e : q.before = D),
        HEq ((e ▸ q.input : Space (E.n + E.k) → Space (D.n + D.k)) x) (q.input x) := by
      intro q e
      subst e
      rfl
    unfold Endpoint.inputAt
    rw [dif_neg eq]
    exact (key _ _).trans (single _ (h.resolve_left eq).choose_spec.1 (h.resolve_left eq).choose_spec.2)

theorem Endpoint.indexAt_self_RetestFreeCorrectionCase (X : Endpoint source) (h : X.Earlier X) : X.indexAt X h = id := by
  simp [Endpoint.indexAt]

namespace Retention

/-- A refined point is determined by its projection and its added coordinates. -/
theorem eq_of_project_eq {E D : Endpoint source} (p : Retention E D) {z w : Space (D.n + D.k)}
    (projected : p.project z = p.project w)
    (ordinary : ∀ i, i ∉ Set.range p.ordinary → z (Fin.castAdd D.k i) = w (Fin.castAdd D.k i))
    (free : ∀ i, i ∉ Set.range p.free → z (Fin.natAdd D.n i) = w (Fin.natAdd D.n i)) : z = w := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · by_cases hi : i ∈ Set.range p.ordinary
    · obtain ⟨i', rfl⟩ := hi
      have := congrFun projected (Fin.castAdd E.k i')
      simpa only [Retention.project, Fin.append_left] using this
    · exact ordinary i hi
  · by_cases hi : i ∈ Set.range p.free
    · obtain ⟨i', rfl⟩ := hi
      have := congrFun projected (Fin.natAdd E.n i')
      simpa only [Retention.project, Fin.append_right] using this
    · exact free i hi

theorem project_add {E D : Endpoint source} (p : Retention E D) (x y : Space (D.n + D.k)) :
    p.project (x + y) = p.project x + p.project y := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> simp [Retention.project]

/-- The comparison box of a retention about given centers. -/
def BoxAt {E D : Endpoint source} (p : Retention E D) (center : ℕ → Space (D.n + D.k)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
    ∀ x, dist (D.field.ordinaryInput x) D.b < r →
    dist (D.field.freeInput x) (D.field.freeInput (center a)) < ε →
    x ∈ D.field.core.realDomain ∧ p.project x ∈ E.field.core.realDomain ∧
    D.input x = E.input (p.project x) ∧
    (∀ i, D.field.scale x (p.node i) = E.field.scale (p.project x) i) ∧
    ∀ i, (D.slots (p.slot i)).value x = (E.slots i).value (p.project x)

private theorem cast_facts {X Y J : Endpoint source} (e : X = Y) (r : Retention X J)
    (y : Space (J.n + J.k)) (center : ℕ → Space (J.n + J.k)) :
    let s : Retention Y J := e ▸ r
    HEq (s.project y) (r.project y) ∧ Set.range s.ordinary = Set.range r.ordinary ∧
      Set.range s.free = Set.range r.free ∧ (s.BoxAt center ↔ r.BoxAt center) := by
  subst e
  exact ⟨HEq.rfl, rfl, rfl, Iff.rfl⟩

variable {E D : Endpoint source} (p : Retention E D)
  {old : ℕ → Space (E.n + E.k)} {new : ℕ → Space (D.n + D.k)}
  (oldSmall : Tendsto old atTop (𝓝 0)) (newSmall : Tendsto new atTop (𝓝 0))
  (oldFixed : ∀ a i, old a (Fin.natAdd E.n (E.oldFree i)) = 0)
  (newFixed : ∀ a i, new a (Fin.natAdd D.n (D.oldFree i)) = 0)
  (oldRoom : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + old a))
  (newRoom : RegimeAt (D.slots 0).core (fun a => D.anchors.point a + new a))

/-- At the starting chart, a matched correction preserves the matched stages when the
comparison box holds about the corrected refined points. Source: `04-calculus.tex:1121–1135`,
`05-elimination.tex:138–155,254–262,387–400`. -/
theorem chronological_adjustCoordinates_of_box (empty : E.path = []) {sub : ℕ → ℕ}
    (same : p.chronological sub) (shift : ∀ᶠ a in atTop, p.project (new a) = old (sub a))
    (box : p.BoxAt newRoom.choose.point) :
    (p.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom).chronological sub := by
  have stage : (p.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom).SameStage sub := by
    obtain ⟨growth, points, clock, _, arrays⟩ := same.1
    refine ⟨growth, ?_, clock, box, arrays⟩
    filter_upwards [points, shift] with a hp hs
    change p.project (newRoom.choose.point a) = oldRoom.choose.point (sub a)
    rw [newRoom.choose_spec, oldRoom.choose_spec]
    change p.project (D.anchors.point a + new a) = E.anchors.point (sub a) + old (sub a)
    rw [p.project_add, hp, hs]
  refine ⟨stage, same.2.1, ?_⟩
  let past := fun x : Position source (E.n + E.k) =>
    (⟨x.before, x.instruction, x.input ∘ id, x.index ∘ id⟩ : Position source (E.n + E.k))
  obtain ⟨skip, bound, selected, matchedSteps⟩ := same.2.2
  refine ⟨skip, bound, fun hs => Position.append_preserves_leading_selection (selected hs), ?_⟩
  change List.Forall₂ _ (E.path.map past ++ [⟨E, .adjust, id, id⟩])
    ((Position.append D D.path .adjust id id).drop skip)
  rw [Position.drop_leading_selection_append bound selected]
  apply List.rel_append
  · have nilD : D.path.drop skip = [] := by
      rw [empty] at matchedSteps
      exact List.forall₂_nil_left_iff.mp matchedSteps
    rw [empty, nilD]
    exact List.Forall₂.nil
  · apply List.Forall₂.cons _ (List.Forall₂.nil)
    refine ⟨p, sub, same.1, ⟨HEq.rfl, HEq.rfl, same.2.1, rfl⟩, ?_, ?_, ?_⟩
    · simp [Retention.step]
    · exact Eventually.of_forall fun _ => rfl
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl

end Retention

private theorem Retention.transport_primitive' {E J U : Endpoint source}
    (same : E = U) (p : Retention E J) (sub : ℕ → ℕ) (initial : p.Primitive sub) :
    let q : Retention U J := same ▸ p
    q.Primitive sub ∧ HEq q.node p.node ∧ HEq q.free p.free := by
  subst U
  exact ⟨initial, HEq.rfl, HEq.rfl⟩

set_option maxHeartbeats 1000000 in
/-- A sole correction at the starting chart, moving any coordinates but the original free
ones, is replayed after the initial cofinal selection when the primitive data are
retestable at the corrected inputs. The lifted correction keeps the added refined inputs at
the refined anchors, its points carry the refined regime and comparison box given by that
hypothesis, and the reached recipe has one correction at the same chronological position.
Source: `04-calculus.tex:1107–1135`; `05-elimination.tex:43–48,138–155,254–269,385–400`. -/
theorem retestFiniteRecipeDetermined_of_oneCorrection {E J : Endpoint source}
    (empty : E.path = []) (offset : ℕ → Space (E.n + E.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (oldRoom : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a))
    (primitive : Retention (E.adjustCoordinates offset small fixed oldRoom).first J) (sub : ℕ → ℕ) :
    RetestFiniteRecipeDetermined (E.adjustCoordinates offset small fixed oldRoom) J primitive sub := by
  intro matched retested
  let X := E.adjustCoordinates offset small fixed oldRoom
  have pathX : X.path = [⟨E, .adjust, id, id⟩] := by
    rw [E.path_adjustCoordinates offset small fixed oldRoom, empty]
    rfl
  have original : X.first = E :=
    (E.first_adjustCoordinates offset small fixed oldRoom).trans (by simp [Endpoint.first, empty])
  let p : Retention E J := original ▸ primitive
  obtain ⟨initial, nodes, freeNodes⟩ := Retention.transport_primitive' original primitive sub matched.1
  have same : p.SameStage sub := initial.2.2.2.1
  -- a tail on which the primitive comparison hits the old anchors with the old clock
  obtain ⟨N, tail⟩ := eventually_atTop.mp (same.2.1.and same.2.2.1)
  let u : ℕ → ℕ := fun a => a + N
  have hu : StrictMono u := fun _ _ h => Nat.add_lt_add_right h _
  let v : ℕ → ℕ := sub ∘ u
  have hv : StrictMono v := same.1.comp hu
  have hit (a : ℕ) : p.project (J.anchors.point (u a)) = E.anchors.point (v a) :=
    (tail _ (Nat.le_add_left _ _)).1
  have anchorsX : X.anchors.point = fun a => E.anchors.point a + offset a := oldRoom.choose_spec
  have matching : ∀ a, J.index (u a) = X.index (v a) ∧ ∀ i : Fin k,
      J.field.freeInput (J.anchors.point (u a)) (J.oldFree i) =
        X.field.freeInput (X.anchors.point (v a)) (X.oldFree i) := by
    intro a
    refine ⟨(tail _ (Nat.le_add_left _ _)).2, fun i => ?_⟩
    have coordinate := congrFun (hit a) (Fin.natAdd E.n (E.oldFree i))
    simp only [Retention.project, Fin.append_right] at coordinate
    change J.anchors.point (u a) (Fin.natAdd J.n (J.oldFree i)) =
      X.anchors.point (v a) (Fin.natAdd E.n (E.oldFree i))
    rw [anchorsX, ← p.oldFree i, coordinate]
    show E.anchors.point (v a) (Fin.natAdd E.n (E.oldFree i)) =
      E.anchors.point (v a) (Fin.natAdd E.n (E.oldFree i)) + offset (v a) (Fin.natAdd E.n (E.oldFree i))
    rw [fixed, add_zero]
  have start : X.first.Earlier X := Or.inr ⟨⟨E, .adjust, id, id⟩, by rw [pathX]; simp, original.symm⟩
  have later : X.Earlier X := Or.inl rfl
  have last : X.path.getLast?.map Position.instruction = some .adjust := by
    rw [pathX]
    rfl
  obtain ⟨s, y, hs, projected, newOrdinary, newFree, regime, box⟩ :=
    retested u v hu hv matching X start later last
  -- the hypothesis reads the corrected anchors of X itself
  have single (z : Space (X.n + X.k)) :
      ∀ q ∈ X.path, q.before = X.first → HEq (q.input z) z := by
    intro q hq _
    rw [pathX] at hq
    obtain rfl := List.mem_singleton.mp hq
    rfl
  have corrected (a : ℕ) : p.project (y a) = E.anchors.point (v (s a)) + offset (v (s a)) := by
    have facts := Retention.cast_facts original primitive (y a) y
    have read : HEq (primitive.project (y a)) (X.anchors.point (v (s a))) := by
      rw [projected a, Endpoint.indexAt_self_RetestFreeCorrectionCase]
      exact Endpoint.inputAt_heq_self start _ (single _)
    have := eq_of_heq (facts.1.trans read)
    rw [this, anchorsX]
  let σ : ℕ → ℕ := u ∘ s
  have grow : StrictMono σ := hu.comp hs
  let D := J.selectAnchors σ grow
  let q := p.selectRefined grow
  let new (a : ℕ) : Space (D.n + D.k) := p.liftCorrection (offset (sub (σ a)))
  have lifted (a : ℕ) : y a = D.anchors.point a + new a := by
    have ranges := Retention.cast_facts original primitive (y a) y
    change y a = J.anchors.point (σ a) + p.liftCorrection (offset (sub (σ a)))
    apply p.eq_of_project_eq
    · rw [corrected a, p.project_add, p.project_liftCorrection, ← hit (s a)]
      rfl
    · intro i hi
      have hi' : i ∉ Set.range primitive.ordinary := fun h => hi (ranges.2.1 ▸ h)
      rw [newOrdinary a i hi']
      show J.anchors.point (u (s a)) (Fin.castAdd J.k i) =
        J.anchors.point (σ a) (Fin.castAdd J.k i) + p.liftCorrection (offset (sub (σ a))) (Fin.castAdd J.k i)
      rw [p.liftCorrection_addedOrdinary _ hi, add_zero]
      rfl
    · intro i hi
      have hi' : i ∉ Set.range primitive.free := fun h => hi (ranges.2.2.1 ▸ h)
      rw [newFree a i hi']
      show J.anchors.point (u (s a)) (Fin.natAdd J.n i) =
        J.anchors.point (σ a) (Fin.natAdd J.n i) + p.liftCorrection (offset (sub (σ a))) (Fin.natAdd J.n i)
      rw [p.liftCorrection_addedFree _ hi, add_zero]
      rfl
  have newSmall : Tendsto new atTop (𝓝 0) :=
    p.liftCorrection_tendsto (small.comp (same.1.comp grow).tendsto_atTop)
  have newFixed : ∀ a i, new a (Fin.natAdd D.n (D.oldFree i)) = 0 :=
    fun a i => p.liftCorrection_fixedOriginal _ (fixed (sub (σ a))) i
  have newRoom : RegimeAt (D.slots 0).core (fun a => D.anchors.point a + new a) := by
    obtain ⟨W, hW⟩ := regime
    exact ⟨W, hW.trans (funext lifted)⟩
  have chronology := p.chronological_initialSelect grow initial
  have shift : ∀ᶠ a in atTop, q.project (new a) = offset ((sub ∘ σ) a) :=
    Eventually.of_forall fun a => p.project_liftCorrection (offset (sub (σ a)))
  have boxNew : q.BoxAt newRoom.choose.point := by
    have moved : newRoom.choose.point = y := newRoom.choose_spec.trans (funext lifted).symm
    rw [moved]
    exact ((Retention.cast_facts original primitive (y 0) y).2.2.2).2 box
  let correctedD := D.adjustCoordinates new newSmall newFixed newRoom
  let out := q.adjustCoordinates small newSmall fixed newFixed oldRoom newRoom
  have first : correctedD.first = J :=
    (D.first_adjustCoordinates _ newSmall newFixed newRoom).trans
      ((J.first_selectAnchors σ grow).trans (by simp [Endpoint.first, initial.2.1]))
  refine ⟨matched.1.receipt, correctedD.reached _ ⟨first, out, sub ∘ σ, ?_, ?_⟩⟩
  · refine ⟨nodes.symm, freeNodes.symm, matched.1.2.2.1, ?_⟩
    change J.n - (E.adjustCoordinates offset small fixed oldRoom).first.n = J.n - E.n
    rw [original]
  · exact q.chronological_adjustCoordinates_of_box small newSmall fixed newFixed oldRoom newRoom empty
      chronology shift boxNew

#print axioms Endpoint.inputAt_heq_self
#print axioms Retention.eq_of_project_eq
#print axioms Retention.chronological_adjustCoordinates_of_box
#print axioms retestFiniteRecipeDetermined_of_oneCorrection

end Hilbert16.CleanRoom

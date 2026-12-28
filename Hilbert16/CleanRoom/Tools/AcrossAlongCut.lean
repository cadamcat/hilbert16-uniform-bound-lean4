import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LayoutThroughStores
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedOutputCut
import Hilbert16.CleanRoom.Tools.LayoutAlongCut
import Hilbert16.CleanRoom.Tools.MeasuredMemberCut
import Hilbert16.CleanRoom.Tools.MemberAlongCut
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.UnchangedSteps
/-! # Rooms and inverse records across the added free scales through a cut

A layout carried along a continuation which keeps the inputs substitutes the
independent coordinates and the old free inputs exactly as before, at any
values of the old free inputs; its square and its records are the same
functions. So its inverse records across the added free scales are those of
the original layout at the matched times. On a selected product cut of the
final chart which contains a fixed ball about the selected anchors, the room
across the free inputs outside a chosen family passes to the cut as well: the
power box and the power ball lie in the fixed ball once the scale is at most
one.
Source: `05-elimination.tex:84–98,383–400,636–653`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Layout

section along

variable {X I U W : Endpoint source} {B : Segment X I U}
  (L : Layout B e r) (V : Segment X I W) (same : U.SameInputs W)
  (retain : V.retention = B.retention) (shape : V.shape = B.shape)
  (bounded : ∀ i j, L.records i = Fin.castAdd I.k j → V.boundedOutput (L.records i))

/-- The carried layout substitutes the coordinates as before, at any values of
the old free inputs. -/
theorem alongCut_assembleAt (g : Space X.k) (z : Space (X.n + e)) :
    U.inputAt W same.choose ((L.alongCut V same retain shape bounded).assembleAt g z) =
      L.assembleAt g z := by
  funext i
  obtain ⟨i, rfl⟩ := L.perm.surjective i
  rw [same.choose_spec.choose_spec]
  change (L.alongCut V same retain shape bounded).assembleAt g z
    ((L.alongCut V same retain shape bounded).perm i) = _
  rw [assembleAt, assembleAt, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem alongCut_startAt (g : Space X.k) (z : Space (X.n + e)) :
    V.atStart ((L.alongCut V same retain shape bounded).assembleAt g z) = B.atStart (L.assembleAt g z) := by
  rw [B.atStart_through V same.choose, Function.comp_apply,
    L.alongCut_assembleAt V same retain shape bounded g z]

theorem alongCut_squareAt (g : Space X.k) :
    (L.alongCut V same retain shape bounded).squareAt g = L.squareAt g := by
  funext z
  unfold squareAt Segment.input
  rw [L.alongCut_startAt V same retain shape bounded g z, retain]

theorem alongCut_outputAt (g : Space X.k) :
    (L.alongCut V same retain shape bounded).outputAt g = L.outputAt g := by
  funext z j
  unfold outputAt record
  rw [L.alongCut_startAt V same retain shape bounded g z]
  rfl

theorem alongCut_pointRecords (g : Space X.k) (z : Space (X.n + e)) :
    (L.alongCut V same retain shape bounded).pointRecords g z = L.pointRecords g z := by
  unfold pointRecords
  rw [L.alongCut_squareAt V same retain shape bounded g, L.alongCut_outputAt V same retain shape bounded g]

theorem alongCut_frozenValue (a t : ℕ) (clock : V.index a = B.index t) :
    (L.alongCut V same retain shape bounded).frozenValue a = L.frozenValue t := by
  unfold frozenValue
  rw [clock]

end along

section cut

variable {X I E : Endpoint source} {C : Segment X I E} (L : Layout C e r)

/-- Substitution moves no coordinate further than the inputs move. -/
theorem dist_assembleAt_lt {g g' : Space X.k} {z z' : Space (X.n + e)} {s : ℝ}
    (hg : ∀ j, dist (g j) (g' j) < s) (hz : dist z z' < s) :
    dist (L.assembleAt g z) (L.assembleAt g' z') < s := by
  have pos : 0 < s := lt_of_le_of_lt dist_nonneg hz
  rw [dist_pi_lt_iff pos]
  intro i
  obtain ⟨i, rfl⟩ := L.perm.surjective i
  simp only [assembleAt, Equiv.symm_apply_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, Fin.append_left]
    exact lt_of_le_of_lt (dist_le_pi_dist z z' j) hz
  · rw [Fin.append_right, Fin.append_right]
    exact hg j

/-- Along hits the anchors of the final chart are the substitution of the
anchor at the frozen values. -/
theorem anchors_assembleAt (h : C.Hits) (a : ℕ) :
    L.assembleAt (L.frozenValue a) (L.anchor a) = E.anchors.point a := by
  have eq := L.assembleAt_coordinates (E.anchors.point a)
  have free : (fun j => E.anchors.point a (Fin.natAdd E.n (C.oldFree j))) = L.frozenValue a :=
    funext (L.anchor_oldFree h a)
  rw [free] at eq
  exact eq

variable (calculus : Packages.FormulaPacketClosure source) {t : ℕ → ℕ} (ht : StrictMono t)
  {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
  (points : ∀ a, E.anchors.point (t a) ∈ productSet U W)

theorem readingCut_frozenValue (a : ℕ) :
    (L.readingCut calculus ht cut points).frozenValue a = L.frozenValue (t a) := by
  unfold frozenValue
  rw [congrFun (C.readingCut_index ht cut points) a]
  rfl

theorem readingCut_assembleAt (g : Space X.k) (z : Space (X.n + e)) :
    (L.readingCut calculus ht cut points).assembleAt g z = L.assembleAt g z := by
  funext i
  rfl

theorem readingCut_anchor (a : ℕ) :
    (L.readingCut calculus ht cut points).anchor a = L.anchor (t a) := by
  funext i
  rfl

variable {L}

/-- The inverse records across the added free scales pass to a selected
product cut of the final chart, at the selected times. -/
theorem RecordsAcrossAdded.readingCut {ρ : ℕ → ℝ} {π accuracy : ℕ}
    (h : L.RecordsAcrossAdded ρ π accuracy) :
    (L.readingCut calculus ht cut points).RecordsAcrossAdded (ρ ∘ t) π accuracy := by
  obtain ⟨c, K, hc, hK, ev⟩ := h
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [ht.tendsto_atTop.eventually ev] with a ha g held near z hz dom inv
  have fz := L.readingCut_frozenValue calculus ht cut points a
  rw [fz] at held near
  have sq : (L.readingCut calculus ht cut points).squareAt g = L.squareAt g :=
    L.alongCut_squareAt (C.extend (E.readingSegment ht cut points)) (Segment.readingCut_sameInputs ht cut points) rfl
      (C.readingCut_shape ht cut points)
      (fun i j eq => C.boundedOutput_readingCut calculus ht cut points (L.bounded_records i j eq)) g
  have pr : (L.readingCut calculus ht cut points).pointRecords g z = L.pointRecords g z :=
    L.alongCut_pointRecords (C.extend (E.readingSegment ht cut points)) (Segment.readingCut_sameInputs ht cut points) rfl
      (C.readingCut_shape ht cut points)
      (fun i j eq => C.boundedOutput_readingCut calculus ht cut points (L.bounded_records i j eq)) g z
  have sub : (E.selectedCut ht cut points).endpoint.field.core.realDomain ⊆ E.field.core.realDomain :=
    (cut.choose 0).2.2.2
  rw [L.readingCut_assembleAt calculus ht cut points g z] at dom
  rw [L.readingCut_anchor calculus ht cut points a] at hz
  rw [sq] at inv
  rw [pr]
  exact ha g held near z hz (sub dom) inv

/-- The room across the free inputs outside a chosen family passes to a
selected product cut of the final chart which contains a fixed ball about the
selected anchors, at the selected times, once the scale is at most one. -/
theorem RoomAcross.readingCut (hits : C.Hits) {kF : ℕ} {fr : Fin kF → Fin X.k} {ρ : ℕ → ℝ} {π : ℕ}
    (room : L.RoomAcross fr ρ π) (unit : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1)
    (inside : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
      dist x (E.anchors.point (t a)) < ε → x ∈ productSet U W) :
    (L.readingCut calculus ht cut points).RoomAcross fr (ρ ∘ t) π := by
  obtain ⟨c, hc, ev⟩ := room
  obtain ⟨ε, hε, ins⟩ := inside
  refine ⟨min c ε, lt_min hc hε, ?_⟩
  filter_upwards [ht.tendsto_atTop.eventually ev, ins, ht.tendsto_atTop.eventually unit]
    with a ha hins hρ g held near z hz
  have fz := L.readingCut_frozenValue calculus ht cut points a
  rw [fz] at held near
  rw [L.readingCut_anchor calculus ht cut points a, mem_ball] at hz
  rw [L.readingCut_assembleAt calculus ht cut points g z]
  have power : ρ (t a) ^ π ≤ 1 := pow_le_one₀ hρ.1 hρ.2
  have pnn : 0 ≤ ρ (t a) ^ π := pow_nonneg hρ.1 _
  have toC : min c ε * ρ (t a) ^ π ≤ c * ρ (t a) ^ π :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) pnn
  have toE : min c ε * ρ (t a) ^ π ≤ ε :=
    (mul_le_of_le_one_right (lt_min hc hε).le power).trans (min_le_right _ _)
  have inE : L.assembleAt g z ∈ E.field.core.realDomain :=
    ha g held (fun j => (near j).trans_le toC) z (mem_ball.mpr (hz.trans_le toC))
  have close : dist (L.assembleAt g z) (E.anchors.point (t a)) < ε := by
    rw [← L.anchors_assembleAt hits (t a)]
    exact (L.dist_assembleAt_lt near hz).trans_le toE
  exact hins _ inE close

/-- The room across the added free scales passes to the cut. -/
theorem RoomAcrossAdded.readingCut (hits : C.Hits) {ρ : ℕ → ℝ} {π : ℕ}
    (room : L.RoomAcrossAdded ρ π) (unit : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1)
    (inside : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
      dist x (E.anchors.point (t a)) < ε → x ∈ productSet U W) :
    (L.readingCut calculus ht cut points).RoomAcrossAdded (ρ ∘ t) π :=
  RoomAcross.readingCut calculus ht cut points hits room unit inside

end cut

end Layout

#print axioms Layout.alongCut_assembleAt
#print axioms Layout.alongCut_squareAt
#print axioms Layout.alongCut_outputAt
#print axioms Layout.alongCut_pointRecords
#print axioms Layout.alongCut_frozenValue
#print axioms Layout.dist_assembleAt_lt
#print axioms Layout.anchors_assembleAt
#print axioms Layout.readingCut_frozenValue
#print axioms Layout.RecordsAcrossAdded.readingCut
#print axioms Layout.RoomAcross.readingCut
#print axioms Layout.RoomAcrossAdded.readingCut

end Hilbert16.CleanRoom

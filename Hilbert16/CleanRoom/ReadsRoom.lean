import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # The free room of a calculation where its start reads

Near the anchors, the free room of the end of a calculation contains every free
point whose free inputs of the start lie in the free room of the start and about
which the start reads its old chart on an ordinary ball. Operations without an
explicit cut keep this room, and so does a cut which contains every nearby free
point about which the start reads.
Source: `05-elimination.tex:84–98,223–229,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E Z : Endpoint source}

/-- A change which is an explicit cut. -/
def Change.IsNarrow {m k : ℕ} : Change m k → Prop
  | .narrow .. => True
  | _ => False

/-- A change other than an explicit cut has no explicit cut among its operations. -/
theorem Change.uncut {m k : ℕ} (c : Change m k) (h : ¬ c.IsNarrow) : ∀ i ∈ c.instructions, i.noCut := by
  cases c <;> simp_all [Change.IsNarrow, Change.instructions, Replacement.regular, Replacement.thickness,
    Replacement.withFresh, Replacement.promotion, Replacement.system, Instruction.noCut]
  all_goals
    intro a ha
    rcases ha with ⟨i, rfl⟩ | rfl <;> trivial

/-- The opening changes of a lift, the reverse stores, the additional stores, the
selections, the transverse replacement and its reordering, contain no explicit cut. -/
theorem Change.opening_uncut {m k e n d depth cnt : ℕ} (τ : Transverse m k e)
    {extra perm : List (Change m k)} (reorder : τ.reorder perm) (stores : ∀ c ∈ extra, c.Auxiliary) :
    ∀ c ∈ reverseBlock n d m k depth ++ extra ++ [Change.select] ++
      τ.withStored cnt :: perm ++ [.select, .adjust], ¬ c.IsNarrow := by
  have rev : ∀ c ∈ reverseBlock n d m k depth, ¬ c.IsNarrow := by
    intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact fun h => h
  have mid : ¬ (τ.withStored cnt).IsNarrow := by
    cases τ <;> exact fun h => h
  have perms : ∀ c ∈ perm, ¬ c.IsNarrow := by
    cases τ with
    | promotion =>
      intro c hc
      have empty : perm = [] := reorder
      rw [empty] at hc
      cases hc
    | thickness b u t =>
      obtain ⟨L, _, _, rfl⟩ := reorder
      intro c hc
      rw [List.mem_singleton] at hc
      subst hc
      exact fun h => h
  intro c hc
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hc
  rcases hc with h | h | h | h | h | h | h
  · exact rev c h
  · obtain ⟨_, _, f, rfl⟩ := (stores c h).isStore
    exact fun h => h
  · subst h
    exact fun h => h
  · subst h
    exact mid
  · exact perms c h
  · subst h
    exact fun h => h
  · subst h
    exact fun h => h

theorem Change.IsNarrow.cast {m k m' k' : ℕ} (hm : m = m') (hk : k = k') {c : Change m k}
    (h : c.IsNarrow) : (c.cast hm hk).IsNarrow := by
  subst hm
  subst hk
  exact h

theorem Change.IsNarrow.shape_none {m k : ℕ} {c : Change m k} (h : c.IsNarrow) : c.shape = none := by
  cases c <;> first | rfl | exact False.elim h

/-- A change with a structural shape is not an explicit cut. -/
theorem Change.not_narrow_of_shape {m k m' k' : ℕ} (hm : m = m') (hk : k = k') {c : Change m k}
    (h : (c.cast hm hk).shape.isSome) : ¬ c.IsNarrow := fun hn => by
  rw [(hn.cast hm hk).shape_none] at h
  simp at h

namespace Segment

/-- A calculation none of whose changes is an explicit cut has no explicit cut after
its start. -/
theorem uncut_of_changes (V : Segment X I E) (h : ∀ c ∈ V.changes, ¬ c.IsNarrow) :
    ∀ i ∈ E.instructions.drop I.instructions.length, i.noCut := by
  rw [← V.expands, List.drop_left]
  intro i hi
  obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp hi
  exact c.uncut (h c hc) i hi

/-- A single change other than an explicit cut adds no explicit cut. -/
theorem uncut_of_single (V : Segment X I E) {d : Change I.m I.k} (one : V.changes = [d])
    (h : ¬ d.IsNarrow) : ∀ i ∈ E.instructions.drop I.instructions.length, i.noCut :=
  V.uncut_of_changes fun c hc => by
    rw [one, List.mem_singleton] at hc
    rw [hc]
    exact h

/-- Changes appended without an explicit cut add no explicit cut. -/
theorem uncut_of_append {V : Segment X I E} {W : Segment X I Z} {l : List (Change I.m I.k)}
    (h : W.changes = V.changes ++ l) (hl : ∀ c ∈ l, ¬ c.IsNarrow) :
    ∀ i ∈ Z.instructions.drop E.instructions.length, i.noCut := by
  rw [← V.expands, ← W.expands, h, List.flatMap_append, ← List.append_assoc, List.drop_left]
  intro i hi
  obtain ⟨c, hc, hi⟩ := List.mem_flatMap.mp hi
  exact c.uncut (hl c hc) i hi

/-- The final selection adds no explicit cut. -/
theorem uncut_of_final {V : Segment X I E} {W : Segment X I Z}
    (h : W.changes = V.changes ∨ W.changes = V.changes ++ [.select, .adjust]) :
    ∀ i ∈ Z.instructions.drop E.instructions.length, i.noCut := by
  rcases h with h | h
  · exact uncut_of_append (l := []) (by rw [h, List.append_nil]) fun c hc => by cases hc
  · refine uncut_of_append h fun c hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact fun h => h

/-- The start reads its old chart on an ordinary ball about its base, at every
free point of a neighborhood of a free point of the start. -/
def ReadsNear (V : Segment X I E) (r : ℝ) (v : Space I.k) : Prop :=
  ∀ᶠ v' in 𝓝 v, ∀ y ∈ I.field.core.realDomain, dist (I.field.ordinaryInput y) I.b < r →
    I.field.freeInput y = v' → V.retention.reads y

theorem ReadsNear.mono {V : Segment X I E} {r r' : ℝ} {v : Space I.k} (h : V.ReadsNear r' v)
    (le : r ≤ r') : V.ReadsNear r v :=
  Filter.Eventually.mono h fun _ hv y hy near eq => hv y hy (near.trans_le le) eq

/-- The start reads its old chart on an ordinary ball about its base at every point
whose retained free inputs are near those of a late anchor of the start. -/
def ReadsAnchors (V : Segment X I E) (r : ℝ) : Prop :=
  ∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
    ∀ x ∈ I.field.core.realDomain, dist (I.field.ordinaryInput x) I.b < r →
    (∀ j, dist (I.field.freeInput x (V.retention.free j))
      (I.field.freeInput (I.anchors.point a) (V.retention.free j)) < ε) → V.retention.reads x

/-- Near the anchors, every free point of the end whose free inputs of the start
lie in the free room of the start, and about which the start reads, lies in the
free room of the end. -/
def ReadsRoom (V : Segment X I E) : Prop :=
  ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ V.ReadsAnchors r ∧ ∀ᶠ t in atTop, ∀ v : Space E.k,
    dist v (E.field.freeInput (E.anchors.point t)) < s →
    (fun j => v (Fin.cast V.sameFree j)) ∈ I.field.core.freeDomain →
    V.ReadsNear r (fun j => v (Fin.cast V.sameFree j)) →
    v ∈ E.field.core.freeDomain

/-- A cut set which contains every nearby free point of the free room about which
the start reads. -/
def ReadsCut (V : Segment X I E) (W : Set (Space E.k)) (s r : ℝ) : Prop :=
  V.ReadsAnchors r ∧ ∀ᶠ t in atTop, ∀ v ∈ E.field.core.freeDomain, dist v (E.field.freeInput (E.anchors.point t)) < s →
    V.ReadsNear r (fun j => v (Fin.cast V.sameFree j)) → v ∈ W

/-- Without an explicit cut after the start, the room of the start is the room
of the end. -/
theorem readsRoom_of_uncut (V : Segment X I E)
    (uncut : ∀ i ∈ E.instructions.drop I.instructions.length, i.noCut) : V.ReadsRoom := by
  have keep := V.earlier.keepsFreeDomain uncut
  obtain ⟨r, hr, read⟩ := V.initial.readings
  refine ⟨r, 1, hr, one_pos, read, ?_⟩
  filter_upwards [keep V.sameFree 1] with t ht v near start _
  refine ht v start fun j => ?_
  have d := dist_le_pi_dist v (E.field.freeInput (E.anchors.point t)) j
  rw [Real.dist_eq] at d
  exact d.trans near.le

/-- An extension without an explicit cut keeps the room. -/
theorem ReadsRoom.extend {V : Segment X I E} (room : V.ReadsRoom) (S : Segment E E Z)
    (uncut : ∀ i ∈ Z.instructions.drop E.instructions.length, i.noCut) : (V.extend S).ReadsRoom := by
  obtain ⟨r, s, hr, hs, anc, room⟩ := room
  have keep := S.earlier.keepsFreeDomain uncut
  have tr := S.earlier.tracks_anchors
  refine ⟨r, s / 2, hr, half_pos hs, anc, ?_⟩
  filter_upwards [tr.1.eventually room, keep S.sameFree s, tr.2.2 (s / 2) (half_pos hs)]
    with t hE hZ close v near start reads
  have nearE : dist (fun j => v (Fin.cast S.sameFree j))
      (E.field.freeInput (E.anchors.point (E.indexAt Z S.earlier t))) < s := by
    refine (dist_pi_lt_iff hs).mpr fun j => ?_
    have c := close j
    have read := S.earlier.read_free S.sameFree (Z.anchors.point t) j
    simp only [Function.comp_apply] at c
    rw [read] at c
    have d := dist_le_pi_dist v (Z.field.freeInput (Z.anchors.point t)) (Fin.cast S.sameFree j)
    rw [Real.dist_eq] at d ⊢
    calc |v (Fin.cast S.sameFree j) - E.anchors.point (E.indexAt Z S.earlier t) (Fin.natAdd E.n j)|
        ≤ |v (Fin.cast S.sameFree j) - Z.anchors.point t (Fin.natAdd Z.n (Fin.cast S.sameFree j))| +
          |Z.anchors.point t (Fin.natAdd Z.n (Fin.cast S.sameFree j)) -
            E.anchors.point (E.indexAt Z S.earlier t) (Fin.natAdd E.n j)| := abs_sub_le _ _ _
      _ < s / 2 + s / 2 := add_lt_add_of_le_of_lt (d.trans near.le) c
      _ = s := add_halves s
  refine hZ v (hE _ nearE start reads) fun j => ?_
  have d := dist_le_pi_dist v (Z.field.freeInput (Z.anchors.point t)) j
  rw [Real.dist_eq] at d
  exact d.trans (near.le.trans (half_le_self hs.le))

/-- A later calculation with the same retention and without an explicit cut after
the end keeps the room. -/
theorem ReadsRoom.later {V : Segment X I E} (room : V.ReadsRoom) {W : Segment X I Z} (tail : E.Earlier Z)
    (same : W.retention = V.retention)
    (uncut : ∀ i ∈ Z.instructions.drop E.instructions.length, i.noCut) : W.ReadsRoom := by
  have hk : E.k = Z.k := V.sameFree.symm.trans W.sameFree
  obtain ⟨r, s, hr, hs, anc, room⟩ := room
  have anc' : W.ReadsAnchors r := by
    unfold ReadsAnchors at anc ⊢
    rw [same]
    exact anc
  have keep := tail.keepsFreeDomain uncut
  have tr := tail.tracks_anchors
  refine ⟨r, s / 2, hr, half_pos hs, anc', ?_⟩
  filter_upwards [tr.1.eventually room, keep hk s, tr.2.2 (s / 2) (half_pos hs)]
    with t hE hZ close v near start reads
  have readsV : V.ReadsNear r (fun j => (fun l => v (Fin.cast hk l)) (Fin.cast V.sameFree j)) := by
    unfold ReadsNear at reads ⊢
    rw [← same]
    exact reads
  have nearE : dist (fun j => v (Fin.cast hk j))
      (E.field.freeInput (E.anchors.point (E.indexAt Z tail t))) < s := by
    refine (dist_pi_lt_iff hs).mpr fun j => ?_
    have c := close j
    have read := tail.read_free hk (Z.anchors.point t) j
    simp only [Function.comp_apply] at c
    rw [read] at c
    have d := dist_le_pi_dist v (Z.field.freeInput (Z.anchors.point t)) (Fin.cast hk j)
    rw [Real.dist_eq] at d ⊢
    calc |v (Fin.cast hk j) - E.anchors.point (E.indexAt Z tail t) (Fin.natAdd E.n j)|
        ≤ |v (Fin.cast hk j) - Z.anchors.point t (Fin.natAdd Z.n (Fin.cast hk j))| +
          |Z.anchors.point t (Fin.natAdd Z.n (Fin.cast hk j)) -
            E.anchors.point (E.indexAt Z tail t) (Fin.natAdd E.n j)| := abs_sub_le _ _ _
      _ < s / 2 + s / 2 := add_lt_add_of_le_of_lt (d.trans near.le) c
      _ = s := add_halves s
  refine hZ v (hE _ nearE start readsV) fun j => ?_
  have d := dist_le_pi_dist v (Z.field.freeInput (Z.anchors.point t)) j
  rw [Real.dist_eq] at d
  exact d.trans (near.le.trans (half_le_self hs.le))

/-- The selected product cut of a chart is read on the selected anchors. -/
theorem selectedCut_anchor {t : ℕ → ℕ} (ht : StrictMono t) {U : Set (Space E.n)} {W : Set (Space E.k)}
    (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point (t a) ∈ productSet U W) (a : ℕ) :
    (E.selectedCut ht cut points).endpoint.anchors.point a = E.anchors.point (t a) := rfl

/-- A cut which contains every nearby free point about which the start reads keeps
the room. -/
theorem ReadsRoom.readingCut {V : Segment X I E} (room : V.ReadsRoom) {t : ℕ → ℕ} (ht : StrictMono t)
    {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
    (points : ∀ a, E.anchors.point (t a) ∈ productSet U W) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (reads : V.ReadsCut W s r) : (V.extend (E.readingSegment ht cut points)).ReadsRoom := by
  obtain ⟨r₀, s₀, hr₀, hs₀, anc₀, room⟩ := room
  obtain ⟨anc₁, reads⟩ := reads
  have anc : V.ReadsAnchors (max r₀ r) := by
    filter_upwards [anc₀, anc₁] with a h₀ h₁
    obtain ⟨ε₀, hε₀, f₀⟩ := h₀
    obtain ⟨ε₁, hε₁, f₁⟩ := h₁
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun x hx near close => ?_⟩
    rcases lt_max_iff.mp near with h | h
    · exact f₀ x hx h fun j => (close j).trans_le (min_le_left _ _)
    · exact f₁ x hx h fun j => (close j).trans_le (min_le_right _ _)
  refine ⟨max r₀ r, min s₀ s, lt_max_of_lt_left hr₀, lt_min hs₀ hs, anc, ?_⟩
  filter_upwards [ht.tendsto_atTop.eventually room, ht.tendsto_atTop.eventually reads]
    with a hE hW v near start rd
  rw [selectedCut_anchor ht cut points a] at near
  have inE : v ∈ E.field.core.freeDomain :=
    hE v (near.trans_le (min_le_left _ _)) start (rd.mono (le_max_left _ _))
  exact hW v inE (near.trans_le (min_le_right _ _)) (rd.mono (le_max_right _ _))

end Segment

#print axioms Change.uncut
#print axioms Change.opening_uncut
#print axioms Change.IsNarrow.cast
#print axioms Change.IsNarrow.shape_none
#print axioms Change.not_narrow_of_shape
#print axioms Segment.uncut_of_changes
#print axioms Segment.uncut_of_single
#print axioms Segment.ReadsNear.mono
#print axioms Segment.readsRoom_of_uncut
#print axioms Segment.uncut_of_append
#print axioms Segment.uncut_of_final
#print axioms Segment.ReadsRoom.extend
#print axioms Segment.ReadsRoom.later
#print axioms Segment.selectedCut_anchor
#print axioms Segment.ReadsRoom.readingCut

end Hilbert16.CleanRoom

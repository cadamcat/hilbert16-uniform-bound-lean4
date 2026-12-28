import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AfterPlainReads
import Hilbert16.CleanRoom.Tools.BoundedCompositeStoreFront
import Hilbert16.CleanRoom.Tools.CompositeMemberCounts
import Hilbert16.CleanRoom.Tools.CompositeMemberLayout
import Hilbert16.CleanRoom.Tools.CompositeMemberValid
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.QuietPreludeWidth
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.ReplayedAddedInputs
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.SingleThicknessCharges
import Hilbert16.CleanRoom.Tools.TraceAnyLift
import Hilbert16.CleanRoom.Tools.TrackedRoom
import Hilbert16.Retest.PrefixSupport
/-! # The replay after a front store, read from the realization

A member whose unit is not a name first stores the unit on the realization and
then replays the block on the stored chart. Read from the realization, the
store followed by the replay has the changes of the replay after one store,
which has no shape, is neither a promotion nor a restriction, and keeps every
input. So it keeps the added inputs, has the promotions of the replay, has no
restriction and admissible changes when the replay has them, and, followed by
a member of the smaller family, has admissible changes. Its clock on the
anchors is the clock of the store after that of the replay, so it keeps the
anchors and reads the width of the realization, and it is charged in that
width at its hits when the replay is charged in the stored width and the unit
is moderate. The stored width keeps the room of the width of the realization.
Source: `05-elimination.tex:598–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A moderate factor stays moderate in eventually equal scales and widths. -/
theorem Factors.moderate_congr {M : ℕ} {γ : Space M} {s s' : ℕ → Space M} {ρ ρ' : ℕ → ℝ}
    (h : Factors.moderate γ s ρ) (hs : ∀ᶠ a in atTop, s' a = s a) (hρ : ∀ᶠ a in atTop, ρ' a = ρ a) :
    Factors.moderate γ s' ρ' := by
  obtain ⟨N, ev⟩ := h
  refine ⟨N, ?_⟩
  filter_upwards [ev, hs, hρ] with a h₁ h₂ h₃
  simp only [h₂, h₃]
  exact h₁

/-- A moderate factor stays moderate along a cofinal clock. -/
theorem Factors.moderate_comp {M : ℕ} {γ : Space M} {s : ℕ → Space M} {ρ : ℕ → ℝ}
    (h : Factors.moderate γ s ρ) {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) :
    Factors.moderate γ (s ∘ t) (ρ ∘ t) := by
  obtain ⟨N, ev⟩ := h
  exact ⟨N, ht.eventually ev⟩

private theorem heq_free_val' {a b c d : ℕ} (f : Fin a ↪o Fin b) (g : Fin c ↪o Fin d) (h : HEq f g)
    (hac : a = c) (hbd : b = d) (x : Fin a) : (f x).val = (g (Fin.cast hac x)).val := by
  subst hac
  subst hbd
  cases eq_of_heq h
  rfl

/-- A cast of changes between equal indices is the identity on a list. -/
theorem Change.map_cast_self {M K : ℕ} (h₁ : M = M) (h₂ : K = K) (l : List (Change M K)) :
    l.map (Change.cast h₁ h₂) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

/-- The boundaries of a plain front followed by a segment, after the front, are
those of the segment. -/
theorem Segment.afterPlain_boundary {X J₁ J₂ E : Endpoint source} (S : Segment J₁ J₁ J₂) (G : Segment X J₂ E)
    (r : Retention X J₁) (c : ℕ → ℕ) (init : r.Starts c) (t : ℕ) :
    (S.afterPlain G r c init).boundary (S.changes.length + t) = G.boundary t := by
  unfold Segment.boundary
  rw [Segment.afterPlain_changes, List.take_length_add_append, List.flatMap_append, List.length_append,
    ← List.map_take, Change.flatMap_cast]
  have e := congrArg List.length S.expands
  rw [List.length_append] at e
  omega

/-- The added inputs which a replay keeps at its comparison, found for every
input outside the positions of a member of the smaller family. -/
theorem Segment.composite_member_added {X J I' J₁ K D₀ V E : Endpoint source}
    (R₂ : Segment X J I') (G : Segment X J₁ K) (BD : Segment D₀ I' V) (C' : Segment D₀ K E)
    {p : Retention J J₁} {out : Retention I' K} (same : out.sameInsertion p) (passOut : out.Passive)
    (ret : G.retention = R₂.retention.compose p)
    (raised : List.Forall₂ (RaisedReplay source (J₁.n - J.n) (J₁.d - J.d) p.free) R₂.changes G.changes)
    (keeps : ∀ c ∈ G.changes, c.KeepsAdded (J₁.n - J.n) p.free)
    (added : ∀ i ∉ range BD.retention.position, ∃ l ∉ range R₂.retention.position,
      Change.preserves R₂.changes (InputPlace.ofIndex l) (InputPlace.ofIndex i))
    (position : ∀ y, C'.retention.position y = out.position (BD.retention.position y)) :
    ∀ j ∉ range C'.retention.position, ∃ l ∉ range G.retention.position,
      Change.preserves G.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j) := by
  have pass : p.Passive := same.2.2.1
  have count : K.n - I'.n = J₁.n - J.n := same.2.2.2.symm
  have hk : K.k = J₁.k := G.sameFree.symm
  have hk₀ : I'.k = J.k := R₂.sameFree.symm
  have positions : ∀ i, (p.ordinary i).val = (J₁.n - J.n) + i.val := pass.1
  have whole : G.changes.take R₂.changes.length = G.changes := by
    rw [raised.length_eq]
    exact List.take_of_length_le (le_refl _)
  intro j hj
  by_cases hout : j ∈ range out.position
  · obtain ⟨i, rfl⟩ := hout
    have notB : i ∉ range BD.retention.position := by
      rintro ⟨y, rfl⟩
      exact hj ⟨y, position y⟩
    obtain ⟨l₀, fresh, trace⟩ := added i notB
    induction i using Fin.addCases with
    | left o =>
      rw [InputPlace.ofIndex_left] at trace
      obtain ⟨l, hl, tr⟩ := Segment.lifted_bounded_origin_raised R₂ G p ret positions raised
        R₂.changes.length o.val ⟨l₀, fresh, by rw [List.take_of_length_le (le_refl _)]; exact trace⟩
      refine ⟨l, hl, ?_⟩
      rw [whole] at tr
      have place : InputPlace.ofIndex (out.position (Fin.castAdd I'.k o)) =
          .ordinary ((J₁.n - J.n) + o.val) := by
        simp only [Retention.position, Fin.addCases_left, InputPlace.ofIndex_left]
        rw [passOut.1 o, count]
      rw [place]
      exact tr
    | right f =>
      rw [InputPlace.ofIndex_right] at trace
      obtain ⟨l, hl, tr⟩ := Segment.lifted_free_origin_raised R₂ G p ret raised
        R₂.changes.length (Fin.cast hk₀ f) ⟨l₀, fresh, by rw [List.take_of_length_le (le_refl _)]; exact trace⟩
      refine ⟨l, hl, ?_⟩
      rw [whole] at tr
      have place : InputPlace.ofIndex (out.position (Fin.natAdd I'.n f)) =
          .free (p.free (Fin.cast hk₀ f)).val := by
        simp only [Retention.position, Fin.addCases_right, InputPlace.ofIndex_right]
        rw [heq_free_val' out.free p.free same.2.1.symm hk₀ hk f]
      rw [place]
      exact tr
  · obtain ⟨l, hl, eq⟩ := Retention.same_added_place passOut pass count hk hk₀ same.2.1.symm j hout
    refine ⟨l, ?_, ?_⟩
    · rw [ret]
      exact Retention.not_mem_range_compose_position hl
    · rw [← eq]
      exact Retention.added_preserved pass keeps l hl

section Store

variable {X K : Endpoint source} {J₁ : Endpoint source} (f : PacketFormula (J₁.d+1) J₁.n J₁.m J₁.k)
  (admW : Stage.wellFormed J₁.slots J₁.anchors f) (ok : (J₁.history.packet f).isSome)
  (pos : ((J₁.history.packet f).get ok).Positive) (can : Stage.canStore J₁.slots J₁.anchors f ok)
  (G : Segment X (Retention.rightStored f admW ok pos can) K) (r : Retention X J₁) (c : ℕ → ℕ)
  (init : r.Starts c)

/-- The changes are the store and then those of the replay. -/
theorem Segment.storeThen_changes_eq :
    (Segment.storeThen f admW ok pos can G r c init).changes = .store f :: G.changes := by
  exact congrArg (List.cons (Change.store f)) (Change.map_cast_self _ _ G.changes)

/-- The shapes are those of the replay. -/
theorem Segment.storeThen_shape :
    (Segment.storeThen f admW ok pos can G r c init).shape = G.shape := by
  change (Segment.storeThen f admW ok pos can G r c init).changes.filterMap Change.shape =
    G.changes.filterMap Change.shape
  rw [Segment.storeThen_changes_eq]
  rfl

/-- The promotions are those of the replay. -/
theorem Segment.storeThen_promotions :
    ((Segment.storeThen f admW ok pos can G r c init).changes.filter Change.isPromotion).length =
      (G.changes.filter Change.isPromotion).length := by
  rw [Segment.storeThen_changes_eq]
  rfl

/-- There is no restriction when the replay has none. -/
theorem Segment.storeThen_noRestriction (noG : G.noRestriction) :
    (Segment.storeThen f admW ok pos can G r c init).noRestriction := by
  intro l mem
  rw [Segment.storeThen_changes_eq] at mem
  rcases List.mem_cons.mp mem with h | h
  · cases h
  · exact noG l h

/-- The added inputs are kept when the replay keeps them on the stored chart. -/
theorem Segment.storeThen_keepsAdded {J : Endpoint source} {p : Retention J J₁}
    (keeps : ∀ ch ∈ G.changes,
      ch.KeepsAdded ((Retention.rightStored f admW ok pos can).n - J.n) (p.storeRight f admW ok pos can).free) :
    ∀ ch ∈ (Segment.storeThen f admW ok pos can G r c init).changes, ch.KeepsAdded (J₁.n - J.n) p.free := by
  intro ch hch
  rw [Segment.storeThen_changes_eq] at hch
  rcases List.mem_cons.mp hch with rfl | h
  · intro sh hsh
    simp [Change.shape] at hsh
  · exact keeps ch h

/-- The anchors of the start are read on the clock of the store after that of
the replay. -/
theorem Segment.storeThen_indexAt :
    J₁.indexAt K (Segment.storeThen f admW ok pos can G r c init).earlier =
      Retention.storeClock f ok can ∘ (Retention.rightStored f admW ok pos can).indexAt K G.earlier := by
  funext a
  have e := congrFun (Endpoint.indexAt_trans (J₁.history.storeSegment f admW ok pos can).earlier G.earlier) a
  have s := congrFun (storeSegment_indexAt f admW ok pos can)
    ((Retention.rightStored f admW ok pos can).indexAt K G.earlier a)
  exact e.trans s

/-- The boundaries after the store are those of the replay. -/
theorem Segment.storeThen_boundary (j : ℕ) :
    (Segment.storeThen f admW ok pos can G r c init).boundary (j + 1) = G.boundary j := by
  have h := (J₁.history.storeSegment f admW ok pos can).afterPlain_boundary G r c init j
  rw [Nat.add_comm]
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The changes are admissible when those of the replay are, and the retention
read from the realization has the names, free inputs and positions of the
retention of the replay. -/
theorem Segment.storeThen_valid
    (hnode : ∀ i, r.node i = G.retention.node i) (hfree : ∀ i, r.free i = G.retention.free i)
    (hposition : ∀ y, r.position y = G.retention.position y)
    (valid : ∀ j ch, G.changes[j]? = some ch → G.validChange j ch) :
    ∀ j ch, (Segment.storeThen f admW ok pos can G r c init).changes[j]? = some ch →
      (Segment.storeThen f admW ok pos can G r c init).validChange j ch := by
  intro j ch hch
  rw [Segment.storeThen_changes_eq] at hch
  cases j with
  | zero =>
    have e : ch = .store f := (Option.some.inj hch).symm
    subst e
    exact True.intro
  | succ j =>
    rw [List.getElem?_cons_succ] at hch
    have v := valid j ch hch
    have hs : (Segment.storeThen f admW ok pos can G r c init).stage (j + 1) = G.stage j := by
      unfold Segment.stage
      rw [Segment.storeThen_boundary]
    have hsi : (Segment.storeThen f admW ok pos can G r c init).structuralIndex (j + 1) =
        G.structuralIndex j := by
      unfold Segment.structuralIndex
      rw [Segment.storeThen_changes_eq, List.take_succ_cons]
      rfl
    have pres : ∀ u w, Change.preserves ((Segment.storeThen f admW ok pos can G r c init).changes.take (j + 1)) u w ↔
        Change.preserves (G.changes.take j) u w := by
      intro u w
      have e : j + 1 = (J₁.history.storeSegment f admW ok pos can).changes.length + j := by
        rw [Nat.add_comm]
        rfl
      rw [e]
      exact (J₁.history.storeSegment f admW ok pos can).afterPlain_preserves_take G r c init rfl j u w
    cases ch with
    | thickness b' u' t' =>
      simp only [Segment.validChange] at v ⊢
      rw [hs]
      exact v
    | scaling d' b' u' ν' strict' l' h' v' =>
      simp only [Segment.validChange] at v ⊢
      rw [hs]
      exact v
    | promotion count' b' p' v' =>
      simp only [Segment.validChange] at v ⊢
      rw [hs, hsi]
      obtain ⟨corr, w, ξ, z, h₁, h₂, h₃, reg, chain, l, hl, pr⟩ := v
      refine ⟨corr, w, ξ, z, h₁, h₂, h₃, reg, fun h₀ => ?_, l, fun ⟨y, hy⟩ => hl ⟨y, (hposition y).symm.trans hy⟩,
        (pres _ _).mpr pr⟩
      obtain ⟨⟨same, len, node, sole, notin, first, coeff, bounded, free, scaleK, tend⟩, log⟩ := chain h₀
      refine ⟨⟨same, len, node, sole, fun i => ⟨fun ⟨y, hy⟩ => (notin i).1 ⟨y, (hnode y).symm.trans hy⟩,
        (notin i).2⟩, first, coeff, bounded, fun j hj => ?_, scaleK, tend⟩, log⟩
      obtain ⟨a₁, a₂, a₃⟩ := free j hj
      exact ⟨fun ⟨y, hy⟩ => a₁ ⟨y, (hfree y).symm.trans hy⟩, a₂, a₃⟩
    | _ => exact True.intro

end Store

section Realization

variable {X J I' K : Endpoint source} {J₁ : Endpoint source} (f : PacketFormula (J₁.d+1) J₁.n J₁.m J₁.k)
  (admW : Stage.wellFormed J₁.slots J₁.anchors f) (ok : (J₁.history.packet f).isSome)
  (pos : ((J₁.history.packet f).get ok).Positive) (can : Stage.canStore J₁.slots J₁.anchors f ok)
  {p : Retention J J₁} (R₂ : Segment X J I')
  (G : Segment X (Retention.rightStored f admW ok pos can) K) (c : ℕ → ℕ)
  (init : (R₂.retention.compose p).Starts c)

set_option backward.isDefEq.respectTransparency false in
/-- The changes of the store and the replay are admissible when those of the
replay are. -/
theorem Segment.storeThen_valid_of_replay
    (retG : G.retention = R₂.retention.compose (p.storeRight f admW ok pos can))
    (valid : ∀ j ch, G.changes[j]? = some ch → G.validChange j ch) :
    ∀ j ch, (Segment.storeThen f admW ok pos can G (R₂.retention.compose p) c init).changes[j]? = some ch →
      (Segment.storeThen f admW ok pos can G (R₂.retention.compose p) c init).validChange j ch :=
  Segment.storeThen_valid f admW ok pos can G _ c init (fun i => by rw [retG]; rfl) (fun i => by rw [retG]; rfl)
    (fun y => by rw [retG]; rfl) valid

set_option backward.isDefEq.respectTransparency false in
/-- The store and the replay followed by a member of the smaller family have
admissible changes when the replay and the member have them. -/
theorem Segment.composite_member_valid_storeThen
    (retG : G.retention = R₂.retention.compose (p.storeRight f admW ok pos can))
    {D₀ V E : Endpoint source} (BD : Segment D₀ I' V)
    (C' : Segment D₀ K E) {out : Retention I' K} (same : out.sameInsertion (p.storeRight f admW ok pos can))
    (passOut : out.Passive)
    (raised : List.Forall₂ (RaisedReplay source ((Retention.rightStored f admW ok pos can).n - J.n)
      ((Retention.rightStored f admW ok pos can).d - J.d) (p.storeRight f admW ok pos can).free) R₂.changes G.changes)
    (keeps : ∀ ch ∈ G.changes, ch.KeepsAdded ((Retention.rightStored f admW ok pos can).n - J.n)
      (p.storeRight f admW ok pos can).free)
    (added : ∀ i ∉ range BD.retention.position, ∃ l ∉ range R₂.retention.position,
      Change.preserves R₂.changes (InputPlace.ofIndex l) (InputPlace.ofIndex i))
    (position : ∀ y, C'.retention.position y = out.position (BD.retention.position y))
    (active : 0 < G.shape.length)
    (validG : ∀ j ch, G.changes[j]? = some ch → G.validChange j ch)
    (validC : ∀ j ch, C'.changes[j]? = some ch → C'.validChange j ch) :
    ∀ j ch, ((Segment.storeThen f admW ok pos can G (R₂.retention.compose p) c init).extend C'.suffix).changes[j]? =
        some ch →
      ((Segment.storeThen f admW ok pos can G (R₂.retention.compose p) c init).extend C'.suffix).validChange j ch := by
  apply Segment.extend_valid_retested _ C'
  · rw [Segment.storeThen_shape]
    exact active
  · exact Segment.storeThen_valid_of_replay f admW ok pos can R₂ G c init retG validG
  · exact validC
  · intro j hj
    obtain ⟨l, hl, pr⟩ := Segment.composite_member_added R₂ G BD C' same passOut retG raised keeps added position j hj
    refine ⟨l, ?_, ?_⟩
    · rw [retG] at hl
      exact hl
    · exact ((J₁.history.storeSegment f admW ok pos can).afterPlain_preserves G _ c init rfl _ _).mpr pr

end Realization

#print axioms Change.map_cast_self
#print axioms Segment.afterPlain_boundary
#print axioms Factors.moderate_congr
#print axioms Factors.moderate_comp
#print axioms Segment.composite_member_added
#print axioms Segment.storeThen_changes_eq
#print axioms Segment.storeThen_shape
#print axioms Segment.storeThen_promotions
#print axioms Segment.storeThen_noRestriction
#print axioms Segment.storeThen_keepsAdded
#print axioms Segment.storeThen_indexAt
#print axioms Segment.storeThen_boundary
#print axioms Segment.storeThen_valid
#print axioms Segment.storeThen_valid_of_replay
#print axioms Segment.composite_member_valid_storeThen

end Hilbert16.CleanRoom

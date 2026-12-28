import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.CompositeLayout
import Hilbert16.CleanRoom.Tools.LiftedMemberLayout
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.TraceAnyLift
/-! # The records and exogenous inputs of a member read after a replayed prefix

A member of the composed family replays the continuation of the composed block
on its realization and then follows a member of the smaller family. Its records
are the references of the composed block placed by the realization. Its
exogenous inputs are the inputs which the realization adds. These stand at the
same places as the inputs which the realization of the smaller block's start
adds: the added ordinary inputs in front, the added free inputs by position.
The replay keeps each of them, so it carries each exogenous input of the
composed member to the exogenous input of the smaller member at the same place.
The layout of the composed member is that of the smaller member, read through
the bijection of the independent coordinates of the fixed prefix with the
exogenous block inserted.
Source: `05-elimination.tex:84–98,334–381,598–605,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A list of changes each keeping the added inputs preserves each of them. -/
theorem Change.preserves_of_keepsAdded {e k' M K : ℕ} {free : Fin k' ↪o Fin K} {cs : List (Change M K)}
    (h : ∀ c ∈ cs, c.KeepsAdded e free) :
    (∀ x < e, Change.preserves cs (.ordinary x) (.ordinary x)) ∧
      ∀ j : ℕ, (∀ i, (free i).val ≠ j) → Change.preserves cs (.free j) (.free j) := by
  constructor
  · intro x hx
    apply Change.preserves_of_each
    intro sh hsh
    obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp hsh
    exact ((h c hc) sh eq).1 x hx
  · intro j hj
    apply Change.preserves_of_each
    intro sh hsh
    obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp hsh
    exact ((h c hc) sh eq).2 j hj

private theorem range_cast_heq_emb {a b c d : ℕ} (f : Fin a ↪o Fin b) (g : Fin c ↪o Fin d) (h : HEq f g)
    (hac : a = c) (hbd : b = d) (j : Fin b) : j ∈ range f ↔ Fin.cast hbd j ∈ range g := by
  subst hac
  subst hbd
  cases eq_of_heq h
  simp

private theorem heq_emb_val {a b c d : ℕ} (f : Fin a ↪o Fin b) (g : Fin c ↪o Fin d) (h : HEq f g)
    (hac : a = c) (hbd : b = d) (i : Fin a) : (g (Fin.cast hac i)).val = (f i).val := by
  subst hac
  subst hbd
  cases eq_of_heq h
  rfl

/-- An input which one passive comparison adds has a twin at the same place
among the inputs which another passive comparison with the same insertion adds. -/
theorem Retention.same_added_place {E D E' D' : Endpoint source} {g : Retention E D} {g' : Retention E' D'}
    (pass : g.Passive) (pass' : g'.Passive) (count : D.n - E.n = D'.n - E'.n) (hk : D.k = D'.k)
    (hk₀ : E.k = E'.k) (free : HEq g.free g'.free) (l : Fin (D.n + D.k)) (hl : l ∉ range g.position) :
    ∃ l' : Fin (D'.n + D'.k), l' ∉ range g'.position ∧ InputPlace.ofIndex l' = InputPlace.ofIndex l := by
  induction l using Fin.addCases with
  | left x =>
    have small : x.val < D.n - E.n :=
      (pass.ordinary_not_range x).mp ((Retention.position_ordinary_not_range x).mp hl)
    let x' : Fin D'.n := ⟨x.val, by omega⟩
    refine ⟨Fin.castAdd D'.k x', ?_, by rw [InputPlace.ofIndex_left, InputPlace.ofIndex_left]⟩
    rw [Retention.position_ordinary_not_range]
    exact (pass'.ordinary_not_range x').mpr (by show x.val < D'.n - E'.n; omega)
  | right y =>
    have hy : y ∉ range g.free := (Retention.position_free_not_range y).mp hl
    refine ⟨Fin.natAdd D'.n (Fin.cast hk y), ?_, by simp⟩
    rw [Retention.position_free_not_range]
    intro mem
    exact hy ((range_cast_heq_emb g.free g'.free free hk₀ hk y).mpr mem)

/-- The inputs which the realization of the smaller block's start adds, listed
by an embedding, are listed at the same places by an embedding of the inputs
which the realization of the composed block's start adds. -/
theorem Retention.exogenous_back {J I' J₁ K : Endpoint source} {p : Retention J J₁} {out : Retention I' K}
    (same : out.sameInsertion p) (passOut : out.Passive) (hk : J₁.k = K.k) (hk₀ : J.k = I'.k) {e : ℕ}
    (ex : Fin e ↪ Fin (K.n + K.k)) (exo : ∀ j, j ∈ range ex ↔ j ∉ range out.position) :
    ∃ ex₁ : Fin e ↪ Fin (J₁.n + J₁.k), (∀ j, j ∈ range ex₁ ↔ j ∉ range p.position) ∧
      ∀ i, InputPlace.ofIndex (ex₁ i) = InputPlace.ofIndex (ex i) := by
  have pass : p.Passive := same.2.2.1
  have count : J₁.n - J.n = K.n - I'.n := same.2.2.2
  have back (i : Fin e) : ∃ l : Fin (J₁.n + J₁.k), l ∉ range p.position ∧
      InputPlace.ofIndex l = InputPlace.ofIndex (ex i) :=
    Retention.same_added_place passOut pass count.symm hk.symm hk₀.symm same.2.1.symm (ex i)
      ((exo _).mp ⟨i, rfl⟩)
  choose f hf using back
  have inj : Function.Injective f := by
    intro i i' eq
    have places : InputPlace.ofIndex (ex i) = InputPlace.ofIndex (ex i') := by
      rw [← (hf i).2, ← (hf i').2, eq]
    exact ex.injective (InputPlace.ofIndex_injective places)
  refine ⟨⟨f, inj⟩, fun j => ⟨?_, fun hj => ?_⟩, fun i => (hf i).2⟩
  · rintro ⟨i, rfl⟩
    exact (hf i).1
  · obtain ⟨l, hl, place⟩ := Retention.same_added_place pass passOut count hk hk₀ same.2.1 j hj
    obtain ⟨i, rfl⟩ := (exo l).mpr hl
    refine ⟨i, InputPlace.ofIndex_injective ?_⟩
    change InputPlace.ofIndex (f i) = InputPlace.ofIndex j
    rw [(hf i).2, place]

set_option backward.isDefEq.respectTransparency false in
/-- The layout of a member made of a replayed continuation and a member of the
smaller family: the records are the references of the composed block placed by
the realization, the exogenous inputs are the inputs which the realization adds,
each at the place of an exogenous input of the smaller member, and the final
coordinate order is that of the smaller member, read through the bijection of
the fixed prefix with the exogenous block inserted. -/
theorem Layout.composite_member {X J I' D₀ J₁ K E : Endpoint source}
    (R : Segment X J I') {r : ℕ} (refs : Fin r ↪ Fin (J.n + J.k))
    (hrefs : ∀ j, j ∈ range refs ↔ j ∉ range R.retention.position)
    {p : Retention J J₁} {out : Retention I' K} (same : out.sameInsertion p) (passOut : out.Passive)
    (hk₀ : J.k = I'.k)
    (G : Segment X J₁ K) (ret : G.retention = R.retention.compose p)
    (keeps : ∀ c ∈ G.changes, c.KeepsAdded (J₁.n - J.n) p.free)
    (C' : Segment D₀ K E) {e r' : ℕ} (L' : Layout C' e r')
    (exo' : ∀ j, j ∈ range L'.exogenous ↔ j ∉ range out.position)
    (Q : Fin (X.n + X.k) ≃ Fin (D₀.n + D₀.k)) (φ : Fin X.k → Fin D₀.k)
    (Qfree : ∀ j, Q (Fin.natAdd X.n j) = Fin.natAdd D₀.n (φ j))
    (oldFree : ∀ j, (G.extend C'.suffix).oldFree j = C'.oldFree (φ j))
    (bounded : ∀ i j, p.position (refs i) = Fin.castAdd J₁.k j →
      (G.extend C'.suffix).boundedOutput (p.position (refs i))) :
    ∃ L : Layout (G.extend C'.suffix) e r, (∀ i, L.records i = p.position (refs i)) ∧
      (∀ j, j ∈ range L.exogenous ↔ j ∉ range p.position) ∧
      L.perm = (insertBijection e Q).trans L'.perm ∧
      ∀ i, InputPlace.ofIndex (L.exogenous i) = InputPlace.ofIndex (L'.exogenous i) := by
  have hk : J₁.k = K.k := G.sameFree
  have pass : p.Passive := same.2.2.1
  have count : J₁.n - J.n = K.n - I'.n := same.2.2.2
  obtain ⟨ex, hex, place⟩ := Retention.exogenous_back same passOut hk hk₀ L'.exogenous exo'
  let records : Fin r ↪ Fin (J₁.n + J₁.k) := refs.trans p.positionEmbedding
  have added : ∀ l, l ∈ range records ∨ l ∈ range ex ↔ l ∉ range G.retention.position := by
    intro l
    rw [ret, Retention.compose_position]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · rintro ⟨y, hy⟩
        have eq := p.position_injective hy
        exact (hrefs _).mp ⟨i, rfl⟩ ⟨y, eq⟩
      · rintro ⟨y, hy⟩
        exact (hex _).mp ⟨i, rfl⟩ ⟨R.retention.position y, hy⟩
    · intro hl
      by_cases mem : l ∈ range p.position
      · obtain ⟨y, rfl⟩ := mem
        left
        have hy : y ∉ range R.retention.position := fun ⟨z, hz⟩ => hl ⟨z, by simp [hz]⟩
        obtain ⟨i, rfl⟩ := (hrefs y).mpr hy
        exact ⟨i, rfl⟩
      · exact Or.inr ((hex l).mpr mem)
  have disjoint : Disjoint (range records) (range ex) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ mem
    exact (hex _).mp mem ⟨refs i, rfl⟩
  have path : ∀ i, Change.preserves G.changes (InputPlace.ofIndex (ex i))
      (InputPlace.ofIndex (L'.exogenous i)) := by
    intro i
    rw [place i]
    have outside := (exo' (L'.exogenous i)).mp ⟨i, rfl⟩
    generalize L'.exogenous i = l at outside ⊢
    have kept := Change.preserves_of_keepsAdded keeps
    induction l using Fin.addCases with
    | left x =>
      have small : x.val < K.n - I'.n :=
        (passOut.ordinary_not_range x).mp ((Retention.position_ordinary_not_range x).mp outside)
      rw [InputPlace.ofIndex_left]
      exact kept.1 x.val (by omega)
    | right y =>
      have hy : y ∉ range out.free := (Retention.position_free_not_range y).mp outside
      rw [InputPlace.ofIndex_right]
      refine kept.2 y.val fun i eq => hy ⟨Fin.cast hk₀ i, Fin.ext ?_⟩
      rw [heq_emb_val p.free out.free same.2.1 hk₀ hk i]
      exact eq
  let L := L'.prependMember (Pre := G) (insertBijection e Q) φ
    (fun j => insertBijection_free e Q j (φ j) (Qfree j)) (fun i => insertBijection_exogenous e Q i)
    oldFree records ex added disjoint path bounded
  exact ⟨L, fun _ => rfl, hex, rfl, place⟩

#print axioms Change.preserves_of_keepsAdded
#print axioms Retention.same_added_place
#print axioms Retention.exogenous_back
#print axioms Layout.composite_member

end Hilbert16.CleanRoom

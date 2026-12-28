import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.IdentityBounds
import Hilbert16.CleanRoom.IdentityLayout
import Hilbert16.CleanRoom.IdentityPrefix
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseKept
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WidthScale
/-! # The unrecorded chart in the coarse assertion

With no records there is a unique output and a unique derivative
into the record space. The same quantitative bounds therefore work
at every record accuracy. In the absence of a structural change all
the added inputs remain exogenous.
Source: `05-elimination.tex:636–673,682–705,725–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X J E : Endpoint source}
  {C : Segment X J E} {L : Layout C e 0} {D : PrefixData J} {ρ : ℕ → ℝ}

theorem Layout.consumes_empty (L : Layout C e 0) : L.consumes :=
  ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩

theorem Layout.recordError_empty (L : Layout C e 0) (pos : ∀ᶠ i in atTop, 0 ≤ ρ i)
    (ref : ℕ → Space 0) (acc : ℕ) : L.RecordError ρ ref acc := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [pos] with i hi
  rw [Subsingleton.elim (L.record (E.anchors.point i)) (ref i), sub_self, norm_zero, one_mul]
  exact pow_nonneg hi _

theorem Layout.Controlled.empty_records (h : L.Controlled D ρ order none)
    (pos : ∀ᶠ i in atTop, 0 ≤ C.hitScale ρ i) (acc : ℕ) :
    L.Controlled D ρ order (some acc) := by
  obtain ⟨hits, inv, records, extra, c, a₀, a₁, K, hc, h₀, h₁, hK, bound⟩ := h
  refine ⟨hits, inv, records, extra, c, a₀, a₁, K, hc, h₀, h₁, hK, ?_⟩
  filter_upwards [bound, pos] with i hi hp
  obtain ⟨room, sourceRoom, jets, iso, loss, B, _⟩ := hi
  refine ⟨room, sourceRoom, jets, iso, loss, B, ?_⟩
  intro p _ y _
  have empty : L.inverseRecords i B.inverse y = 0 := by
    ext x j
    exact Fin.elim0 j
  rw [empty, norm_zero]
  exact mul_nonneg hK.le (pow_nonneg hp _)

theorem Segment.reference_clock (C : Segment X J E) :
    ∀ᶠ a in atTop, X.index (C.index a) = E.index a := by
  have aligned : ∀ᶠ i in atTop, J.index i = X.index (C.clock i) := by
    rcases C.initial with ⟨rfl, _, eq⟩ | ⟨step, _⟩
    · rw [eq]
      exact Eventually.of_forall fun _ => rfl
    exact step.1.2.2.1
  filter_upwards [(Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually aligned]
    with i hi
  exact hi.symm.trans (congrFun C.earlier.index_eq i).symm

theorem Segment.identity_referenceAligned (X : Endpoint source) :
    (Segment.identity X).ReferenceAligned :=
  Endpoint.anchorsKept_refl (Segment.identity X).earlier

/-- Full anchor agreement implies every exogenous reference is fixed. -/
theorem Layout.exogenousAnchorsKept_of_aligned (L : Layout C e 0) (h : C.ReferenceAligned) :
    L.ExogenousAnchorsKept := h.mono fun _ eq j => congrFun eq (L.exogenous j)

theorem Segment.identity_committed (X : Endpoint source) (i : Fin (X.d + 1)) :
    (Segment.identity X).committed i [] [] ∧
      References (Segment.identity X) (Layout.identity X).records := by
  constructor
  · exact ⟨0, Layout.identity X, Layout.regular_identity X, (Layout.identity X).consumes_empty,
      Or.inl rfl⟩
  · intro j
    exact ⟨fun ⟨i, _⟩ => Fin.elim0 i, fun miss =>
      (miss ⟨j, Retention.identity_position X j⟩).elim⟩

theorem Segment.keeps_identity (C : Segment X J E) (w : StageWidth J)
    (empty : C.shape = []) :
    KeepsActive (Segment.identity X) [] C.retention C.clock w C := by
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  apply J.reached
  refine ⟨Or.inl rfl, C.earlier, C.retention, C.clock, C.initial, HEq.rfl, HEq.rfl, fun _ => rfl,
    C.stage_zero.symm, 0, Segment.QuietPrelude.refl (Nat.zero_le _), ?_, Or.inl ?_⟩
  · change List.Forall₂ _ [] C.shape
    rw [empty]
    exact .nil
  · exact empty

/-- The empty active plan remains empty when a member only
selects a tail and restricts the product room. The power bound
on the entire resulting chart is unchanged at every accuracy.
Source: `05-elimination.tex:636–658,682–705`. -/
theorem Segment.coarse_identity_member (i : Fin (X.d + 1)) (w : StageWidth J)
    (reg : w.Regular J) (M acc : ℕ) (empty : C.shape = [])
    (literal : C.retention.LiteralStart C.clock)
    (valid : L.Regular) (exogenous : L.ExogenousAnchorsKept)
    (field : ∀ x ∈ E.field.core.realDomain,
      let r := w.current J (C.atStart x)
      0 < r ∧ |(E.slots (C.outputSlot i valid.1.slots)).value x| ≤ r ^ M)
    (bounds : L.Controlled D (w.current J ∘ J.anchors.point) order none) :
    CoarseMember i (Segment.identity X) [] .nil (Layout.identity X).records
      C.retention C.clock w M order acc D C L := by
  have pos : ∀ᶠ a in atTop, 0 ≤ C.hitScale (w.current J ∘ J.anchors.point) a :=
    (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually
      (reg.vanishes.1.mono fun _ h => h.le)
  refine ⟨⟨valid, C.keeps_identity w empty, L.consumes_empty, fun j => Fin.elim0 j,
    ?_, field, bounds.empty_records pos acc, exogenous, C.index, C.reference_clock,
    L.recordError_empty pos _ acc⟩, ?_, literal⟩
  · intro j
    refine ⟨fun h => (L.added j).mp (.inr h), fun h => ?_⟩
    rcases (L.added j).mpr h with ⟨i, _⟩ | extra
    · exact Fin.elim0 i
    exact extra
  · change PendingFloor C w 0
    exact Or.inl empty

#print axioms Segment.identity_referenceAligned
#print axioms Layout.exogenousAnchorsKept_of_aligned
#print axioms Segment.coarse_identity_member
#print axioms Layout.recordError_empty
#print axioms Layout.Controlled.empty_records
#print axioms Segment.reference_clock
#print axioms Segment.identity_committed
#print axioms Segment.keeps_identity

end Hilbert16.CleanRoom

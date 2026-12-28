import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ConsumedRecordAssignment
import Hilbert16.CleanRoom.Tools.KeepsActivePrepend
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # A measured member made of a replayed prefix and a member of the smaller family

A member of the smaller family on a realization of the start of its block, read
after a prefix replayed on a realization of the start of a composed block, is a
measured member of the composed block, once its layout is regular, controlled in
the width of the realization, keeps its exogenous anchors and measures its records
at the completed hits of the composed block. Its active stages are those of the
smaller member, its field bound is the bound of the smaller member, and every
promotion consumes a record by regularity.
Source: `05-elimination.tex:636–673,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The composed member is measured, given the regularity, the active part and
the field bound of the smaller member, and the regularity, the control, the
exogenous anchors and the record error of its own layout. -/
theorem MeasuredMember.prepend_of_parts {X D₀ J I' V J₁ K E : Endpoint source}
    (R : Segment X J I') (B : Segment D₀ I' V)
    {iD : Fin (D₀.d+1)} {planD : List (PendingStep I'.m I'.k)} {e r' : ℕ}
    {out : Retention I' K} {sD : ℕ → ℕ} {u : StageWidth K} {M : ℕ}
    {C' : Segment D₀ K E} {L' : Layout C' e r'} {st : ℕ}
    (okD : L'.Regular) (keepsD : KeepsActive B planD out sD u C' st)
    (boundD : ∀ x ∈ E.field.core.realDomain, let r := u.current K (C'.atStart x)
      0 < r ∧ |(E.slots (C'.outputSlot iD okD.1.slots)).value x| ≤ r ^ M)
    (Pre : Segment X J₁ K) {p : Retention J J₁} {s : ℕ → ℕ} {w : StageWidth J₁}
    (clock : Pre.clock = R.clock ∘ s)
    (node : ∀ i, Pre.retention.node i = p.node (R.retention.node i))
    (free : ∀ i, Pre.retention.free i = p.free (R.retention.free i))
    (ordinary : ∀ i, Pre.retention.ordinary i = p.ordinary (R.retention.ordinary i))
    (slots : ∀ i, Pre.retention.slot i = p.slot (R.retention.slot i))
    (same : out.sameInsertion p)
    (names : ∀ j : Fin (J.d+1), (out.slot (Fin.castLE (Nat.succ_le_succ R.earlier.d_le) j)).val = (p.slot j).val)
    (expo : ∃ hm : K.m = J₁.m, ∀ i, u.exponent i = w.exponent (Fin.cast hm i))
    (width : EqOn (u.current K) (w.current J₁ ∘ Pre.atStart) K.field.core.realDomain)
    {i : Fin (X.d+1)} {r : ℕ} {refs : Fin r ↪ Fin (J.n+J.k)} {order accuracy : ℕ} {Dp : PrefixData J₁}
    (L : Layout (Pre.extend C'.suffix) e r) (ok : L.Regular)
    (records : ∀ j, L.records j = p.position (refs j))
    (exo : ∀ j, j ∈ range L.exogenous ↔ j ∉ range p.position)
    (output : (Pre.extend C'.suffix).outputSlot i ok.1.slots = C'.outputSlot iD okD.1.slots)
    (control : L.Controlled Dp (w.current J₁ ∘ J₁.anchors.point) order (some accuracy))
    (kept : L.ExogenousAnchorsKept)
    (error : ∃ v : ℕ → ℕ, (∀ᶠ a in atTop, V.index (v a) = E.index a) ∧
      L.RecordError ((w.current J₁ ∘ J₁.anchors.point) ∘ J₁.indexAt E (Pre.extend C'.suffix).earlier)
        (fun a j => J.inputAt V (R.extend B.suffix).earlier (V.anchors.point (v a)) (refs j)) accuracy) :
    MeasuredMember i (R.extend B.suffix)
      (planD.map (cast (congrArg₂ PendingStep R.sameFlag.symm R.sameFree.symm)))
      refs p s w M order accuracy Dp (Pre.extend C'.suffix) L (Pre.changes.length + st) := by
  refine ⟨ok, KeepsActive.prepend R B keepsD Pre clock node free ordinary slots same names expo width,
    L.consumes_of_regular ok, records, exo, ?_, control, kept, error⟩
  intro x hx
  rw [output]
  exact Segment.output_bound_prepend Pre C' width boundD x hx

/-- The composed member is measured, given the regularity, the control, the
exogenous anchors and the record error of its layout. -/
theorem MeasuredMember.prepend {X D₀ J I' V J₁ K E : Endpoint source}
    (R : Segment X J I') (B : Segment D₀ I' V)
    {iD : Fin (D₀.d+1)} {planD : List (PendingStep I'.m I'.k)} {e r' : ℕ} {refsD : Fin r' ↪ Fin (I'.n+I'.k)}
    {out : Retention I' K} {sD : ℕ → ℕ} {u : StageWidth K} {M orderD accuracyD : ℕ} {DD : PrefixData K}
    {C' : Segment D₀ K E} {L' : Layout C' e r'} {st : ℕ}
    (hD : MeasuredMember iD B planD refsD out sD u M orderD accuracyD DD C' L' st)
    (Pre : Segment X J₁ K) {p : Retention J J₁} {s : ℕ → ℕ} {w : StageWidth J₁}
    (clock : Pre.clock = R.clock ∘ s)
    (node : ∀ i, Pre.retention.node i = p.node (R.retention.node i))
    (free : ∀ i, Pre.retention.free i = p.free (R.retention.free i))
    (ordinary : ∀ i, Pre.retention.ordinary i = p.ordinary (R.retention.ordinary i))
    (slots : ∀ i, Pre.retention.slot i = p.slot (R.retention.slot i))
    (same : out.sameInsertion p)
    (names : ∀ j : Fin (J.d+1), (out.slot (Fin.castLE (Nat.succ_le_succ R.earlier.d_le) j)).val = (p.slot j).val)
    (expo : ∃ hm : K.m = J₁.m, ∀ i, u.exponent i = w.exponent (Fin.cast hm i))
    (width : EqOn (u.current K) (w.current J₁ ∘ Pre.atStart) K.field.core.realDomain)
    {i : Fin (X.d+1)} {r : ℕ} {refs : Fin r ↪ Fin (J.n+J.k)} {order accuracy : ℕ} {Dp : PrefixData J₁}
    (L : Layout (Pre.extend C'.suffix) e r) (ok : L.Regular)
    (records : ∀ j, L.records j = p.position (refs j))
    (exo : ∀ j, j ∈ range L.exogenous ↔ j ∉ range p.position)
    (output : ∀ okD : L'.Regular,
      (Pre.extend C'.suffix).outputSlot i ok.1.slots = C'.outputSlot iD okD.1.slots)
    (control : L.Controlled Dp (w.current J₁ ∘ J₁.anchors.point) order (some accuracy))
    (kept : L.ExogenousAnchorsKept)
    (error : ∃ v : ℕ → ℕ, (∀ᶠ a in atTop, V.index (v a) = E.index a) ∧
      L.RecordError ((w.current J₁ ∘ J₁.anchors.point) ∘ J₁.indexAt E (Pre.extend C'.suffix).earlier)
        (fun a j => J.inputAt V (R.extend B.suffix).earlier (V.anchors.point (v a)) (refs j)) accuracy) :
    MeasuredMember i (R.extend B.suffix)
      (planD.map (cast (congrArg₂ PendingStep R.sameFlag.symm R.sameFree.symm)))
      refs p s w M order accuracy Dp (Pre.extend C'.suffix) L (Pre.changes.length + st) := by
  obtain ⟨okD, keepsD, _, _, _, boundD, _, _, _⟩ := hD
  refine ⟨ok, KeepsActive.prepend R B keepsD Pre clock node free ordinary slots same names expo width,
    L.consumes_of_regular ok, records, exo, ?_, control, kept, error⟩
  intro x hx
  rw [output okD]
  exact Segment.output_bound_prepend Pre C' width boundD x hx

#print axioms MeasuredMember.prepend_of_parts
#print axioms MeasuredMember.prepend

end Hilbert16.CleanRoom

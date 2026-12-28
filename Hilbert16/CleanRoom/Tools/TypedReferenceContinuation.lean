import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEmbedding
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ReferenceContinuationFamily
import Hilbert16.CleanRoom.Tools.RegularContinuationReceipt
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The prescribed extension at the selected regular start

The retained insertion determines the signature, ordinary size,
base and scalar count of the actual earlier chart. The identical
primitive supplies the added rows along the retained history.
The two room estimates refer to the prescribed numerical floor.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:636–685`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open InductionCases

variable {T U₀ : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K : Endpoint source} {R : FloorPlan X}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Read the arbitrary-width continuation family on the actual
prescribed extension at its selected earlier chart. -/
theorem typed_reference_continuation (B : Segment X X W)
    {N₀ d₀ : ℕ} {c₀ : Space N₀}
    {Z₀ : Fin (d₀+1) → RealPacketField U₀ R.extension.signature N₀ c₀}
    {D₀ : PacketRegimeWitness (Z₀ 0).core} (H₀ : StageHistory source Z₀ D₀)
    {V₀ : Endpoint source} (oldFirst : X.first=V₀)
    (g : Retention V₀ H₀.endpoint) (s₀ : ℕ → ℕ)
    (size : N₀-V₀.n = R.extension.ordinaryCount-X.n) (prim : g.Primitive s₀)
    (node : HEq g.node R.extension.oldNode) (free : HEq g.free R.free)
    (rows : R.primitiveRows (Z₀ 0).core (size ▸ Nat.sub_le N₀ V₀.n))
    (t r v : ℕ → ℕ) (ht : StrictMono t) (hr : StrictMono r) (hv : StrictMono v)
    (clock : R.extension.subsequence ∘ r = B.index ∘ v)
    (small : ∀ a (j : Fin N₀), j ∉ range g.ordinary → ∀ l : Fin R.extension.ordinaryCount, j.val=l.val →
      H₀.endpoint.field.ordinaryInput (H₀.endpoint.anchors.point (t a)) j = R.extension.flag.ordinary a l)
    (large : ∀ a (j : Fin R.extension.freeCount), j ∉ range g.free →
      H₀.endpoint.field.freeInput (H₀.endpoint.anchors.point (t a)) j = R.extension.flag.sequence.scale a (R.extension.signature.freeNode j))
    (q : Retention X J) (first : J.first = H₀.endpoint) (ins : q.sameInsertion g)
    (chron : q.chronological (R.extension.subsequence ∘ r))
    (start : q.LiteralStart (R.extension.subsequence ∘ r)) (added : q.KeepsAddedAt H₀.endpoint (t ∘ r))
    (p : Retention W K) (s : ℕ → ℕ) (earlier : J.Earlier K)
    (aligned : J.path.length + W.path.length = K.path.length + X.path.length)
    (comp : p.chronological s) (insertion : p.sameInsertion q)
    (primitive : ∃ (q : Retention W.first K.first) (u : ℕ → ℕ), q.Primitive u ∧ p.sameInsertion q)
    (kept : J.AnchorsKept K earlier) (pw : ℕ) (hpw : 1 ≤ pw)
    (roomI : RoomIn J.anchors.point (R.value ∘ r) pw (frozenSlice q.free J.anchors.point) J.field.core.realDomain)
    (roomK : RoomIn K.anchors.point (R.value ∘ r ∘ J.indexAt K earlier) pw
      (frozenSlice p.free K.anchors.point) K.field.core.realDomain) :
    R.OnChart fun J p t w => ∃ (v : ℕ → ℕ), StrictMono v ∧ t = B.index ∘ v ∧
      ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
        (frozenSlice p.free J.anchors.point) J.field.core.realDomain ∧
        RegularContinuationReceipt B p (w.current J ∘ J.anchors.point) := by
  subst V₀
  have frame := J.first_frame
  rw [first] at frame
  rcases J with ⟨U,M,K₁,N,d,G,c,Y,D,H⟩
  change (⟨R.extension.scaleCount,R.extension.freeCount,R.extension.signature⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨M,K₁,G⟩ at frame
  cases frame
  have count : X.d = d := chron.count
  subst d
  have shape : N = R.extension.ordinaryCount := R.passive_limit q (ins.2.2.2.symm.trans size)
  subst N
  obtain ⟨ord,limit⟩ := R.same_ordinary H q chron.2.1
  subst c
  have addedRows := R.addedRowsKept H₀ g s₀ size prim rows H q (R.extension.subsequence ∘ r) (t ∘ r)
    first ins chron (ht.comp hr) added
  have qnode := eq_of_heq (ins.1.symm.trans node)
  have qfree := eq_of_heq (ins.2.1.symm.trans free)
  have small' : ∀ᶠ a in atTop, ∀ j, j ∉ range q.ordinary →
      D.point a (Fin.castAdd R.extension.freeCount j) = R.extension.flag.ordinary (r a) j := by
    apply Eventually.of_forall
    intro a j fresh
    have lt := (added_val chron.2.1 j).mp fresh
    have lt' : j.val < N₀-X.first.n := by rw [size]; exact lt
    let l : Fin N₀ := ⟨j.val,lt'.trans_le (Nat.sub_le _ _)⟩
    exact ((added a).2.1 j l rfl fresh).trans (small (r a) l ((added_val prim.2.2.1 l).mpr lt') j rfl)
  have large' : ∀ᶠ a in atTop, ∀ j, j ∉ range q.free →
      D.point a (Fin.natAdd R.extension.ordinaryCount j) = R.extension.flag.sequence.scale (r a) (R.extension.signature.freeNode j) := by
    apply Eventually.of_forall
    intro a j fresh
    refine ((added a).2.2 j j rfl fresh).trans (large (r a) j ?_)
    rwa [heq_range X.first_k ins.2.1]
  have primitiveRows : R.PrimitiveRowsAtStart H.endpoint := ⟨U₀,N₀,d₀,c₀,Z₀,D₀,H₀,first,size,rows⟩
  exact reference_continuation_family B hr v hv clock chron start qnode qfree ord addedRows primitiveRows small' large'
    p s earlier aligned comp insertion primitive kept pw hpw roomI roomK

#print axioms typed_reference_continuation

end Hilbert16.CleanRoom.FloorPlan

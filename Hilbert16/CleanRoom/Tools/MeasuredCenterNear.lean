import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.MeasuredMemberNear
import Hilbert16.CleanRoom.Tools.OutputNear
/-! # The measured center of a promotion lift

The member of a visible center at unbounded transverse ratio is the center of the
promotion lift: the center recipe on the realization, with the promoted width as
its one exogenous input (`05-elimination.tex:818–834`). The lift reads of its
center the hits, the moderation of the generators at the hits, the bounds of the
endpoint layout in the scale of the width with powers fixed before the record
accuracy, and the record accuracy against the records of the block at its completed hits; with the
active changes kept, the records and the exogenous input placed, and the output
bounded near the anchors. A measured member bounded near its anchors whose
records at its start anchors are those of the block at its completed hits is such
a center.
Source: `05-elimination.tex:636–673,818–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

variable {X I V J E : Endpoint source}

/-- The measured center of a promotion lift on a realization of the start of a
block: the member keeps the active changes of the block, consumes its records,
places its records and its exogenous input, bounds its output near the anchors,
hits, moderates its generators at the hits, and has the bounds of its layout in
the scale of the width with the given powers, and its record accuracy against
the records of the block at its completed hits along `hit`, at the given
accuracy.
Source: `05-elimination.tex:636–673,818–869,984–1015`. -/
def MeasuredCenterNear (i : Fin (X.d + 1)) (B : Segment X I V)
    (plan : List (PendingStep I.m I.k))
    (refs : Fin r ↪ Fin (I.n + I.k)) (p : Retention I J) (s hit : ℕ → ℕ)
    (w : StageWidth J) (M order accuracy : ℕ) (powers : Powers)
    (C : Segment X J E) (L : Layout C e r) : Prop :=
  let ρ := w.current J ∘ J.anchors.point
  ∃ ok : L.Regular,
    KeepsActive B plan p s w C ∧
    L.consumes ∧
    (∀ i, L.records i = p.position (refs i)) ∧
    (∀ j, j ∈ range L.exogenous ↔ j ∉ range p.position) ∧
    C.OutputNear (C.outputSlot i ok.1.slots) w M ∧
    C.Hits ∧ C.chargesAtHits ρ ∧
    L.Bounds (C.hitScale ρ) order powers (some accuracy) ∧
    L.ExogenousAnchorsKept ∧
    L.RecordError (C.hitScale ρ)
      (fun a j => I.inputAt V B.earlier (V.anchors.point (hit (J.indexAt E C.earlier a))) (refs j)) accuracy

/-- A measured member bounded near its anchors whose records at its start
anchors are those of the block at its completed hits is a measured center, with
the powers of its profile. -/
theorem MeasuredMemberNear.center {i : Fin (X.d+1)} {B : Segment X I V}
    {plan : List (PendingStep I.m I.k)} {refs : Fin r ↪ Fin (I.n+I.k)} {p : Retention I J} {s : ℕ → ℕ}
    {w : StageWidth J} {M order accuracy : ℕ} {D : PrefixData J} {C : Segment X J E} {L : Layout C e r}
    (h : MeasuredMemberNear i B plan refs p s w M order accuracy D C L)
    (positive : ∀ᶠ a in atTop, 0 ≤ C.hitScale (w.current J ∘ J.anchors.point) a) (hit : ℕ → ℕ)
    (completed : ∀ᶠ a in atTop, ∀ j, J.anchors.point (J.indexAt E C.earlier a) (L.records j) =
      I.inputAt V B.earlier (V.anchors.point (hit (J.indexAt E C.earlier a))) (refs j)) :
    MeasuredCenterNear i B plan refs p s hit w M order accuracy (D.powers D.shape.length) C L := by
  obtain ⟨ok,keeps,consume,records,extra,field,controlled,kept,⟨K,hK,error⟩⟩ := h
  refine ⟨ok,keeps,consume,records,extra,field,controlled.1,
    fun γ mem => controlled.2.1.moderate_at_hit positive γ mem,controlled.2.2.2.2,kept,K,hK,?_⟩
  filter_upwards [error, completed] with a ha hc
  have same : (fun j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) =
      (fun j => I.inputAt V B.earlier (V.anchors.point (hit (J.indexAt E C.earlier a))) (refs j)) :=
    funext hc
  rw [← same]
  exact ha

#print axioms MeasuredMemberNear.center

end Hilbert16.CleanRoom

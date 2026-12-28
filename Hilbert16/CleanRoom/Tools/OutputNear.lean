import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The output bound near the anchors

The distinguished output of a calculation is bounded by a power of its width
at the points with the free inputs of an anchor and ordinary inputs on a fixed
ball about the base. This is the form in which a Taylor reading uses it: at a
fixed-free continuation of a lift the free inputs are those of an anchor and the
ordinary inputs tend to the base. A bound on the whole domain gives it.
Source: `05-elimination.tex:283–293,439–493,818–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J D : Endpoint source}

/-- The output of the slot is bounded by the width to the power `e` at the points
with the free inputs of an anchor and ordinary inputs on a fixed ball about the
base, for all late anchors. -/
def Segment.OutputNear (C : Segment X J D) (slot : Fin (D.d+1)) (w : StageWidth J) (e : ℕ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ x ∈ D.field.core.realDomain,
    D.field.freeInput x = D.field.freeInput (D.anchors.point a) →
    D.field.ordinaryInput x ∈ ball D.b r →
    0 < w.current J (C.atStart x) ∧ |(D.slots slot).value x| ≤ (w.current J (C.atStart x)) ^ e

/-- A bound on the whole domain is a bound near the anchors. -/
theorem Segment.OutputNear.of_whole {C : Segment X J D} {slot : Fin (D.d+1)} {w : StageWidth J} {e : ℕ}
    (h : ∀ x ∈ D.field.core.realDomain,
      0 < w.current J (C.atStart x) ∧ |(D.slots slot).value x| ≤ (w.current J (C.atStart x)) ^ e) :
    C.OutputNear slot w e :=
  ⟨1, one_pos, Eventually.of_forall fun _ x hx _ _ => h x hx⟩

#print axioms Segment.OutputNear.of_whole

end Hilbert16.CleanRoom

import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.WidthScale
/-! # Exact anchors through a sequence of stored equations

Compose the anchor identities at the actual earlier positions.
The sign equation uses precisely the current width on those points.
Source: `05-elimination.tex:103–117,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y Z W : Endpoint source}

namespace Endpoint

/-- An exact anchor identity composes along two actual earlier positions. -/
theorem exact_anchors_trans (h : X.Earlier Y) (g : Y.Earlier Z)
    (first : ∀ a, X.inputAt Y h (Y.anchors.point a) = X.anchors.point (X.indexAt Y h a))
    (second : ∀ a, Y.inputAt Z g (Z.anchors.point a) = Y.anchors.point (Y.indexAt Z g a)) :
    ∀ a, X.inputAt Z (h.trans g) (Z.anchors.point a) = X.anchors.point (X.indexAt Z (h.trans g) a) := by
  intro a
  rw [Endpoint.inputAt_trans h g,Endpoint.indexAt_trans h g,Function.comp_apply,Function.comp_apply,second a,first]

end Endpoint

namespace Segment

/-- The input and index of a plain exact segment are precisely the
readings of its earlier endpoint. -/
theorem Plain.exact_of_hits {C : Segment X X Y} (plain : C.Plain) (hits : C.Hits) :
    ∀ a, X.inputAt Y C.earlier (Y.anchors.point a) = X.anchors.point (X.indexAt Y C.earlier a) := by
  intro a
  exact (congrFun plain.input (Y.anchors.point a)).symm.trans
    ((hits.exact_hit a).trans (congrArg X.anchors.point (congrFun plain.index a)))

/-- The three exact identities pay the full hit condition of the
plain segment without changing any of its stored operations. -/
theorem Plain.hits_three {C : Segment X X W} (plain : C.Plain)
    (h₁ : X.Earlier Y) (h₂ : Y.Earlier Z) (h₃ : Z.Earlier W)
    (first : ∀ a, X.inputAt Y h₁ (Y.anchors.point a) = X.anchors.point (X.indexAt Y h₁ a))
    (second : ∀ a, Y.inputAt Z h₂ (Z.anchors.point a) = Y.anchors.point (Y.indexAt Z h₂ a))
    (third : ∀ a, Z.inputAt W h₃ (W.anchors.point a) = Z.anchors.point (Z.indexAt W h₃ a)) : C.Hits := by
  apply plain.hits
  intro a
  rw [plain.input,plain.index]
  exact Endpoint.exact_anchors_trans (h₁.trans h₂) h₃
    (Endpoint.exact_anchors_trans h₁ h₂ first second) third a

end Segment

namespace StageHistory

variable {Tag : Type} {M K N d : ℕ} {G : FlagSignature M K} {c : Space N}
  {A₀ : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (A₀ 0).core}

/-- The current width is the formula value in its actual history. -/
theorem signed_width_cancels (H : StageHistory source A₀ B) (w : StageWidth H.endpoint)
    (x : Space (N+K)) (sign : Bool) :
    H.value w.formula x * lateralSign sign + (-1) * (lateralSign sign * w.current H.endpoint x) = 0 := by
  change H.value w.formula x * lateralSign sign + (-1) * (lateralSign sign * H.value w.formula x) = 0
  ring

end StageHistory

#print axioms Endpoint.exact_anchors_trans
#print axioms Segment.Plain.hits_three
#print axioms StageHistory.signed_width_cancels

end Hilbert16.CleanRoom

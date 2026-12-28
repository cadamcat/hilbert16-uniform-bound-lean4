import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.SingleThicknessActiveRoom
import Hilbert16.CleanRoom.Tools.SingleThicknessCharges
import Hilbert16.CleanRoom.Tools.SingleThicknessInputMap
/-! # Concatenating the unchanged stages of the thickness calculation

The active part, the common width-reading stages and the thickness
have one chronological initial retention and one final reference
clock. Regrouping the actual lists leaves these data unchanged.
Source: `05-elimination.tex:636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Change

variable {m k M K M' K' : ℕ}

theorem cast_comp (a : m = M) (b : k = K) (c : M = M') (d : K = K') (x : Change m k) :
    Change.cast c d (Change.cast a b x) = Change.cast (a.trans c) (b.trans d) x := by
  subst M K M' K'
  rfl

end Change

namespace Segment

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J U E Z : Endpoint source}

/-- The order of grouping adjacent extensions does not change the
actual chronological list. -/
theorem extend_assoc (C : Segment X J U) (S : Segment U U E) (R : Segment E E Z) :
    (C.extend S).extend R = C.extend (S.extend R) := by
  cases C
  cases S
  cases R
  simp only [Segment.extend,List.map_append,List.append_assoc,List.map_map]
  congr 2
  apply congrArg (_ ++ ·)
  apply congrArg (fun f => List.map f _)
  funext x
  exact (Change.cast_comp _ _ _ _ x).symm

/-- The final hit clock is the composed chronological index. -/
theorem extend_hitScale (C : Segment X J U) (S : Segment U U E) (ρ : ℕ → ℝ) :
    (C.extend S).hitScale ρ = C.hitScale ρ ∘ U.indexAt E S.earlier := by
  unfold Segment.hitScale
  rw [show (C.extend S).earlier = C.earlier.trans S.earlier from rfl,Endpoint.indexAt_trans]
  rfl

end Segment

#print axioms Change.cast_comp
#print axioms Segment.extend_assoc
#print axioms Segment.extend_hitScale

end Hilbert16.CleanRoom

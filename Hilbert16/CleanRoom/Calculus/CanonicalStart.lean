import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.MemberFrame
/-! # The start from the canonical list of a presentation

The start of the calculation is built by the calculus (`04-calculus.tex:1107–1144`; `11-counting.tex:838–894`): over the
frame of a field on the root chart, a list with the law of a list extends to the canonical list of a presentation
(`CanonicalList.extend`), and its member which realizes the presentation is the new scalar. Its real room is the room of
the frame, so it is a restriction of the frame (`FrameAtom.frameRestriction`): it keeps the root frame and a regime of
the frame. The list passes to the frame of the new scalar (`ListedLaw.toMember`), and its selection of the new scalar
has the law of a list (`CanonicalList.start`). The new scalar has the value of the presentation, so of the given field,
on its real room, which lies in the room of the given field.

The primitive packets, the analytic functions of the ordinary coordinates and the joint law of a list read by the
polynomial rule enter as named premises (`CanonicalList.PrimitiveLeaf`, `CanonicalList.AnalyticLeaf`,
`CanonicalList.JointOfListed`).
Source: `04-calculus.tex:95–109,185–241,245–354,1107–1144`; `11-counting.tex:838–894`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.Joint Hilbert16.CleanRoom.JointGrowth

variable {Tag Tag₀ : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The members of a list with the law of a list lie in the real room of the frame. -/
theorem JointGrowth.ListedLaw.member_inside {t : ℕ} {K : PacketCore Tag F n b} {Y : Fin t → FrameAtom K}
    (h : ListedLaw K Y) (e : Fin t) : (Y e).core.realDomain ⊆ K.realDomain := by
  obtain ⟨V, near, order, law, -⟩ := h
  exact law.inside e

/-- A member on the whole real room of its frame is a restriction of the frame. -/
theorem _root_.Hilbert16.Blueprint.FrameAtom.frameRestriction {K : PacketCore Tag F n b} (Z : FrameAtom K)
    (inside : Z.core.realDomain ⊆ K.realDomain) (room : K.realDomain ⊆ Z.core.realDomain) :
    PacketRestriction K Z.core :=
  ⟨Z.backgroundAtlas_frame, Z.background_frame, Z.logarithm_frame, Z.realLift_frame, inside,
    fun R => ⟨R, R.refines_refl, fun T => Eventually.of_forall fun q => room (T.point_admissible q)⟩⟩

namespace CanonicalList

variable {C : RealFlagCoordinates F n b} {PK : RealPacketField Tag F n b}

end CanonicalList

end Hilbert16.CleanRoom

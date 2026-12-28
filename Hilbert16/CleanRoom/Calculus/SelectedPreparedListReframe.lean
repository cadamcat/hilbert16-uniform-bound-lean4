import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordListReframe
import Hilbert16.CleanRoom.Calculus.SelectedDerivativeChain
import Hilbert16.CleanRoom.Calculus.SelectedDerivativeWord
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Prepared lists on the chart of a selected derivative word -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.EliminationCharts

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {L : Fin v → FrameAtom C} {growth : Fin v → PacketRequest m n k b → ℝ}
  {hm : 0 < m} {D : PacketData C}

namespace ReserveDraft

/-- A restricted chart with the same free domain uses the same prepared
list answers, their cut and their admission reserve.
Source: `03-separation.tex:91–112`; `04-calculus.tex:42–77,223–241`. -/
def PreparedListAnswers.onRestrictedBase (S : PreparedListAnswers V L growth)
    (cut : PacketRestriction C K) (free : K.freeDomain = C.freeDomain) :
    PreparedListAnswers (V.restrict cut) (fun e => (L e).onRestrictedBase cut free) growth where
  Answer := S.Answer
  working := S.working
  On := S.On
  on_subset := S.on_subset
  cuts := S.cuts
  cuts_canonical := S.cuts_canonical
  ordinary := S.ordinary
  fits := S.fits
  initial := S.initial
  later := S.later
  later_bounded := S.later_bounded
  good := S.good
  reserve := S.reserve
  reserve_nonnegative := S.reserve_nonnegative
  reply a u index on ι reference angular carried seed lifts δ hδ := by
    obtain ⟨J, reads⟩ := S.reply a index on ι reference angular carried seed lifts δ hδ
    exact ⟨J.onRestrictedBase cut free, reads⟩

#print axioms PreparedListAnswers.onRestrictedBase

end ReserveDraft

namespace SelectedDerivativeWord

/-- Each selected derivative packet restricts the preceding packet, so
the selected word restricts the initial packet. -/
def restriction : {w : List (ComplexDerivativeSlot (n + k))} → {Q : PacketCore Tag F n b} →
    {A : PacketData Q} → SelectedDerivativeWord hm D w Q A → PacketRestriction C Q
  | _, _, _, .nil => PacketRestriction.refl C
  | _, _, _, .cons previous slot _ =>
    packetRestriction_comp (restriction previous) (retainedKept hm _ _ slot).restriction

theorem freeDomain {w : List (ComplexDerivativeSlot (n + k))} {A : PacketData K}
    (word : SelectedDerivativeWord hm D w K A) : K.freeDomain = C.freeDomain := by
  induction word with
  | nil => rfl
  | @cons _ Q B _ slot _ ih => exact (retainedKept hm Q B slot).free_domain.trans ih

#print axioms restriction
#print axioms freeDomain

end SelectedDerivativeWord

/-- The selected word is served on the restriction of the original
chart. Its paths, marks and ordinary room service are those of this
chart. Source: `04-calculus.tex:46–77,223–241,356–402`. -/
def SelectedDerivativePackets.chart (P : SelectedDerivativePackets hm D) (V : ServedChart C)
    (w : List (ComplexDerivativeSlot (n + k))) : ServedChart (P.packet w) :=
  V.restrict (P.word w).restriction

theorem SelectedDerivativePackets.roomService (P : SelectedDerivativePackets hm D) (w : List (ComplexDerivativeSlot (n + k)))
    (service : RoomService V near) : RoomService (P.chart V w) near :=
  ⟨service.neighbourhood, service.slow, service.rooms⟩

/-- Keep the same answered occurrences, cuts and reserves on the
restricted chart of the selected word. -/
def SelectedDerivativePackets.reframePreparedList (P : SelectedDerivativePackets hm D)
    (w : List (ComplexDerivativeSlot (n + k))) (S : ReserveDraft.PreparedListAnswers V L growth) :
    ReserveDraft.PreparedListAnswers (P.chart V w)
      (fun e => (L e).onRestrictedBase (P.word w).restriction (P.word w).freeDomain) growth :=
  S.onRestrictedBase (P.word w).restriction (P.word w).freeDomain

#print axioms SelectedDerivativePackets.chart
#print axioms SelectedDerivativePackets.roomService
#print axioms SelectedDerivativePackets.reframePreparedList

end Hilbert16.CleanRoom.JointGrowth

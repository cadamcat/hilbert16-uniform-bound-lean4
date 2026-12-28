import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedStoreAdjust
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.QuietStoreFreeComparison
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StoredSelectedComparison
/-! # Closed starts of the stored replay and their composite

Two closed starts of one strength compose, and the tests of each part hold
together along the regimes of the composite. A replay which is a weak closed
start in pairing form stays one when the width is stored on its new chart and
its anchors are selected.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,295–332,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Two closed starts of one strength in succession: the composite is closed,
and tests along the regimes of each part hold together along the regimes of
the composite. -/
theorem closed_composite (solved : SolvedRoomCofinal source) {E D J : Endpoint source}
    (g : Retention E D) (q : Retention D J) (s t : ℕ → ℕ) {strict : Bool}
    (hg : g.Closed s strict) (hq : q.Closed t strict) :
    (g.compose q).Closed (s ∘ t) strict ∧
      ∀ (test₁ : Space (D.n+D.k) → Prop) (test₂ : Space (J.n+J.k) → Prop),
        g.AlongFree test₁ → q.AlongFree test₂ →
          (g.compose q).AlongFree fun z => test₂ z ∧ test₁ (q.project z) := by
  refine ⟨Closed.compose_closed solved hg hq, fun test₁ test₂ first second => ?_⟩
  have hh : q.MatchesAlongFree := by
    cases hq with
    | unchanged _ => exact identity_matchesAlongFree _
    | stage here _ => exact here.2.2.1
  exact first.compose second hh ((Closed.admitsAll solved _ le_rfl hq).admitsThrough g)

set_option backward.isDefEq.respectTransparency false in
/-- A replay which is a weak closed start in pairing form, with its width
stored on the new chart and its anchors selected, is a weak closed start. -/
theorem ClosedThrough.storeSelect [flag : Retention.StoreFlag] {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
    (h : p.ClosedThrough sub false) (chron : p.Chronological sub) (room : p.MatchesAlongFree)
    (late : ¬ ∀ i ∈ E.instructions, i.Front ∨ i = .adjust)
    (f : PacketFormula (D.d+1) D.n D.m D.k) (adm : Stage.wellFormed D.slots D.anchors f)
    (ok : (D.history.packet f).isSome) (pos : ((D.history.packet f).get ok).Positive)
    (can : Stage.canStore D.slots D.anchors f ok) {t : ℕ → ℕ} (ht : StrictMono t) :
    ((p.storeRight f adm ok pos can).selectRight ht).Closed ((sub ∘ storeClock f ok can) ∘ t) false :=
  ((h.storeRight late f adm ok pos can).selectRight ht
    ((p.storeRight f adm ok pos can).selectRight_chronological ht
      (p.storeRight_chronological f adm ok pos can chron)).1
    chron.2.1 (room.storeRight f adm ok pos can)).1

#print axioms closed_composite
#print axioms ClosedThrough.storeSelect

end Hilbert16.CleanRoom.Retention

import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.EmbeddedQuietSelection
import Hilbert16.CleanRoom.Tools.RestrictionMatchesFree
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RoomHistory
/-! # Charts which replay a given calculation

A chart replays an earlier one when every old operation occurs again
in its order, possibly with further stores, selections and product
restrictions, and when all inputs, scales and scalars agree along
every regime of the retained free inputs. It is admitted when its
further stores are stores of widths and its explicit cuts keep the
retained free inputs in the old free room. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:233–239,254–262,598–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I J : Endpoint source}

/-- The chart `J` replays the calculation of `X`, with its anchors at the
anchors of `X` read on the clock `s`. Its further operations are stores
with new names, selections and product cuts. -/
structure Retention.Replays (p : Retention X J) (s : ℕ → ℕ) : Prop where
  passive : p.Passive
  stage : p.SameStage s
  room : p.MatchesAlongFree
  background : p.BackgroundSeries
  steps : p.EmbeddedFreeSteps s
  hits : ∀ a, p.project (J.anchors.point a) = X.anchors.point (s a)
  primitive : ∃ (g : Retention X.first J.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g

/-- A store of a width: of the unit or of the whole width of a regular
width with a moderate unit on the chart before the store.
Source: `05-elimination.tex:598–600`. -/
def Position.StoresWidth {N : ℕ} (c : Position source N) : Prop :=
  ∃ v : StageWidth c.before, v.Regular c.before ∧ v.moderateUnit c.before ∧
    (c.instruction = .absorb v.unit ∨ c.instruction = .absorb v.formula)

/-- Every store of a name which is not the position of an old name
stores a width. Source: `05-elimination.tex:236–239,598–605`. -/
def Retention.ExtraStoresWidths (p : Retention X J) : Prop :=
  ∀ c ∈ J.path, ∀ {d n m k : ℕ} (f : PacketFormula d n m k),
    c.instruction = .absorb f → d ∉ range (fun j => (p.slot j).val) → c.StoresWidth

/-- The first chart contains the unit slice about the free inputs of its
anchors, with the original free inputs fixed: it is a refined start
(`Refinement.slice`). Source: `04-calculus.tex:1121–1125`. -/
def Endpoint.FirstSlice (J : Endpoint source) : Prop :=
  ∀ᶠ a in atTop, ∀ x : Space J.first.k,
    dist x (J.first.field.freeInput (J.first.anchors.point a)) < 1 →
    (∀ i, x (J.first.oldFree i) = J.first.field.freeInput (J.first.anchors.point a) (J.first.oldFree i)) →
    x ∈ J.first.field.core.freeDomain

/-- The unit slice is a property of the first chart only. -/
theorem Endpoint.FirstSlice.of_first_eq {D E : Endpoint source} (h : D.FirstSlice) (e : D.first = E.first) :
    E.FirstSlice := by
  unfold Endpoint.FirstSlice at *
  have move : ∀ U V : Endpoint source, U = V →
      (∀ᶠ a in atTop, ∀ x : Space U.k,
        dist x (U.field.freeInput (U.anchors.point a)) < 1 →
        (∀ i, x (U.oldFree i) = U.field.freeInput (U.anchors.point a) (U.oldFree i)) →
        x ∈ U.field.core.freeDomain) →
      ∀ᶠ a in atTop, ∀ x : Space V.k,
        dist x (V.field.freeInput (V.anchors.point a)) < 1 →
        (∀ i, x (V.oldFree i) = V.field.freeInput (V.anchors.point a) (V.oldFree i)) →
        x ∈ V.field.core.freeDomain := by
    rintro U V rfl hU
    exact hU
  exact move _ _ e h

/-- A realization chart: it replays the calculation of `X`, its only
further stores are stores of widths, and every explicit cut of its
history admits each free point whose retained free inputs lie in the
free room of `X`: the cuts restrict the added inputs only, and the
active free inputs are preserved. Its first chart is a refined start
(`Endpoint.FirstSlice`). These are the conditions under which a completed
correction of the calculation is replayed on the chart: the corrected
points stay in its real domain (`Retention.corrected_room_of_initial_free`).
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:598–605,654–656`. -/
structure Retention.Admitted (p : Retention X J) (s : ℕ → ℕ) : Prop extends p.Replays s where
  widths : p.ExtraStoresWidths
  cuts : J.history.chain.cutsAdmit (fun x : Space J.k => x ∘ p.free ∈ X.field.core.freeDomain)
  slice : J.FirstSlice

namespace Retention.Replays

variable {p : Retention X J} {s : ℕ → ℕ}

theorem strict (h : p.Replays s) : StrictMono s := h.stage.1

theorem chronological (h : p.Replays s) : p.Chronological s :=
  ⟨h.stage,h.passive,Or.inr (h.steps.at_anchors h.stage)⟩

theorem starts (h : p.Replays s) : p.Starts s :=
  h.steps.starts h.stage h.passive h.primitive

end Retention.Replays

namespace Retention.Admitted

variable {p : Retention X J} {s : ℕ → ℕ}

theorem strict (h : p.Admitted s) : StrictMono s := h.toReplays.strict

theorem chronological (h : p.Admitted s) : p.Chronological s := h.toReplays.chronological

theorem starts (h : p.Admitted s) : p.Starts s := h.toReplays.starts

end Retention.Admitted

#print axioms Retention.Admitted.starts

end Hilbert16.CleanRoom

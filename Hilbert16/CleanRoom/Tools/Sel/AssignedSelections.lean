import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AssignedSelections
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedCommute
import Hilbert16.CleanRoom.Tools.Sel.ComparisonCut
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.ComparisonSamples
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The assigned values through selections and cuts, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:43–58,233–245,264–281,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order budget pw depth B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {time slot : ℕ → ℕ}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Z Z' : Fin (d + 1) → RealPacketField Tag G N c}
  {A₀ : PacketRegimeWitness (Z 0).core} {A' : PacketRegimeWitness (Z' 0).core}
  {proj : CommonInputs J I 1}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem assignedAtSel.unchanged (calculus : Packages.FormulaPacketClosure source)
    (H : StageHistory source Z A₀) (H' : StageHistory source Z' A')
    {old : J.Earlier H.endpoint} (step : H.endpoint.Earlier H'.endpoint)
    {after : H'.endpoint.Earlier D} {p : CommonInputs H.endpoint E R.mode.fresh}
    (prev : R.assignedAtSel fr V.earlier V.sameFree old (step.trans after) p proj time slot pw B budget depth)
    (read : H.endpoint.inputAt H'.endpoint step = id)
    (row : R.comparedSel fr V (old.trans step) after ⟨p.ordinary, p.count, p.base, p.free⟩ proj time
      R.ambientReferenceTransverse pw budget (Fin.elim0 : Fin 0 → Space M)) :
    R.assignedAtSel fr V.earlier V.sameFree (old.trans step) after
      ⟨p.ordinary, p.count, p.base, p.free⟩ proj time slot pw B budget depth := by
  let h : E.Earlier E := Or.inl rfl
  refine assignedAtSel.commute (after := after) calculus step h prev rfl rfl ?_ ?_ ?_ prev.equation row.interior
  · intro i
    rw [Endpoint.inputAt_refl h, Endpoint.indexAt_refl h]
    rfl
  · exact Eventually.of_forall fun i => by rw [Endpoint.inputAt_refl h, Endpoint.indexAt_refl h]; rfl
  · intro z
    rw [Endpoint.inputAt_refl h, read]
    rfl

variable (calculus : Packages.FormulaPacketClosure source)
  (retain : V.retention = R.retention) (clock : V.clock = R.clock)
  (H : StageHistory source Z A₀) {old : J.Earlier H.endpoint}
  {p : CommonInputs H.endpoint E R.mode.fresh}

include calculus retain clock

theorem assignedAtSel.subsequence (s : ℕ → ℕ) (hs : StrictMono s)
    {after : (H.subsequence s hs).endpoint.Earlier D}
    (prev : R.assignedAtSel fr V.earlier V.sameFree old ((H.subsequence_earlier s hs).trans after)
      p proj time slot pw B budget depth) :
    R.assignedAtSel fr V.earlier V.sameFree (old.trans (H.subsequence_earlier s hs)) after
      ⟨p.ordinary, p.count, p.base, p.free⟩ proj time slot pw B budget depth :=
  assignedAtSel.unchanged calculus H (H.subsequence s hs) (H.subsequence_earlier s hs) prev
    (H.subsequence_inputAt s hs (H.subsequence_earlier s hs))
    (comparedSel.subsequence H s hs (prev.row.boundary retain clock))

theorem assignedAtSel.adjust
    (offset : ℕ → Space (N + K)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd N (H.oldFree i)) = 0)
    (ok : RegimeAt (Z 0).core (fun a => A₀.point a + offset a))
    {after : (H.adjust offset small fixed ok).endpoint.Earlier D}
    (prev : R.assignedAtSel fr V.earlier V.sameFree old ((H.adjust_earlier offset small fixed ok).trans after)
      p proj time slot pw B budget depth) :
    R.assignedAtSel fr V.earlier V.sameFree (old.trans (H.adjust_earlier offset small fixed ok)) after
      ⟨p.ordinary, p.count, p.base, p.free⟩ proj time slot pw B budget depth := by
  let G := H.adjust offset small fixed ok
  have last := (Endpoint.at_last_step (D := H.endpoint) (E := G.endpoint)
    (i := .adjust) (f := id) (s := id) rfl).choose_spec
  exact assignedAtSel.unchanged calculus H G (H.adjust_earlier offset small fixed ok) prev last.1
    (comparedSel.adjust H offset small fixed ok (prev.row.boundary retain clock))

theorem assignedAtSel.narrow (U : Set (Space N)) (W : Set (Space K)) (cut : Stage.cuttable Z U W)
    (points : ∀ a, A₀.point a ∈ productSet U W)
    {after : (H.narrow U W cut points).endpoint.Earlier D}
    (prev : R.assignedAtSel fr V.earlier V.sameFree old ((H.narrow_earlier U W cut points).trans after)
      p proj time slot pw B budget depth)
    {powers : Powers} (moderate : R.Moderate powers order) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (large : powers.availableSource ≤ pw) :
    R.assignedAtSel fr V.earlier V.sameFree (old.trans (H.narrow_earlier U W cut points)) after
      ⟨p.ordinary, p.count, p.base, p.free⟩ proj time slot pw B budget depth := by
  let G := H.narrow U W cut points
  have last := (Endpoint.at_last_step (D := H.endpoint) (E := G.endpoint)
    (i := .narrow U W) (f := id) (s := id) rfl).choose_spec
  have same : R.ambientReferenceTransverse ∘ R.referenceIndex = R.referenceTransverse :=
    funext R.ambientReferenceTransverse_at
  refine assignedAtSel.unchanged (V := V) calculus H G (H.narrow_earlier U W cut points) prev last.1 ?_
  refine comparedSel.narrow H U W cut points
    (prev.row.boundary retain clock) moderate.1.1 ?_ ?_ large
  · rw [same]
    exact LowerRoomAcross.room (R := R) (fr := fr)
  · simpa only [R.ambientReferenceTransverse_at] using (R.reference_scale calculus).1

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.unchanged
#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.subsequence
#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.adjust
#print axioms Hilbert16.CleanRoom.LiftRequest.assignedAtSel.narrow

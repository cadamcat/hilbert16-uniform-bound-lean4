import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonCut
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.ReplayTrackSteps
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.ComparisonSamples
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The common comparison at a center domain restriction, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,254–269,425–435,495–506`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order budget pw cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ} {time : ℕ → ℕ}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Z : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Z 0).core} {powers : Powers} {accuracy : Option ℕ}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space M}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem comparedSel.narrow (H : StageHistory source Z B) {old : J.Earlier H.endpoint}
    (U : Set (Space N)) (W : Set (Space K)) (cut : Stage.cuttable Z U W)
    (points : ∀ a, B.point a ∈ productSet U W)
    {after : (H.narrow U W cut points).endpoint.Earlier D}
    {p : CommonInputs H.endpoint E R.mode.fresh}
    (prev : R.comparedSel fr V old ((H.narrow_earlier U W cut points).trans after)
      p proj time ρ pw budget γ)
    (hits : C.Hits)
    (room : L.RoomAcross (fun j => Fin.cast R.center.2.1 (fr j)) (ρ ∘ R.referenceIndex) powers.availableSource)
    (unit : ∀ᶠ i in atTop, 0 < ρ (R.referenceIndex i) ∧ ρ (R.referenceIndex i) ≤ 1)
    (large : powers.availableSource ≤ pw) :
    R.comparedSel fr V (old.trans (H.narrow_earlier U W cut points)) after
      ⟨p.ordinary, p.count, p.base, p.free⟩ proj time ρ pw budget γ := by
  let G := H.narrow U W cut points
  have step := H.narrow_earlier U W cut points
  have last := (Endpoint.at_last_step (D := H.endpoint) (E := G.endpoint)
    (i := .narrow U W) (f := id) (s := id) rfl).choose_spec
  refine comparedSel.of_same_inputs H G step prev last.1 ?_
  obtain ⟨retain, _, strict, clock, _, _, aligned, _, positive, slots, _⟩ := prev
  rw [Endpoint.indexAt_trans step after, last.2, Function.id_comp] at slots
  rw [Endpoint.inputAt_trans step after, last.1] at aligned
  let q : CommonInputs G.endpoint E R.mode.fresh := ⟨p.ordinary, p.count, p.base, p.free⟩
  have room := projected_room_across hits room unit large retain strict.tendsto_atTop clock q after aligned
  exact slots.narrow U W cut points room positive

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.narrow

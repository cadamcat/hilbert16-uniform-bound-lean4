import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonSamples
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.ReplayTrackSteps
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackingChange
/-! # Changes of the selected center sequence, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:43–48,254–269,319–332,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r budget pw cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ} {time : ℕ → ℕ}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Z Z' : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Z 0).core} {B' : PacketRegimeWitness (Z' 0).core}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space M}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem comparedSel.of_same_inputs (H : StageHistory source Z B) (H' : StageHistory source Z' B')
    {old : J.Earlier H.endpoint} (step : H.endpoint.Earlier H'.endpoint)
    {after : H'.endpoint.Earlier D} {p : CommonInputs H.endpoint E R.mode.fresh}
    (prev : R.comparedSel fr V old (step.trans after) p proj time ρ pw budget γ)
    (read : H.endpoint.inputAt H'.endpoint step = id)
    (slots : SlotsTrack Z' B' E.slots E.anchors p.ordinary (Fin.cast p.free.symm) (fun j => V.oldFree (fr j))
      (V.hitScale ρ) (H'.endpoint.indexAt D after ∘ time) pw budget γ) :
    R.comparedSel fr V (old.trans step) after ⟨p.ordinary, p.count, p.base, p.free⟩ proj time ρ pw budget γ := by
  obtain ⟨retain, clock, strict, idx, hp, lower, aligned, lim, unit, _, inputs⟩ := prev
  refine ⟨retain, clock, strict, idx, hp, lower, ?_, lim, unit, slots, ?_⟩
  · rw [Endpoint.inputAt_trans step after, read] at aligned
    exact aligned
  · unfold InputsNear
    rw [Endpoint.inputAt_trans old step, read]
    exact inputs

theorem comparedSel.subsequence (H : StageHistory source Z B) {old : J.Earlier H.endpoint}
    (s : ℕ → ℕ) (hs : StrictMono s) {after : (H.subsequence s hs).endpoint.Earlier D}
    {p : CommonInputs H.endpoint E R.mode.fresh}
    (prev : R.comparedSel fr V old ((H.subsequence_earlier s hs).trans after) p proj time ρ pw budget γ) :
    R.comparedSel fr V (old.trans (H.subsequence_earlier s hs)) after
      ⟨p.ordinary, p.count, p.base, p.free⟩ proj time ρ pw budget γ := by
  have step := H.subsequence_earlier s hs
  refine comparedSel.of_same_inputs H (H.subsequence s hs) step prev
    (H.subsequence_inputAt s hs step) ?_
  obtain ⟨_, _, strict, _, _, _, _, _, _, slots, _⟩ := prev
  have tend := (Endpoint.indexAt_strictMono after).tendsto_atTop.comp strict.tendsto_atTop
  refine slots.subsequence s hs tend ?_
  rw [Endpoint.indexAt_trans step after, H.subsequence_indexAt s hs step]
  exact Eventually.of_forall fun _ => rfl

theorem comparedSel.adjust (H : StageHistory source Z B) {old : J.Earlier H.endpoint}
    (offset : ℕ → Space (N + K)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd N (H.oldFree i)) = 0)
    (ok : RegimeAt (Z 0).core (fun a => B.point a + offset a))
    {after : (H.adjust offset small fixed ok).endpoint.Earlier D}
    {p : CommonInputs H.endpoint E R.mode.fresh}
    (prev : R.comparedSel fr V old ((H.adjust_earlier offset small fixed ok).trans after)
      p proj time ρ pw budget γ) :
    R.comparedSel fr V (old.trans (H.adjust_earlier offset small fixed ok)) after
      ⟨p.ordinary, p.count, p.base, p.free⟩ proj time ρ pw budget γ := by
  let G := H.adjust offset small fixed ok
  have step := H.adjust_earlier offset small fixed ok
  have last := (Endpoint.at_last_step (D := H.endpoint) (E := G.endpoint)
    (i := .adjust) (f := id) (s := id) rfl).choose_spec
  refine comparedSel.of_same_inputs H G step prev last.1 ?_
  obtain ⟨_, _, _, _, _, _, _, _, _, slots, _⟩ := prev
  rw [Endpoint.indexAt_trans step after, last.2, Function.id_comp] at slots
  refine SlotsTrack.adjust (BU' := ok.choose) slots ?_
  change Tendsto (fun i => ok.choose.point i - B.point i) atTop (𝓝 0)
  simpa only [ok.choose_spec, add_sub_cancel_left] using small

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.of_same_inputs
#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.subsequence
#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.adjust

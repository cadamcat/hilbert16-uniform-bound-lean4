import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.LiftOpeningTracking
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
/-! # The estimates at a pair of chronological positions, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,254–269,319–332,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy budget pw cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ} {time : ℕ → ℕ}
  {old : J.Earlier U} {after : U.Earlier D}
  {p : CommonInputs U E R.mode.fresh} {proj : CommonInputs J I 1}
  {γ : Fin cnt → Space U.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

def comparedSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (V : Segment X I E)
    (old : J.Earlier U) (after : U.Earlier D)
    (p : CommonInputs U E R.mode.fresh) (proj : CommonInputs J I 1)
    (time : ℕ → ℕ) (ρ : ℕ → ℝ) (pw budget : ℕ) (γ : Fin cnt → Space U.m) : Prop :=
  V.retention = R.retention ∧ V.clock = R.clock ∧
  StrictMono time ∧ (∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i)) ∧
  p.retains ∧ (∀ i, (proj.ordinary i).val = i.val) ∧
  (∀ᶠ i in atTop, p.project (E.anchors.point i) = U.inputAt D after (D.anchors.point (time i))) ∧
  Tendsto (V.hitScale ρ) atTop (𝓝 0) ∧
  (∀ᶠ i in atTop, 0 < V.hitScale ρ i ∧ V.hitScale ρ i ≤ 1) ∧
  SlotsTrack U.slots U.anchors E.slots E.anchors p.ordinary (Fin.cast p.free.symm) (fun j => V.oldFree (fr j))
    (V.hitScale ρ) (U.indexAt D after ∘ time) pw budget γ ∧
  InputsNear old V.earlier p proj (fun j => V.oldFree (fr j)) ρ pw budget

theorem comparedSel.inputs (h : R.comparedSel fr V old after p proj time ρ pw budget γ)
    (le : order + accuracy ≤ budget) : R.inputsAtAnchorSel fr V U E ρ pw order accuracy := by
  obtain ⟨_, _, _, _, keep, lower, _, _, unit, slots, inputs⟩ := h
  obtain ⟨_, _, _, room, center, _⟩ := slots
  refine InputsNear.inputsAtAnchor_sel V keep lower V.sameFree inputs ⟨room, ?_⟩
    (unit.mono fun _ h => h.1.le) le
  rw [show p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) from funext p.project_eq_select]
  exact center

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.inputs

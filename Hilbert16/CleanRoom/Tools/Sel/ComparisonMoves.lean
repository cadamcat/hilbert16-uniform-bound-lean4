import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonMoves
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.InputMove
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackedRegime
/-! # The common lower map after a commuting pair of changes, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–269,319–332,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r budget pw cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U E' U' : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {ρ : ℕ → ℝ} {time : ℕ → ℕ} {old : J.Earlier U} {new : I.Earlier E}
  {hk : I.k = E.k} {after : U'.Earlier D} {p : CommonInputs U E R.mode.fresh}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space U.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem comparedAtSel.commute (hU : U.Earlier U') (hE : E.Earlier E')
    (prev : R.comparedAtSel fr new hk old (hU.trans after) p proj time ρ pw (budget + 1) γ)
    (kept : E.AnchorsKept E' hE) (hk' : I.k = E'.k) (q : CommonInputs U' E' R.mode.fresh)
    (retain : q.retains) (commute_sel : ∀ x, p.project (E.inputAt E' hE x) = U.inputAt U' hU (q.project x))
    (aligned : ∀ᶠ i in atTop, q.project (E'.anchors.point i) =
      U'.inputAt D after (D.anchors.point (time (E.indexAt E' hE i))))
    {γ' : Fin cnt → Space U'.m}
    (slots : SlotsTrack U'.slots U'.anchors E'.slots E'.anchors q.ordinary (Fin.cast q.free.symm)
      (fun j => Fin.cast hk' (R.retention.free (fr j))) ((ρ ∘ I.indexAt E new) ∘ E.indexAt E' hE)
      (U'.indexAt D after ∘ time ∘ E.indexAt E' hE) pw budget γ') :
    R.comparedAtSel fr (new.trans hE) hk' (old.trans hU) after q proj
      (time ∘ E.indexAt E' hE) ρ pw budget γ' := by
  obtain ⟨strict, index, _, low, _, lim, unit, _, inputs⟩ := prev
  have hs := Endpoint.indexAt_strictMono hE
  have tend := hs.tendsto_atTop
  have scale : ρ ∘ I.indexAt E' (new.trans hE) = (ρ ∘ I.indexAt E new) ∘ E.indexAt E' hE :=
    congrArg (fun s => ρ ∘ s) (Endpoint.indexAt_trans new hE)
  refine ⟨strict.comp hs, ?_, retain, low, aligned, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [Endpoint.indexAt_trans new hE]
    exact index _
  · rw [scale]
    exact lim.comp tend
  · rw [scale]
    exact tend.eventually unit
  · rw [scale]
    exact slots
  · refine inputs.commute hU hE q commute_sel kept _ (fun _ => rfl) unit ?_
    obtain ⟨_, _, _, room, _⟩ := slots
    rw [scale]
    exact room

theorem comparedAtSel.commute_anchors (hU : U.Earlier U') (hE : E.Earlier E')
    (prev : R.comparedAtSel fr new hk old (hU.trans after) p proj time ρ pw budget γ)
    (kept : E.AnchorsKept E' hE) (q : CommonInputs U' E' R.mode.fresh)
    (commute_sel : ∀ x, p.project (E.inputAt E' hE x) = U.inputAt U' hU (q.project x))
    (injective : Function.Injective (U.inputAt U' hU)) :
    ∀ᶠ i in atTop, q.project (E'.anchors.point i) =
      U'.inputAt D after (D.anchors.point (time (E.indexAt E' hE i))) := by
  obtain ⟨_, _, _, _, aligned, _⟩ := prev
  filter_upwards [kept, (Endpoint.indexAt_strictMono hE).tendsto_atTop.eventually aligned]
    with i hi ha
  apply injective
  rw [← commute_sel, hi, ha, Endpoint.inputAt_trans hU after]
  rfl

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.commute
#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.commute_anchors

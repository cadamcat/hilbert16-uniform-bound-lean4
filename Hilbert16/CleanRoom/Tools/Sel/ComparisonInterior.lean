import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # Comparisons inside a coordinate replacement, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–269,319–332,425–435,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy budget pw cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ} {time : ℕ → ℕ}
  {old : J.Earlier U} {after : U.Earlier D}
  {p : CommonInputs U E R.mode.fresh} {proj : CommonInputs J I 1}
  {γ : Fin cnt → Space U.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

def comparedAtSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (new : I.Earlier E) (hk : I.k = E.k)
    (old : J.Earlier U) (after : U.Earlier D)
    (p : CommonInputs U E R.mode.fresh) (proj : CommonInputs J I 1)
    (time : ℕ → ℕ) (ρ : ℕ → ℝ) (pw budget : ℕ) (γ : Fin cnt → Space U.m) : Prop :=
  let width := ρ ∘ I.indexAt E new
  let free := fun j => Fin.cast hk (R.retention.free (fr j))
  StrictMono time ∧ (∀ i, I.indexAt E new i = R.referenceIndex (time i)) ∧
  p.retains ∧ (∀ i, (proj.ordinary i).val = i.val) ∧
  (∀ᶠ i in atTop, p.project (E.anchors.point i) = U.inputAt D after (D.anchors.point (time i))) ∧
  Tendsto width atTop (𝓝 0) ∧ (∀ᶠ i in atTop, 0 < width i ∧ width i ≤ 1) ∧
  SlotsTrack U.slots U.anchors E.slots E.anchors p.ordinary (Fin.cast p.free.symm) free
    width (U.indexAt D after ∘ time) pw budget γ ∧
  InputsNear old new p proj free ρ pw budget

theorem comparedSel.interior (h : R.comparedSel fr V old after p proj time ρ pw budget γ) :
    R.comparedAtSel fr V.earlier V.sameFree old after p proj time ρ pw budget γ := by
  obtain ⟨retain, _, strict, clock, hp, lower, aligned, lim, unit, slots, inputs⟩ := h
  refine ⟨strict, clock, hp, lower, aligned, lim, unit, ?_, ?_⟩
  · rw [← retain]
    exact slots
  · rw [← retain]
    exact inputs

theorem comparedAtSel.boundary (h : R.comparedAtSel fr V.earlier V.sameFree old after p proj time ρ pw budget γ)
    (retain : V.retention = R.retention) (clock : V.clock = R.clock) :
    R.comparedSel fr V old after p proj time ρ pw budget γ := by
  obtain ⟨strict, index, hp, lower, aligned, lim, unit, slots, inputs⟩ := h
  refine ⟨retain, clock, strict, index, hp, lower, aligned, lim, unit, ?_, ?_⟩
  · rw [← retain] at slots
    exact slots
  · rw [← retain] at inputs
    exact inputs

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.interior
#print axioms Hilbert16.CleanRoom.LiftRequest.comparedAtSel.boundary

import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.OrdinaryTestRoom
import Hilbert16.CleanRoom.OrdinaryVariation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The common ordinary room at a pair of positions, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,425–435,439–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {p : CommonInputs U E R.mode.fresh}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem testInputsSel.variation (test : R.testInputsSel fr h dim p pw) {tail : E.Earlier Z}
    (fixed : tail.fixedFree) {ρ : ℕ → ℝ} (units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (power : ℕ) :
    let x := E.inputAt Z tail ∘ Z.anchors.point
    (∃ s, Tracks U.anchors.point U.b (p.project ∘ x) s) ∧
    (∀ᶠ i in atTop, p.project (x i) ∈ U.field.core.realDomain) ∧
    RoomIn x ρ power (frozenSlice id x) E.field.core.realDomain ∧
    RoomIn x ρ power (frozenSlice id x) (p.project ⁻¹' U.field.core.realDomain) := by
  intro x
  obtain ⟨_, tr⟩ := test.2.2.2.2.2.2
  obtain ⟨track, admitted⟩ := fixed.projection tr test.admitted
  have weak := units.mono fun _ hi => And.intro hi.1.le hi.2
  have here := E.ordinary_room_at tail.tracks_anchors
    (Eventually.of_forall fun i => tail.inside _ (Z.anchors.admissible i)) weak
  exact ⟨⟨_, track⟩, admitted, here.raise_power weak (Nat.zero_le power),
    p.ordinary_room_at track admitted weak⟩

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.testInputsSel.variation

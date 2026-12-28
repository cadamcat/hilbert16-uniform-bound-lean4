import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ComparedFree
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReadingCompared
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackAmbientHit
/-! # Exact retained free values at each matched position, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,254–269,334–352,383–400`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r budget pw cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ} {time : ℕ → ℕ}
  {old : J.Earlier O} {after : O.Earlier D}
  {p : CommonInputs O E R.mode.fresh} {proj : CommonInputs J I 1}
  {γ : Fin cnt → Space O.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem comparedSel.retained_free (h : R.comparedSel fr V old after p proj time ρ pw budget γ)
    (hits : C.Hits) :
    ∀ᶠ t in atTop, ∀ j,
      V.atStart (E.anchors.point t) (Fin.natAdd I.n (V.retention.free j)) =
        I.anchors.point (I.indexAt E V.earlier t) (Fin.natAdd I.n (V.retention.free j)) := by
  obtain ⟨retain, _, strict, clock, _, _, aligned, _⟩ := h
  have large := strict.tendsto_atTop
  have links := R.augmented.2.2.2.1.trans C.earlier
  obtain ⟨hk, _⟩ := Endpoint.inputAt_free links
  obtain ⟨ho, _⟩ := Endpoint.inputAt_free after
  filter_upwards [aligned, large.eventually (R.project_ambient_hit hits),
    (Endpoint.indexAt_strictMono V.earlier).tendsto_atTop.eventually R.starts.project_anchors]
    with t ha hit anchor j
  rw [clock t] at anchor ⊢
  have same := congrFun (hit.trans anchor.symm) (Fin.natAdd X.n j)
  simp only [Retention.project, Fin.append_right] at same
  rw [retain, ← same, R.ambientHit_free, links.read_free hk]
  have atSlot := congrFun ha (Fin.natAdd O.n (Fin.cast ho.symm (Fin.cast hk (R.retention.free j))))
  rw [CommonInputs.project, Fin.append_right, after.read_free ho] at atSlot
  simpa only [Segment.atStart, V.earlier.read_free V.sameFree, Fin.cast_cast, Fin.cast_eq_self]
    using atSlot

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.retained_free

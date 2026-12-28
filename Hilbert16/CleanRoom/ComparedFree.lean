import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingCompared
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrackAmbientHit
/-! # Exact retained free values at each matched position

The matched center inputs read all their free coordinates from
the final center anchors. The exact hit there fixes the retained
free inputs at the reference index, including those introduced
by a previous insertion.
Source: `05-elimination.tex:233–245,254–269,334–352,383–400`. -/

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

theorem compared.retained_free (h : R.compared V old after p proj time ρ pw budget γ)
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

#print axioms compared.retained_free

end Hilbert16.CleanRoom.LiftRequest

import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableSlice
import Hilbert16.CleanRoom.StartFree
/-! # The retained free inputs of the completed selection

Before correction the comparison places the projected anchor
at the corresponding center point. The correction stays on the
same free slice. Consequently the original free positions are
exact on the selected clock even without calibration.
Source: `05-elimination.tex:233–245,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw budget cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {W : Segment X I Z} {ρ : ℕ → ℝ} {time : ℕ → ℕ}
  {p : CommonInputs D E R.mode.fresh} {proj : CommonInputs J I 1}
  {γ : Fin cnt → Space D.m}

theorem finalSelection.original_free (hits : C.Hits)
    (sel : R.finalSelection V W O ρ pw) (start : O.Earlier E) (tail : E.Earlier Z)
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time ρ pw budget γ) :
    ∀ᶠ i in atTop, ∀ j,
      W.atStart (Z.anchors.point i) (Fin.natAdd I.n (W.retention.free j)) =
        X.anchors.point (W.index i) (Fin.natAdd X.n j) := by
  obtain ⟨_, ordered, hk, stable⟩ := sel
  have move := (stable start tail (hk.symm.trans V.sameFree)).2
  simp only [Fin.cast_cast, ordered.1, ← row.1] at move
  have aligned := (Endpoint.indexAt_strictMono tail).tendsto_atTop.eventually row.final_anchor
  obtain ⟨dim, free⟩ := Endpoint.inputAt_free V.earlier
  have read (x) (j : Fin X.k) :
      V.atStart x (Fin.natAdd I.n (V.retention.free j)) =
        x (Fin.natAdd E.n (Fin.cast V.sameFree (V.retention.free j))) := by
    simpa only [Segment.atStart, row.1, Fin.cast_cast, Fin.cast_eq_self]
      using free x (Fin.cast dim (R.retention.free j))
  filter_upwards [move, aligned] with i hi ha j
  have prior := R.start_free_of_tracking V row.1 row.2.1 hits p _ _ (row.2.2.2.1 _) ha j
  rw [read] at prior
  have atTime : W.index i = V.index (E.indexAt Z tail i) := by
    rw [Segment.index, Segment.index, Endpoint.indexAt_trans V.earlier tail, ordered.2.1, row.2.1]
    rfl
  rw [atTime, ← prior, Segment.atStart, Endpoint.inputAt_trans V.earlier tail,
    Function.comp_apply, ordered.1, ← row.1]
  exact (read _ j).trans (hi j)

#print axioms finalSelection.original_free

end Hilbert16.CleanRoom.LiftRequest

import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrialSolve
/-! # Free inputs and distances on a trial tube

The unknown varies independently of the frozen free block. Moving it
by t changes the graph input by at most the norm of t and preserves
the original free coordinates of the indexed anchor.
Source: `05-elimination.tex:96–98,319–328,528–564`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem graph_trial_dist {l K q : ℕ} (y : Space (l + K)) (v t : Space q) :
    dist (realOrdinaryGraphInput y (v + t)) (realOrdinaryGraphInput y v) ≤ ‖t‖ := by
  refine (dist_pi_le_iff (norm_nonneg t)).mpr fun j => ?_
  induction j using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      simp only [realOrdinaryGraphInput, Fin.append_left, dist_self]
      exact norm_nonneg _
    | right i =>
      simp only [realOrdinaryGraphInput, Fin.append_left, Fin.append_right, Pi.add_apply,
        Real.dist_eq, add_sub_cancel_left]
      exact norm_le_pi_norm t i
  | right j =>
    simp only [realOrdinaryGraphInput, Fin.append_right, dist_self]
    exact norm_nonneg _

variable {T Tag : Type} {m k n M K l q d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space l} {u : Space q}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core} {X I E : Endpoint source}

theorem Segment.freeze_graph_input (C : Segment X I E) (H : StageHistory source Y B)
    (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a))))
    (a : ℕ) {y : Space (l + K)}
    (fixed : C.freeze (H.implicit idx reg ok s strict along).endpoint a y = y)
    (v : Space q) :
    C.freeze H.endpoint (s a) (realOrdinaryGraphInput y v) = realOrdinaryGraphInput y v := by
  classical
  funext j
  change Fin ((l + q) + K) at j
  induction j using Fin.addCases with
  | left j =>
    have ne : ¬ ∃ i, (Fin.castAdd K j).val = H.endpoint.n + (C.retention.free i).val := by
      rintro ⟨i, hi⟩
      change j.val = l + q + (C.retention.free i).val at hi
      omega
    exact ite_eq_right ne
  | right j =>
    have same : (∃ i, (Fin.natAdd (l + q) j).val = H.endpoint.n + (C.retention.free i).val) ↔
        (∃ i, (Fin.natAdd l j).val =
          (H.implicit idx reg ok s strict along).endpoint.n + (C.retention.free i).val) := by
      change (∃ i, l + q + j.val = l + q + (C.retention.free i).val) ↔
        (∃ i, l + j.val = l + (C.retention.free i).val)
      simp only [Nat.add_right_inj]
    by_cases h : ∃ i, (Fin.natAdd (l + q) j).val = H.endpoint.n + (C.retention.free i).val
    · have eq := congrFun fixed (Fin.natAdd l j)
      unfold freeze at eq ⊢
      erw [ite_eq_left (same.mp h)] at eq
      erw [ite_eq_left h]
      change along.choose.point a (Fin.natAdd l j) = y (Fin.natAdd l j) at eq
      rw [along.choose_spec] at eq
      simp only [eraseGraphState, Fin.append_right] at eq
      simp only [realOrdinaryGraphInput, Fin.append_right, packetFreeInput]
      exact eq
    · exact ite_eq_right h

#print axioms graph_trial_dist
#print axioms Segment.freeze_graph_input

end Hilbert16.CleanRoom

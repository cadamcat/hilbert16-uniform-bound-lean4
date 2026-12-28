import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitLogLower
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceRoom
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessReference
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrialCompare
/-! # The common lower inputs at any pair of positions, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,283–302,319–332,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw radius budget cnt : ℕ} {F : FlagSignature m k}
  {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {time : ℕ → ℕ} {ρ : ℕ → ℝ}
  {p : CommonInputs U E R.mode.fresh} {old : J.Earlier U} {after : U.Earlier D}
  {proj : CommonInputs J I 1} {γ : Fin cnt → Space U.m}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem inputsAtAnchorSel.lower_error_at (estimate : R.inputsAtAnchorSel fr V U E ρ radius order accuracy)
    (keep : p.retains)
    (aligned : ∀ᶠ i in atTop, p.project (E.anchors.point i) =
      U.inputAt D after (D.anchors.point (time i)))
    (lim : Tendsto (V.hitScale ρ) atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < V.hitScale ρ i)
    (lt : pw < accuracy) :
    ∃ proj : CommonInputs J I 1, (∀ i, (proj.ordinary i).val = i.val) ∧
      PowerMove (proj.project ∘ V.atStart ∘ E.anchors.point) (R.hit ∘ time) (V.hitScale ρ) pw := by
  obtain ⟨prior, new, q, proj, retain, lower, c, K, hc, _, ev⟩ := estimate
  refine ⟨proj, lower, PowerMove.of_power lt lim pos (K := K) ?_⟩
  filter_upwards [ev, pos, aligned] with i hi hp ha
  have inside : E.anchors.point i ∈ ball (E.anchors.point i) (c * V.hitScale ρ i ^ radius) :=
    mem_ball_self (mul_pos hc (pow_pos hp _))
  have bound := (hi _ inside).2 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, V.freeze_anchor_sel, retain.project_eq keep, ha] at bound
  rw [dist_comm, dist_eq_norm]
  have read : R.hit (time i) = J.inputAt U prior (U.inputAt D after (D.anchors.point (time i))) :=
    congrFun (Endpoint.inputAt_trans prior after) _
  simp only [Function.comp_apply, read]
  exact bound

theorem comparedSel.zero_common (row : R.comparedSel fr V old after p proj time ρ radius budget γ) :
    let x := V.atStart ∘ E.anchors.point
    let y := R.zeroHit ∘ time
    (∀ᶠ i in atTop, y i ∈ frozenSlice id x i) ∧ Tendsto (fun i => y i - x i) atTop (𝓝 0) := by
  obtain ⟨_, _, strict, clock, _, _, aligned, _⟩ := row
  let h := R.augmented.2.2.2.1.trans old
  let full := h.trans after
  constructor
  · obtain ⟨hk, _⟩ := Endpoint.inputAt_free h
    obtain ⟨ha, _⟩ := Endpoint.inputAt_free after
    filter_upwards [aligned] with i hi j
    have eq := congrFun hi (Fin.natAdd U.n (Fin.cast hk j))
    rw [CommonInputs.project, Fin.append_right, Fin.cast_cast, after.read_free ha, Fin.cast_cast] at eq
    change I.inputAt D full (D.anchors.point (time i)) (Fin.natAdd I.n j) =
      I.inputAt E V.earlier (E.anchors.point i) (Fin.natAdd I.n j)
    rw [full.read_free (hk.trans ha), V.earlier.read_free V.sameFree]
    exact eq.symm
  · have left := (full.tracks_anchors.tendsto_sub I.anchors.ordinary_converges).comp strict.tendsto_atTop
    have right := V.earlier.tracks_anchors.tendsto_sub I.anchors.ordinary_converges
    have both := left.sub right
    rw [sub_zero] at both
    refine both.congr fun i => ?_
    have idx : I.indexAt E V.earlier i = I.indexAt D full (time i) :=
      (clock i).trans (R.referenceIndex_eq _)
    simp only [Function.comp_apply, idx, sub_sub_sub_cancel_right]
    rfl

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.inputsAtAnchorSel.lower_error_at
#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.zero_common

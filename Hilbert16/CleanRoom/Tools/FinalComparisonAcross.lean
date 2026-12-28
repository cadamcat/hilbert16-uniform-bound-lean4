import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectedInputs
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FinalComparison
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedPositions
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableSlice
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComparisonsAcross
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
import Hilbert16.CleanRoom.Tools.TaylorSliceSelHit
import Hilbert16.CleanRoom.TrialBlock
/-! # The final comparison on a chosen free slice

The last independent comparison is read at the selected corrected points,
with the chosen free inputs kept through the selection. The final adjustment
uses the same input functions and the same slots.
Source: `05-elimination.tex:319–332,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E O U W : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {ρ : ℕ → ℝ}
  {fr : Fin l → Fin X.k} {B' : PacketRegimeWitness E.field.core}
  {H' : StageHistory source E.slots B'} {S : Segment E E H'.endpoint}

theorem inputsAtAnchorSel.to_hit (bound : R.inputsAtAnchorSel fr V U W ρ pw order accuracy)
    (hk : I.k = O.k)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free (fr j))) (V.hitScale ρ) pw)
    (start : O.Earlier W) (tail : W.Earlier E) :
    R.compareAtSel fr V U W ρ pw order accuracy := by
  obtain ⟨old, new, p, proj, retain, lower, close⟩ := bound
  obtain ⟨dim, _⟩ := Endpoint.inputAt_free start
  obtain ⟨move, fixed⟩ := stable start tail dim
  refine ⟨old, new, tail, p, proj, retain, lower, ?_⟩
  apply V.selected_comparison_sel fr (hk.trans dim) new tail
    (U := {x | x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain})
    (f := proj.project ∘ I.inputAt W new) (g := J.inputAt U old ∘ p.project) close move
  · filter_upwards [fixed] with i hi j
    have read := hi j
    simp only [Fin.cast_cast] at read
    exact read

theorem inputsAtAnchorSel.last (estimate : R.inputsAtAnchorSel fr V D E ρ pw order accuracy)
    (hk : I.k = O.k) (start : O.Earlier E)
    (inp : E.inputAt H'.endpoint S.earlier = id)
    (stable : O.StableThrough H'.endpoint (fun j => Fin.cast hk (V.retention.free (fr j)))
      ((V.extend S).hitScale ρ) pw) :
    R.compareAtSel fr (V.extend S) D H'.endpoint ρ pw order accuracy := by
  have bound : R.inputsAtAnchorSel fr (V.extend S) D E ρ pw order accuracy := estimate
  obtain ⟨old, new, tail, p, proj, retain, low, close⟩ := bound.to_hit hk stable start S.earlier
  let p' : CommonInputs D H'.endpoint R.mode.fresh := ⟨p.ordinary, p.count, p.base, p.free⟩
  have self : H'.endpoint.Earlier H'.endpoint := Or.inl rfl
  refine ⟨old, new.trans S.earlier, self, p', proj, retain, low, ?_⟩
  have before : (V.extend S).hitAt E tail = H'.endpoint.anchors.point := by
    funext i
    rw [Segment.hitAt, inp]
    rfl
  have after : (V.extend S).hitAt H'.endpoint self = H'.endpoint.anchors.point := by
    funext i
    rw [Segment.hitAt, Endpoint.inputAt_refl self]
    rfl
  rw [before] at close
  rw [after, Endpoint.inputAt_trans new S.earlier, inp]
  exact close

theorem trialAtAnchorSel.to_hit {l₁ l₂ q d d' : ℕ} {idx : Fin q → Fin (d + 1)}
    {idx' : Fin q → Fin (d' + 1)}
    (bound : R.trialAtAnchorSel fr V U W ρ pw order accuracy l₁ l₂ idx idx')
    (hk : I.k = O.k)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free (fr j))) (V.hitScale ρ) pw)
    (start : O.Earlier W) (tail : W.Earlier E) :
    R.compareTrialSel fr V U W ρ pw order accuracy l₁ l₂ idx idx' := by
  obtain ⟨new, p, du, dw, hu, hw, retain, axes, close⟩ := bound
  obtain ⟨dim, _⟩ := Endpoint.inputAt_free start
  obtain ⟨move, fixed⟩ := stable start tail dim
  refine ⟨new, tail, p, du, dw, hu, hw, retain, axes, ?_⟩
  apply V.selected_comparison_sel fr (hk.trans dim) new tail
    (U := {x | x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain})
    (f := W.equations idx' hw) (g := U.equations idx hu ∘ p.project) close move
  filter_upwards [fixed] with i hi j
  have read := hi j
  simp only [Fin.cast_cast] at read
  exact read

theorem pairedThroughSel.finish (paired : R.pairedThroughSel fr V O ρ pw order accuracy C.changes.length)
    (chron : R.Chronological V) (last : R.compareAtSel fr V D E ρ pw order accuracy)
    (hk : I.k = O.k)
    (stable : O.StableThrough E (fun j => Fin.cast hk (V.retention.free (fr j))) (V.hitScale ρ) pw) :
    R.ComparisonsSel fr V ρ (fun _ => pw) (fun _ => pw) order accuracy := by
  refine ⟨chron, last, ?_⟩
  intro i hi c hc active
  obtain ⟨j, hj, count, letter, prior, next, pre, post, solves⟩ := paired i hi c hc active
  rw [C.structuralIndex_last] at count
  refine ⟨j, hj, count, letter, pre.to_hit hk stable prior (V.stage_earlier _),
    post.to_hit hk stable next (V.stage_earlier _), ?_⟩
  intro l q d b v idx here
  obtain ⟨l', d', b', idx', there, past, trial, _⟩ := solves l q d b v idx here
  exact ⟨l', d', b', idx', there, trial.to_hit hk stable past (E.atStep_earlier _)⟩

theorem pairedThroughSel.select [X.CoversRoot fr] (paired : R.pairedThroughSel fr V O ρ pw order accuracy C.changes.length)
    (steps : S.changes = [.select, .adjust]) :
    R.pairedThroughSel fr (V.extend S) O ρ pw order accuracy C.changes.length := by
  intro i hi c hc active
  obtain ⟨j, hj, count, pair⟩ := paired i hi c hc active
  obtain ⟨lt, index, _, _, _⟩ := Segment.selected_position hj S
  refine ⟨j, lt, ?_, pair.extend hj S⟩
  rwa [index, Segment.selected_shape (S := S) V steps]

/-- The suffix fixes the full free family, and therefore the chosen
subfamily needed by the previous comparisons. -/
theorem selected_stability_of_suffix (hk : I.k = O.k)
    (prior : O.StableThrough E (fun j => Fin.cast hk (V.retention.free (fr j))) (V.hitScale ρ) pw)
    (suffix : E.StableThrough H'.endpoint V.oldFree ((V.extend S).hitScale ρ) pw)
    (room : RoomIn E.anchors.point (V.hitScale ρ) pw (frozenSlice (fun j => V.oldFree (fr j)) E.anchors.point)
      E.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 < V.hitScale ρ i ∧ V.hitScale ρ i ≤ 1) :
    O.StableThrough H'.endpoint (fun j => Fin.cast hk (V.retention.free (fr j))) ((V.extend S).hitScale ρ) pw := by
  have clock : (V.extend S).hitScale ρ = V.hitScale ρ ∘ E.indexAt H'.endpoint S.earlier := by
    rw [Segment.hitScale, Endpoint.indexAt_trans V.earlier S.earlier]
    rfl
  rw [clock] at suffix ⊢
  intro U start last hU
  refine prior.trans S.earlier (hk.symm.trans V.sameFree) ?_ ?_ unit start last hU
  · intro W enter leave dim
    obtain ⟨move, fixed⟩ := suffix enter leave dim
    refine ⟨move, ?_⟩
    filter_upwards [fixed] with i hi j
    simpa only [Segment.oldFree, Fin.cast_cast] using hi (fr j)
  · simpa only [Segment.oldFree, Fin.cast_cast] using room

#print axioms inputsAtAnchorSel.to_hit
#print axioms inputsAtAnchorSel.last
#print axioms trialAtAnchorSel.to_hit
#print axioms pairedThroughSel.finish
#print axioms pairedThroughSel.select
#print axioms selected_stability_of_suffix

end Hilbert16.CleanRoom.LiftRequest

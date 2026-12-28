import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AssignedReadings
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BlockPositions
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.GraphSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassivePosition
import Hilbert16.CleanRoom.PrefixBlock
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableStep
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.AssignedAt
import Hilbert16.CleanRoom.Tools.Sel.AssignedPassive
import Hilbert16.CleanRoom.Tools.Sel.AssignedPrefix
import Hilbert16.CleanRoom.Tools.Sel.BlockCalculation
import Hilbert16.CleanRoom.Tools.Sel.BlockFinish
import Hilbert16.CleanRoom.Tools.Sel.BlockStores
import Hilbert16.CleanRoom.Tools.Sel.ComparisonInterior
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.MatchesThrough
import Hilbert16.CleanRoom.Tools.Sel.PairedPrefix
import Hilbert16.CleanRoom.Tools.Sel.PrefixTests
import Hilbert16.CleanRoom.Tools.Sel.StartSlices
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.Transport
/-! # The entire square system as one entry in the lift, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,310–332,439–493,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r t d l q s B N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {c : Space l} {v : Space q}
  {fs : ∀ i : Fin s, PacketFormula (d + i.val + 1) (l + q) J.m J.k}
  {idx : Fin q → Fin (d + s + 1)}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 4200000 in

theorem assignedPrefixSel.block (calculus : Packages.FormulaPacketClosure source)
    {powers : Powers} (moderate : R.Moderate powers N) [R.LowerRoomAcross fr R.referenceTransverse powers.availableSource] [R.StartSlices]
    (low : ∀ ν ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i))
    (hc : C.changes[t]? = some (.block d c v fs idx))
    (pw order accuracy small : ℕ) (power : 1 ≤ pw) :
    ∃ required ≥ small, R.assignedPrefixSel fr pw B order accuracy t required →
      R.assignedPrefixSel fr pw B order accuracy (t + 1) small := by
  let out := max 2 (max small (order + accuracy))
  let used := out + pw + B + 7
  have large : 2 ≤ out := le_max_left _ _
  have need : small ≤ out := le_trans (le_max_left _ _) (le_max_right _ _)
  have fit : order + accuracy ≤ out := le_trans (le_max_right _ _) (le_max_right _ _)
  have ref : out + pw + 3 ≤ used := by unfold used; omega
  have ord : out + (B + 4) + 3 ≤ used := by unfold used; omega
  have lt := (List.getElem?_eq_some_iff.mp hc).choose
  have index := (C.boundaries_mono lt.le).2.trans_eq C.structuralIndex_last
  obtain ⟨mid, le, stores⟩ := assignedAtSel.stores (fr := fr) calculus moderate low index pw order accuracy
    power s (Segment.block_store_positions hc) (readingBudget pw B used)
  have high := (readingBudget.ge _ _ _).trans le
  refine ⟨mid + 1, by omega, ?_⟩
  rintro ⟨T', m', k', n', d', F', b', Y', B', H, V, O, dim, time, slot, offset, depth,
    lift, paired, tests, old, _, p, proj, values_sel⟩
  obtain ⟨u, hu, ok, points, next⟩ := D.each_passive _ _ (Segment.block_first hc) q v rfl
  have after := D.atStep_earlier (C.boundary t + 1)
  rw [← next] at after
  obtain ⟨Y₀, B₀, H₀, h₀, first, _, _, kept, pair⟩ :=
    assignedAtSel.passive (after := after) calculus (C.stage t).history H v u hu ok points values_sel
  have ready : let U := D.atStep (C.boundary t + 1)
      ∃ (old : J.Earlier U) (after : U.Earlier D) (p : CommonInputs U H₀.endpoint R.mode.fresh),
        R.assignedAtSel fr (V.earlier.trans h₀) V.sameFree old after p proj time slot pw B mid depth := by
    dsimp only
    rw [← next]
    exact ⟨_, _, _, pair⟩
  obtain ⟨_, _, _, start⟩ := ready
  obtain ⟨YW, BW, HW, time', τ, tail, same, matched_sel, final⟩ := stores le_rfl start
  have ordered := lift.2.2.2.1
  have pre := (values_sel.row.boundary (V := V) ordered.1 ordered.2.1).inputs
    (by omega : order + accuracy ≤ mid + 1)
  have positive := values_sel.row.2.2.2.2.2.2.1.mono fun _ hi => hi.1
  have prior : O.StableThrough H.endpoint (fun j => Fin.cast dim (R.retention.free (fr j)))
      (V.hitScale R.ambientReferenceTransverse) pw := lift.2.2.2.2.2.2.2.1
  have stable : O.StableThrough H₀.endpoint (fun j => Fin.cast dim (R.retention.free (fr j)))
      (R.ambientReferenceTransverse ∘ I.indexAt H₀.endpoint (V.earlier.trans h₀)) pw := by
    rw [Endpoint.indexAt_trans V.earlier h₀]
    intro U init last hk
    exact prior.extend_kept kept (Endpoint.one_step_length first).le positive
      init last hk
  rw [← next] at same
  exact (assignedPrefixSel.block_finish (proj := proj) calculus hc large fit ref ord lift paired
    tests pre H₀ h₀ first stable HW tail same matched_sel final).weaken need

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.assignedPrefixSel.block

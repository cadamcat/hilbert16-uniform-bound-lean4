import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryGraphReadings
import Hilbert16.CleanRoom.OrdinaryGrowth
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinarySolvedPair
import Hilbert16.CleanRoom.OrdinarySteps
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedSection
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AssignedReadings
import Hilbert16.CleanRoom.Tools.Sel.AssignedSlots
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.ComparePlaced
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.GeneratorRoom
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.LiftedThrough
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.OrdinaryTestRoom
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.SelectedComparison
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.Sel.TrialGeometry
import Hilbert16.CleanRoom.Tools.Sel.TrialToTube
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The assigned ordinary jets through a square implicit step, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,319–332,439–493,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {time : ℕ → ℕ}
  {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BW : PacketRegimeWitness (YW 0).core}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 3800000 in

theorem ordinaryBudget.implicit_step_sel (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (old : J.Earlier HU.endpoint) (start : I.Earlier HW.endpoint)
    (proj : CommonInputs J I 1)
    (idx : Fin q → Fin (dU + 1)) (reg : Stage.Regular YU idx)
    (ok : (Stage.solveWithRaws YU BU idx HU.ready reg).isSome)
    (sc : ℕ → ℕ) (hsc : StrictMono sc)
    (along : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (BU.point (sc a))))
    (idxW : Fin q → Fin (dW + 1)) (regW : Stage.Regular YW idxW)
    (okW : (Stage.solveWithRaws YW BW idxW HW.ready regW).isSome)
    (sw : ℕ → ℕ) (hsw : StrictMono sw)
    (alongW : RegimeAt (((Stage.solveWithRaws YW BW idxW HW.ready regW).get okW).scalar 0).core
      (fun a => eraseGraphState (BW.point (sw a))))
    (σ : Fin NU ↪ Fin NW) (count : NW = NU + R.mode.fresh)
    (base : ∀ i, bW (σ i) = bU i) (free : KW = KU)
    (ι : Fin (dU + 1) → Fin (dW + 1)) (hidx : ∀ l, idxW l = ι (idx l))
    {dim : I.k = KW} {B pw budget small : ℕ}
    (reserve : small + (B + 4) + 3 ≤ budget) (equation : R.openingEquation start time)
    (test : R.testInputsSel fr start dim (HU.selectionWithUnknown HW σ count base free) pw)
    (prior : R.ordinaryBudget start old (HU.selectionWithUnknown HW σ count base free) proj B budget)
    (slots : ∀ i, R.pairedValuesSel fr start dim (HU.selectionWithUnknown HW σ count base free)
      pw B budget (YU i).value (YW (ι i)).value) :
    let after : CommonInputs (HU.implicit idx reg ok sc hsc along).endpoint
        (HW.implicit idxW regW okW sw hsw alongW).endpoint R.mode.fresh := ⟨σ, count, base, free⟩
    let h := start.trans (HW.implicit_earlier idxW regW okW sw hsw alongW)
    R.testInputsSel fr h dim after pw →
    R.ordinaryBudget h (old.trans (HU.implicit_earlier idx reg ok sc hsc along)) after proj B small ∧
    ∀ i o a, o + a ≤ small → R.ordinaryJets h after (B + 4) o a 0
      ((HU.implicit idx reg ok sc hsc along).endpoint.slots i).value
      ((HW.implicit idxW regW okW sw hsw alongW).endpoint.slots (ι i)).value := by
  intro after h next
  let JU := (Stage.solveWithRaws YU BU idx HU.ready reg).get ok
  let JW := (Stage.solveWithRaws YW BW idxW HW.ready regW).get okW
  let U' := (HU.implicit idx reg ok sc hsc along).endpoint
  let W' := (HW.implicit idxW regW okW sw hsw alongW).endpoint
  let before := HU.selectionWithUnknown HW σ count base free
  have c := HU.implicit_earlier idx reg ok sc hsc along
  have w := HW.implicit_earlier idxW regW okW sw hsw alongW
  have fixed : w.fixedFree := by
    refine Endpoint.Earlier.fixedFree.of_plain w ?_
    rw [HW.implicit_instructions idxW regW okW sw hsw alongW, List.drop_left]
    intro i hi
    rw [List.mem_singleton.mp hi]
    intro eq
    cases eq
  suffices each : ∀ (Z : Endpoint source) (tail : W'.Earlier Z), tail.fixedFree →
      let y := W'.inputAt Z tail ∘ Z.anchors.point
      let ρ := R.currentPower (h.trans tail)
      ∀ o a, o + a ≤ small →
        InputJetsAt (old.trans c) h after proj id y ρ (B + 4) o a ∧
        ∀ i, after.scalarEstimate y ρ (B + 4) (frozenSlice id y) o a 0
          (JU.scalar i).value (JW.scalar (ι i)).value by
    exact ⟨fun o a fit Z tail fixed => (each Z tail fixed o a fit).1,
      fun i o a fit Z tail fixed => (each Z tail fixed o a fit).2 i⟩
  intro Z tail kept y ρ
  have keep := fixed.trans kept
  have pre : before.project = ⇑(select (passiveSigma σ q) (Fin.cast free.symm)) :=
    funext before.project_eq_select
  have post : after.project = ⇑(select σ (Fin.cast free.symm)) := funext after.project_eq_select
  have lim : Tendsto ρ atTop (𝓝 0) := (equation.current calculus (w.trans tail)).1
  have units : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1 := equation.current_units calculus (w.trans tail)
  obtain ⟨⟨s, track⟩, _, roomW, roomU⟩ := test.variation keep units (B + 4)
  obtain ⟨⟨t, track'⟩, admitted, solvedW, solvedU⟩ := next.variation kept units (B + 4)
  have oldTrack := c.tracks track' admitted
  have input : HW.endpoint.inputAt Z (w.trans tail) = JW.input ∘ W'.inputAt Z tail := by
    rw [Endpoint.inputAt_trans w tail, HW.implicit_inputAt idxW regW okW sw hsw alongW w]
    rfl
  rw [input] at track roomW roomU
  rw [pre] at track roomU
  rw [post] at solvedU oldTrack
  rw [HU.implicit_inputAt idx reg ok sc hsc along c] at oldTrack
  obtain ⟨newSlots, read⟩ := ordinary_graph_readings JW JU σ (Fin.cast free.symm) ι hidx
    (α := y) reserve lim units track oldTrack solvedW solvedU roomW roomU (by
      intro o a fit i
      have estimate := (slots i o a fit).2 Z (w.trans tail) keep
      dsimp only at estimate
      rw [pre, input] at estimate
      exact estimate)
  intro o a fit
  refine ⟨?_, ?_⟩
  · intro j
    induction j using Fin.addCases with
    | right j =>
      have same := proj.free.symm.trans (Endpoint.inputAt_free h).choose
      simp only [projected_free h proj _ _ same, selected_free (old.trans c) after _ _ same]
      exact NearIn.refl (fun _ _ =>
        (ContinuousLinearMap.proj _ : Space (W'.n + W'.k) →L[ℝ] ℝ).contDiff.contDiffAt)
        (units.mono fun _ hi => hi.1.le)
    | left j =>
      let fW := fun x => proj.project (I.inputAt HW.endpoint start x) (Fin.castAdd J.k j)
      let fU := fun x => J.inputAt HU.endpoint old x (Fin.castAdd J.k j)
      have fit' : o + max a (B + 4 + 1) ≤ budget := by omega
      have close := prior o _ fit' Z (w.trans tail) keep (Fin.castAdd J.k j)
      rw [pre, input] at close
      have grow := old.grow_selected_ordinary (passiveSigma_injective σ.injective q)
        (Fin.cast_injective free.symm) (Fin.cast free) id (fun _ => Fin.ext rfl)
        track roomU units (o + 2) j
      have value := read o a fit fW fU close grow
      have eqU : J.inputAt U' (old.trans c) = J.inputAt HU.endpoint old ∘ JU.input := by
        rw [Endpoint.inputAt_trans old c, HU.implicit_inputAt idx reg ok sc hsc along c]
        rfl
      have eqW : I.inputAt W' h = I.inputAt HW.endpoint start ∘ JW.input := by
        rw [Endpoint.inputAt_trans start w, HW.implicit_inputAt idxW regW okW sw hsw alongW w]
        rfl
      rw [eqU, eqW, post]
      exact value
  · intro i
    unfold CommonInputs.scalarEstimate
    rw [post]
    exact newSlots o a fit i

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.ordinaryBudget.implicit_step_sel

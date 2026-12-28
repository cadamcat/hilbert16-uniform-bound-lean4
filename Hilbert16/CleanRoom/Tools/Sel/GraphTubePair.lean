import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphSelection
import Hilbert16.CleanRoom.GraphTubePair
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PairedRootBounds
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.FreezeClose
import Hilbert16.CleanRoom.Tools.Sel.FrozenSegment
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.TrialCompare
import Hilbert16.CleanRoom.Tools.Sel.TrialGeometry
import Hilbert16.CleanRoom.Tools.Sel.TrialToTube
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.CleanRoom.TrialSolve
/-! # The common tube for a pair of selected history solves, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:319–332,425–435,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
  {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BW : PacketRegimeWitness (YW 0).core}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

set_option maxHeartbeats 2500000 in

theorem tubeAtAnchor_pair_sel (V : Segment X I E) (HU : StageHistory source YU BU)
    (HW : StageHistory source YW BW) (start : I.Earlier HW.endpoint)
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
    (retained : ∀ j, (σ j).val = R.mode.fresh + j.val) (hk : I.k = KW)
    {ρ : ℕ → ℝ} {pw trial order accuracy budget : ℕ}
    (lim : Tendsto (ρ ∘ I.indexAt HW.endpoint start) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < (ρ ∘ I.indexAt HW.endpoint start) i ∧
      (ρ ∘ I.indexAt HW.endpoint start) i ≤ 1) (le : pw ≤ trial)
    (budget₁ : 2 + max (pw + 1) accuracy ≤ budget) (budget₂ : order + accuracy ≤ budget)
    (zero : ∀ᶠ i in atTop, ∀ j, (YU (idx j)).value
      (select (passiveSigma σ q) (Fin.cast free.symm) (BW.point i)) = 0)
    (data :
      let width := ρ ∘ I.indexAt HW.endpoint start
      let f := fun j => Fin.cast hk (V.retention.free (fr j))
      let pre := select (passiveSigma σ q) (Fin.cast free.symm)
      let post := select σ (Fin.cast free.symm)
      RoomIn BW.point width pw (frozenSlice f BW.point) (YW 0).core.realDomain ∧
      RoomIn BW.point width pw (frozenSlice f BW.point) (pre ⁻¹' (YU 0).core.realDomain) ∧
      (∀ o a, o + a ≤ budget → ∀ j,
        NearIn BW.point width pw (frozenSlice f BW.point) o a
          (fun _ => (YW (idxW j)).value) (fun _ => (YU (idx j)).value ∘ pre) ∧
        GrowIn BW.point width pw (frozenSlice f BW.point) o 0
          (fun _ => (YU (idx j)).value ∘ pre)) ∧
      RoomIn alongW.choose.point (width ∘ sw) pw (frozenSlice f alongW.choose.point)
        (HW.implicit idxW regW okW sw hsw alongW).endpoint.field.core.realDomain ∧
      RoomIn alongW.choose.point (width ∘ sw) pw (frozenSlice f alongW.choose.point)
        (post ⁻¹' (HU.implicit idx reg ok sc hsc along).endpoint.field.core.realDomain)) :
    R.trialAtAnchorSel fr V HU.endpoint HW.endpoint ρ pw order accuracy NU NW idx idxW ∧
    R.tubeAtAnchorSel fr V HU.endpoint (HU.implicit idx reg ok sc hsc along).endpoint HW.endpoint
      (HW.implicit idxW regW okW sw hsw alongW).endpoint ρ pw trial order accuracy NU NW idx idxW := by
  let JU := (Stage.solveWithRaws YU BU idx HU.ready reg).get ok
  let JW := (Stage.solveWithRaws YW BW idxW HW.ready regW).get okW
  let U' := (HU.implicit idx reg ok sc hsc along).endpoint
  let W' := (HW.implicit idxW regW okW sw hsw alongW).endpoint
  let f (j : Fin kF) := Fin.cast hk (V.retention.free (fr j))
  let width := ρ ∘ I.indexAt HW.endpoint start
  let before := HU.selectionWithUnknown HW σ count base free
  let after : CommonInputs U' W' R.mode.fresh := ⟨σ, count, base, free⟩
  have hp := HU.selectionWithUnknown_retains HW σ count base free retained
  have pre : before.project = ⇑(select (passiveSigma σ q) (Fin.cast free.symm)) :=
    funext before.project_eq_select
  have post : after.project = ⇑(select σ (Fin.cast free.symm)) := funext after.project_eq_select
  have old := HU.implicit_earlier idx reg ok sc hsc along
  have new := HW.implicit_earlier idxW regW okW sw hsw alongW
  obtain ⟨roomW, roomU, fields, solvedW, solvedU⟩ := data
  have projRoom : RoomIn BW.point width pw (frozenSlice f BW.point)
      (before.project ⁻¹' HU.endpoint.field.core.realDomain) := by
    rw [pre]
    exact roomU
  have comp : R.trialAtAnchorSel fr V HU.endpoint HW.endpoint ρ pw order accuracy NU NW idx idxW := by
    refine R.trialAtAnchor_of_near_sel V start before hp rfl rfl idx idxW rfl rfl
      (unit.mono fun _ h => h.1.le) hk roomW projRoom ?_
    intro j
    rw [pre]
    exact (fields order accuracy budget₂ j).1
  refine ⟨comp, tubeAtAnchor_of_trial_sel V old new start before after hp retained rfl rfl
    idx idxW rfl rfl unit le comp ?_⟩
  have hu : ∀ᶠ i in atTop, 0 < width (sw i) ∧ width (sw i) ≤ 1 :=
    hsw.tendsto_atTop.eventually unit
  obtain ⟨c, M, K, hc, hM, hK, bound⟩ :=
    paired_root_bounds JW JU σ (Fin.cast free.symm) f BW hsw.tendsto_atTop
      (congrFun alongW.choose_spec) (Nat.lt_of_succ_le (le_max_left (pw + 1) accuracy)) budget₁
      lim unit zero roomW roomU fields solvedW solvedU
  have both := RoomIn.inter (N := NW + KW) (a := alongW.choose.point) (ρ := width ∘ sw)
    (power := pw) (slice := frozenSlice f alongW.choose.point) solvedW solvedU
    (hu.mono fun _ h => h.1.le)
  obtain ⟨d, hd, admitted⟩ := both
  refine ⟨min c d, M, K, lt_min hc hd, hM, hK, ?_⟩
  have valueU := HU.implicit_inputAt idx reg ok sc hsc along old
  have valueW := HW.implicit_inputAt idxW regW okW sw hsw alongW new
  have clock := HW.implicit_indexAt idxW regW okW sw hsw alongW new
  have hfree (j : Fin kF) : (V.retention.free (fr j)).val < W'.k := (f j).isLt
  have slice : V.frozenSel fr W' = frozenSlice f alongW.choose.point :=
    funext (V.frozen_eq_frozenSlice_sel W' hfree)
  filter_upwards [bound, admitted, hu] with i hi hr hw
  dsimp only
  intro y hy
  have height : HW.endpoint.indexAt W' new i = sw i := congrFun clock i
  have ball : dist y (W'.anchors.point i) < min c d * width (sw i) ^ pw := by
    rw [← height]
    exact hy.1
  have fy : y ∈ V.frozenSel fr W' i := hy.2
  rw [slice] at fy
  have mem : y ∈ region alongW.choose.point (width ∘ sw) pw (frozenSlice f alongW.choose.point)
      (min c d) i := ⟨ball, fy⟩
  have pos := pow_nonneg hw.1.le pw
  obtain ⟨near, gap⟩ := hi y (mem_region_of_le pos (min_le_left _ _) mem)
  obtain ⟨yW, yU⟩ := hr (mem_region_of_le pos (min_le_right _ _) mem)
  have memU : after.project y ∈ U'.field.core.realDomain := by
    rw [post]
    exact yU
  have zU := JU.equations_zero yU
  have zW := JW.equations_zero yW
  let z := select σ (Fin.cast free.symm) y
  have graphW : HW.endpoint.inputAt W' new y = realOrdinaryGraphInput y (JW.2.1.value y) :=
    congrFun valueW _
  have graphU : HU.endpoint.inputAt U' old (after.project y) =
      realOrdinaryGraphInput z (JU.2.1.value z) := by
    rw [post]
    exact congrFun valueU _
  have compU : HU.endpoint.trialValues (l := NU) (q := q) rfl
        (HU.endpoint.inputAt U' old (after.project y)) = JU.2.1.value z :=
    (congrArg (HU.endpoint.trialValues (l := NU) (q := q) rfl) graphU).trans
      (HU.graph_trial_values z _)
  have compW : HW.endpoint.trialValues (l := NW) (q := q) rfl (HW.endpoint.inputAt W' new y) =
      JW.2.1.value y :=
    (congrArg (HW.endpoint.trialValues (l := NW) (q := q) rfl) graphW).trans
      (HW.graph_trial_values y _)
  refine ⟨yW, memU, old.inside _ memU, new.inside y yW, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg (HU.endpoint.equations idx rfl) graphU).trans (funext zU)
  · exact (congrArg (HW.endpoint.equations idxW rfl) graphW).trans (funext zW)
  · intro j hj
    exact (congrArg (fun x => before.project x j) graphW).trans
      ((congrFun (congrFun pre _) j).trans
        ((HU.graph_off_axis σ (Fin.cast free.symm) y _ _ j hj).trans (congrFun graphU j).symm))
  · have eq := V.freeze_graph_input_sel HW idxW regW okW sw hsw alongW i hy.2 (JW.2.1.value y)
    rw [height]
    exact (congrArg (V.freezeSel fr HW.endpoint (sw i)) graphW).trans (eq.trans graphW.symm)
  · have eq := (congrArg₂ (HW.endpoint.trialPoint (l := NW) (q := q) rfl) graphW compU).trans
      (HW.graph_trial_point y (JW.2.1.value y) (JU.2.1.value z))
    rw [height, eq]
    exact near
  · have eq := congrArg₂ (fun x y : Space q => ‖x - y‖) compW compU
    rw [height, eq]
    exact gap.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw.1.le hw.2
      (le_max_right _ _)) hK)

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.tubeAtAnchor_pair_sel

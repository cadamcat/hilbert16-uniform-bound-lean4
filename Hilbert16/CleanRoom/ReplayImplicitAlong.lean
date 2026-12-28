import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.ReplayImplicit
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveStageCore
import Hilbert16.CleanRoom.SolveTrackingRoom
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackPrefix
/-! # Replaying a solve along the transported center hit

When the previous common inputs are the actual image of the final hit,
the center equations vanish there and the clocks factor through the solve.
Erasing the solved block gives the actual hit for the next pair of charts.
Source: `05-elimination.tex:254–262,319–332,425–435,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A₀ : PacketRegimeWitness P.core}
  {source : RootCertificate P A₀}
  {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU} {u : Space q}
  {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BW : PacketRegimeWitness (YW 0).core}

/-- Solve the selected equations and keep the hit aligned. The
subsequence is the one chosen by the lifted branch. -/
theorem slotsTrack_implicit_along (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (systems : HW.RegularSystems)
    (idx : Fin q → Fin (dU + 1)) (reg : Stage.Regular YU idx)
    (ok : (Stage.solveWithRaws YU BU idx HU.ready reg).isSome)
    (sc : ℕ → ℕ) (hsc : StrictMono sc)
    (along : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (BU.point (sc a))))
    {D : Endpoint source} (after : (HU.implicit idx reg ok sc hsc along).endpoint.Earlier D)
    {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW}
    (hσ : Function.Injective σ) (hτF : Function.Injective τF)
    {k₁ : ℕ} {freeW : Fin k₁ → Fin KW} {ρ : ℕ → ℝ} {time : ℕ → ℕ}
    {power budget budget' r : ℕ} {γs : Fin r → Space MU}
    (hbudget : budget' + power + 2 ≤ budget)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (ht : Tendsto time atTop atTop)
    (aligned : ∀ᶠ i in atTop, select (passiveSigma σ q) τF (BW.point i) =
      HU.endpoint.inputAt D ((HU.implicit_earlier idx reg ok sc hsc along).trans after)
        (D.anchors.point (time i)))
    (h : SlotsTrack YU BU YW BW (passiveSigma σ q) τF freeW ρ
      (HU.endpoint.indexAt D ((HU.implicit_earlier idx reg ok sc hsc along).trans after) ∘ time)
      power budget γs)
    (τB : Fin (dU + 1) → Fin (dW + 1))
    (slots : SlotSamples (passiveSigma σ q) τF τB BW.point freeW ρ power budget
      (fun i => (YU i).value) (fun i => (YW i).value)) :
    ∃ (regW : Stage.Regular YW (τB ∘ idx))
      (okW : (Stage.solveWithRaws YW BW (τB ∘ idx) HW.ready regW).isSome)
      (sw : ℕ → ℕ) (strict : StrictMono sw)
      (alongW : RegimeAt (((Stage.solveWithRaws YW BW (τB ∘ idx) HW.ready regW).get okW).scalar 0).core
        (fun a => eraseGraphState (BW.point (sw a)))),
      (∀ o A, o + A ≤ budget → ∀ i,
        NearIn BW.point ρ power (frozenSlice freeW BW.point) o A
          (fun _ => (YW (τB (idx i))).value)
          (fun _ => (YU (idx i)).value ∘ select (passiveSigma σ q) τF) ∧
        GrowIn BW.point ρ power (frozenSlice freeW BW.point) o 0
          (fun _ => (YU (idx i)).value ∘ select (passiveSigma σ q) τF)) ∧
      SlotsTrack ((Stage.solveWithRaws YU BU idx HU.ready reg).get ok).scalar along.choose
        (HW.implicit (τB ∘ idx) regW okW sw strict alongW).endpoint.slots alongW.choose
        σ τF freeW (ρ ∘ sw) ((HU.implicit idx reg ok sc hsc along).endpoint.indexAt D after ∘
          time ∘ sw) power budget' γs ∧
      SlotSamples σ τF τB alongW.choose.point freeW (ρ ∘ sw) power budget'
        (fun i => (((Stage.solveWithRaws YU BU idx HU.ready reg).get ok).scalar i).value)
        (fun i => ((HW.implicit (τB ∘ idx) regW okW sw strict alongW).endpoint.slots i).value) ∧
      ∀ᶠ i in atTop, select σ τF (alongW.choose.point i) =
        (HU.implicit idx reg ok sc hsc along).endpoint.inputAt D after
          (D.anchors.point (time (sw i))) := by
  let U' := (HU.implicit idx reg ok sc hsc along).endpoint
  let JU := (Stage.solveWithRaws YU BU idx HU.ready reg).get ok
  let x (i : ℕ) := U'.inputAt D after (D.anchors.point (time i))
  have before := HU.implicit_earlier idx reg ok sc hsc along
  have eq : ∀ᶠ i in atTop, select (passiveSigma σ q) τF (BW.point i) = JU.input (x i) := by
    filter_upwards [aligned] with i hi
    rw [hi, Endpoint.inputAt_trans before after, HU.implicit_inputAt idx reg ok sc hsc along before]
    rfl
  have graph : ∀ᶠ i in atTop, ∀ j,
      (YU (idx j)).value (select (passiveSigma σ q) τF (BW.point i)) = 0 := by
    filter_upwards [eq] with i hi j
    rw [hi]
    exact JU.equations_zero (after.inside _ (D.anchors.admissible _)) j
  have factor : HU.endpoint.indexAt D (before.trans after) = sc ∘ U'.indexAt D after := by
    rw [Endpoint.indexAt_trans before after, HU.implicit_indexAt idx reg ok sc hsc along before]
  have next := (Endpoint.indexAt_strictMono after).tendsto_atTop.comp ht
  obtain ⟨regW, okW, sw, strict, alongW, fields, tracked, samples⟩ :=
    HU.slotsTrack_implicit HW systems idx reg ok sc along hσ hτF hbudget lim unit next
      (Eventually.of_forall fun i => congrFun factor (time i)) graph h τB slots
  refine ⟨regW, okW, sw, strict, alongW, fields, tracked, samples, ?_⟩
  filter_upwards [strict.tendsto_atTop.eventually eq] with i hi
  rw [alongW.choose_spec, select_eraseGraphState, hi]
  exact erase_graphInput (x (sw i)) _

#print axioms slotsTrack_implicit_along

end Hilbert16.CleanRoom.StageHistory

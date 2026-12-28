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
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.SolveRegular
import Hilbert16.CleanRoom.SolveStage
import Hilbert16.CleanRoom.SolveStageCore
import Hilbert16.CleanRoom.SolveTrackingRoom
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Replaying a regular solve at tracking points

The replay uses the slots selected by the preceding comparisons. Their
first jets give regularity, so the regular-system construction applies.
Along its subsequence the new anchors still track the center anchors.
The comparisons retain the chosen equations before the solve as well as
all slots of the two resulting charts.
Source: `05-elimination.tex:254–262,319–332,495–506,528–573`. -/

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

/-- Construct the lifted solve and propagate the comparisons. The
selected points lie on the center graph, and their tracked indices
factor through the subsequence used in the center solve. -/
theorem slotsTrack_implicit (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (systems : HW.RegularSystems)
    (idx : Fin q → Fin (dU + 1)) (reg : Stage.Regular YU idx)
    (ok : (Stage.solveWithRaws YU BU idx HU.ready reg).isSome)
    (sc : ℕ → ℕ) (along : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (BU.point (sc a))))
    {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW}
    (hσ : Function.Injective σ) (hτF : Function.Injective τF)
    {k₁ : ℕ} {freeW : Fin k₁ → Fin KW} {ρ : ℕ → ℝ} {s s' : ℕ → ℕ}
    {power budget budget' r : ℕ} {γs : Fin r → Space MU}
    (hbudget : budget' + power + 2 ≤ budget)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hs' : Tendsto s' atTop atTop) (factor : ∀ᶠ i in atTop, s i = sc (s' i))
    (graph : ∀ᶠ i in atTop, ∀ l,
      (YU (idx l)).value (select (passiveSigma σ q) τF (BW.point i)) = 0)
    (h : SlotsTrack YU BU YW BW (passiveSigma σ q) τF freeW ρ s power budget γs)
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
        σ τF freeW (ρ ∘ sw) (s' ∘ sw) power budget' γs ∧
      SlotSamples σ τF τB alongW.choose.point freeW (ρ ∘ sw) power budget'
        (fun i => (((Stage.solveWithRaws YU BU idx HU.ready reg).get ok).scalar i).value)
        (fun i => ((HW.implicit (τB ∘ idx) regW okW sw strict alongW).endpoint.slots i).value) := by
  obtain ⟨_, τM, track, roomW, roomU, _, mons⟩ := h
  have regW := HU.regular_of_slot_comparison HW reg hσ hτF τB track lim
    (unit.mono fun _ h => h.1) (roomU.centers (frozenSlice_anchor _ _) (unit.mono fun _ h => h.1))
    (fun i => (slots 1 1 (by omega) (idx i)).1)
  obtain ⟨_, okW, sw, strict, alongW⟩ := systems (τB ∘ idx) regW
  refine ⟨regW, okW, sw, strict, alongW, fun o A h i => slots o A h (idx i), ?_⟩
  let JW := (Stage.solveWithRaws YW BW (τB ∘ idx) HW.ready regW).get okW
  let JU := (Stage.solveWithRaws YU BU idx HU.ready reg).get ok
  have hsw := strict.tendsto_atTop
  have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
  refine slotsTrack_solve JW JU σ τF τB (fun _ => rfl) τM γs freeW BW track along.choose
    alongW.choose hsw (congrFun alongW.choose_spec) hbudget lim unit graph roomW roomU slots mons
    ?_ ?_ ?_
  · exact track.erase_select hsw (hs'.comp hsw) (hsw.eventually factor)
      along.choose_spec alongW.choose_spec
  · exact HW.roomIn_implicit (τB ∘ idx) regW okW sw strict alongW roomW
      (Eventually.of_forall (frozen_implicit_into freeW BW.point sw _ alongW.choose_spec)) unit'
  · exact RoomIn.solve_select JU BU track hsw alongW.choose_spec roomU unit'

#print axioms slotsTrack_implicit

end Hilbert16.CleanRoom.StageHistory

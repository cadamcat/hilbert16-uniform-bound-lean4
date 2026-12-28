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
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryGrowth
import Hilbert16.CleanRoom.PairedRead
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.TrackedRegime
/-! # The ordinary input comparison through a regular solve

For each ordinary component of the earlier center input map, the
tracking estimate bounds its derivatives and values. The implicit
graph comparison applies to this component and to the corresponding
lifted input. The actual history maps compose with the selected branches.
Source: `05-elimination.tex:241–245,264–269,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InputsNear

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e k₁ : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I J : Endpoint source}
  {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BW : PacketRegimeWitness (YW 0).core}

set_option maxHeartbeats 2500000 in
theorem implicit_step (HU : StageHistory source YU BU)
    (HW : StageHistory source YW BW) (old : J.Earlier HU.endpoint) (start : I.Earlier HW.endpoint)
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
    (σ : Fin NU ↪ Fin NW) (count : NW = NU + e)
    (base : ∀ i, bW (σ i) = bU i) (free : KW = KU)
    (f : Fin k₁ → Fin KW) {ρ : ℕ → ℝ} {pw budget budget' : ℕ}
    (lim : Tendsto (ρ ∘ I.indexAt HW.endpoint start) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < (ρ ∘ I.indexAt HW.endpoint start) i ∧
      (ρ ∘ I.indexAt HW.endpoint start) i ≤ 1)
    (reserve : budget' + pw + 3 ≤ budget) {s : ℕ → ℕ}
    (track : Tracks BU.point (Fin.append bU u)
      (fun i => select (passiveSigma σ q) (Fin.cast free.symm) (BW.point i)) s)
    (prior : InputsNear old start (HU.selectionWithUnknown HW σ count base free) proj f ρ pw budget)
    (zero : ∀ᶠ i in atTop, ∀ j, (YU (idx j)).value
      (select (passiveSigma σ q) (Fin.cast free.symm) (BW.point i)) = 0)
    (data :
      let width := ρ ∘ I.indexAt HW.endpoint start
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
    let after : CommonInputs (HU.implicit idx reg ok sc hsc along).endpoint
        (HW.implicit idxW regW okW sw hsw alongW).endpoint e := ⟨σ, count, base, free⟩
    InputsNear (old.trans (HU.implicit_earlier idx reg ok sc hsc along))
      (start.trans (HW.implicit_earlier idxW regW okW sw hsw alongW)) after proj f ρ pw budget' := by
  let JU := (Stage.solveWithRaws YU BU idx HU.ready reg).get ok
  let JW := (Stage.solveWithRaws YW BW idxW HW.ready regW).get okW
  let U' := (HU.implicit idx reg ok sc hsc along).endpoint
  let W' := (HW.implicit idxW regW okW sw hsw alongW).endpoint
  let before := HU.selectionWithUnknown HW σ count base free
  let after : CommonInputs U' W' e := ⟨σ, count, base, free⟩
  let width := ρ ∘ I.indexAt HW.endpoint start
  have pre : before.project = ⇑(select (passiveSigma σ q) (Fin.cast free.symm)) :=
    funext before.project_eq_select
  have post : after.project = ⇑(select σ (Fin.cast free.symm)) := funext after.project_eq_select
  have c := HU.implicit_earlier idx reg ok sc hsc along
  have w := HW.implicit_earlier idxW regW okW sw hsw alongW
  have hu : ∀ᶠ i in atTop, 0 < width (sw i) ∧ width (sw i) ≤ 1 :=
    hsw.tendsto_atTop.eventually unit
  obtain ⟨roomW, roomU, fields, solvedW, solvedU⟩ := data
  dsimp only
  intro o a h j
  let A' := max a (pw + 1)
  have above : pw < A' := Nat.lt_of_succ_le (le_max_right _ _)
  have enough : o + 2 + A' ≤ budget := by unfold A'; omega
  let fW := fun x => proj.project (I.inputAt HW.endpoint start x) (Fin.castAdd J.k j)
  let fU := fun x => J.inputAt HU.endpoint old x (Fin.castAdd J.k j)
  have read := prior o A' (by omega) j
  change NearIn BW.point width pw (frozenSlice f BW.point) o A' (fun _ => fW)
    (fun _ => fU ∘ before.project) at read
  rw [pre] at read
  have grow := old.grow_selected_ordinary (passiveSigma_injective σ.injective q)
    (Fin.cast_injective free.symm) (fun j => Fin.cast free (f j)) f
    (fun _ => Fin.ext rfl) track roomU unit (o + 2) j
  have near := paired_read_near JW JU σ (Fin.cast free.symm) f BW hsw.tendsto_atTop
    (congrFun alongW.choose_spec) above enough lim unit
    zero roomW roomU fields solvedW solvedU (fW := fW) (fU := fU) read grow
  have eqU : J.inputAt U' (old.trans c) = J.inputAt HU.endpoint old ∘ JU.input := by
    rw [Endpoint.inputAt_trans old c, HU.implicit_inputAt idx reg ok sc hsc along c]
    rfl
  have eqW : I.inputAt W' (start.trans w) = I.inputAt HW.endpoint start ∘ JW.input := by
    rw [Endpoint.inputAt_trans start w, HW.implicit_inputAt idxW regW okW sw hsw alongW w]
    rfl
  have clock : I.indexAt W' (start.trans w) = I.indexAt HW.endpoint start ∘ sw := by
    rw [Endpoint.indexAt_trans start w, HW.implicit_indexAt idxW regW okW sw hsw alongW w]
  rw [eqU, eqW, clock, post]
  exact near.of_le le_rfl (le_max_left _ _) hu

#print axioms implicit_step

end Hilbert16.CleanRoom.InputsNear

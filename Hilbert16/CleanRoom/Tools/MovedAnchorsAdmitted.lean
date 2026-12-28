import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveRoom
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ChartRoomOfTubes
import Hilbert16.CleanRoom.Tools.PlanRealization
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionTube
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
/-! # Moved anchors admitted along a history

Along every selection of the anchors of a stage, points moved by a vanishing
amount which fixes the original free inputs lie eventually in the real domain
of the stage, once every cut before it keeps such points. The first chart
contains the unit slice about its anchors. A selection reads later anchors, a
correction joins its offset to the move, a store restricts the room only away
from the anchors, a move keeps the free room, a solve keeps it near its
regimes, and a cut is the condition itself. A condition on the read free
inputs of the moved points may be carried along and strengthened.
Source: `04-calculus.tex:675–687,1121–1125`,
`05-elimination.tex:96–98,110–115,138–155,387–400,598–605,624–626`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The free inputs of a point, read by position. -/
def readFree {N K : ℕ} (x : Space (N + K)) : ℕ → ℝ := fun l => (InputPlace.free l).read x

/-- Two points with the same free inputs read the same free inputs. -/
theorem readFree_congr {N K N' : ℕ} (x : Space (N + K)) (y : Space (N' + K))
    (h : ∀ j : Fin K, x (Fin.natAdd N j) = y (Fin.natAdd N' j)) : readFree x = readFree y := by
  funext l
  show (if hl : l < K then x (Fin.natAdd N ⟨l, hl⟩) else 0) =
    (if hl : l < K then y (Fin.natAdd N' ⟨l, hl⟩) else 0)
  split_ifs with hl
  · exact h ⟨l, hl⟩
  · rfl

namespace Endpoint

/-- Along every selection of the anchors of the chart, every point moved by a
vanishing amount which fixes the original free inputs, whose read free inputs
satisfy `ret`, lies eventually in the real domain. -/
def AdmitsMoves (U : Endpoint source) (ret : (ℕ → ℝ) → Prop) : Prop :=
  ∀ c : ℕ → ℕ, StrictMono c → ∀ ζ : ℕ → Space (U.n + U.k), Tendsto ζ atTop (𝓝 0) →
    (∀ a i, ζ a (Fin.natAdd U.n (U.oldFree i)) = 0) →
    (∀ᶠ a in atTop, ret (readFree (U.anchors.point (c a) + ζ a))) →
    ∀ᶠ a in atTop, U.anchors.point (c a) + ζ a ∈ U.field.core.realDomain

/-- A cut keeps the moved points: those of the chart before it, admitted there,
whose read free inputs satisfy `ret`, have their free inputs in the cut. -/
def CutKeeps (U : Endpoint source) (W : Set (Space U.k)) (ret : (ℕ → ℝ) → Prop) : Prop :=
  ∀ c : ℕ → ℕ, StrictMono c → ∀ ζ : ℕ → Space (U.n + U.k), Tendsto ζ atTop (𝓝 0) →
    (∀ a i, ζ a (Fin.natAdd U.n (U.oldFree i)) = 0) →
    (∀ᶠ a in atTop, ret (readFree (U.anchors.point (c a) + ζ a))) →
    (∀ᶠ a in atTop, U.anchors.point (c a) + ζ a ∈ U.field.core.realDomain) →
    ∀ᶠ a in atTop, U.field.freeInput (U.anchors.point (c a) + ζ a) ∈ W

/-- The ordinary inputs of moved anchors approach the base. -/
theorem moved_ordinary_tendsto (U : Endpoint source) {c : ℕ → ℕ} (hc : StrictMono c)
    {ζ : ℕ → Space (U.n + U.k)} (small : Tendsto ζ atTop (𝓝 0)) :
    Tendsto (fun a => U.field.ordinaryInput (U.anchors.point (c a) + ζ a)) atTop (𝓝 U.b) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have h1 := tendsto_pi_nhds.mp (U.anchors.ordinary_converges.comp hc.tendsto_atTop) j
  have h2 := tendsto_pi_nhds.mp small (Fin.castAdd U.k j)
  have h3 := h1.add h2
  simp only [Function.comp_apply, Pi.zero_apply, add_zero] at h3
  exact h3

/-- The ordinary inputs of moved anchors lie eventually in the ordinary room. -/
theorem moved_ordinary (U : Endpoint source) {c : ℕ → ℕ} (hc : StrictMono c)
    {ζ : ℕ → Space (U.n + U.k)} (small : Tendsto ζ atTop (𝓝 0)) :
    ∀ᶠ a in atTop, U.field.ordinaryInput (U.anchors.point (c a) + ζ a) ∈ U.field.core.ordinaryDomain :=
  (U.moved_ordinary_tendsto hc small).eventually
    (U.field.core.ordinaryDomain_open.mem_nhds U.field.core.ordinary_contains)

/-- A vanishing move is eventually below one half on every free input. -/
theorem free_small {N K : ℕ} {ζ : ℕ → Space (N + K)} (small : Tendsto ζ atTop (𝓝 0)) :
    ∀ᶠ a in atTop, ∀ j : Fin K, |ζ a (Fin.natAdd N j)| < 1 / 2 := by
  apply eventually_all.mpr
  intro j
  have t := (tendsto_pi_nhds.mp small (Fin.natAdd N j)).abs
  rw [Pi.zero_apply, abs_zero] at t
  exact t.eventually (gt_mem_nhds (by norm_num))

/-- The free part of a move, with no ordinary part. -/
def freePart {N K N' : ℕ} (ζ : Space (N + K)) : Space (N' + K) :=
  Fin.append 0 (fun j => ζ (Fin.natAdd N j))

theorem freePart_tendsto {N K N' : ℕ} {ζ : ℕ → Space (N + K)} (small : Tendsto ζ atTop (𝓝 0)) :
    Tendsto (fun a => (freePart (N' := N') (ζ a) : Space (N' + K))) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun l => ?_
  induction l using Fin.addCases with
  | left i =>
    simp only [freePart, Fin.append_left, Pi.zero_apply]
    exact tendsto_const_nhds
  | right j =>
    simp only [freePart, Fin.append_right, Pi.zero_apply]
    exact (tendsto_pi_nhds.1 small) _

/-- The first chart admits every move which fixes the original free inputs. -/
theorem AdmitsMoves.of_first {U : Endpoint source} (h : U.path = []) (ret : (ℕ → ℝ) → Prop) :
    U.AdmitsMoves ret := by
  intro c hc ζ small fixed _
  have e : U.first = U := by
    unfold Endpoint.first
    rw [h]
  have sl : ∀ᶠ a in atTop, ∀ x : Space U.k, dist x (U.field.freeInput (U.anchors.point a)) < 1 →
      (∀ i, x (U.oldFree i) = U.field.freeInput (U.anchors.point a) (U.oldFree i)) →
      x ∈ U.field.core.freeDomain := by
    have s := U.firstSlice
    unfold Endpoint.FirstSlice at s
    have move : ∀ W : Endpoint source, W = U →
        (∀ᶠ a in atTop, ∀ x : Space W.k, dist x (W.field.freeInput (W.anchors.point a)) < 1 →
          (∀ i, x (W.oldFree i) = W.field.freeInput (W.anchors.point a) (W.oldFree i)) →
          x ∈ W.field.core.freeDomain) →
        ∀ᶠ a in atTop, ∀ x : Space U.k, dist x (U.field.freeInput (U.anchors.point a)) < 1 →
          (∀ i, x (U.oldFree i) = U.field.freeInput (U.anchors.point a) (U.oldFree i)) →
          x ∈ U.field.core.freeDomain := by
      rintro W rfl hW
      exact hW
    exact move _ e s
  filter_upwards [hc.tendsto_atTop.eventually sl, free_small small, U.moved_ordinary hc small]
    with a sla sh ordinary
  apply (U.field.core.real_domain_product _).mpr
  refine ⟨ordinary, sla _ ?_ ?_⟩
  · apply (dist_pi_lt_iff one_pos).mpr
    intro j
    rw [Real.dist_eq]
    change |(U.anchors.point (c a) + ζ a) (Fin.natAdd U.n j) - U.anchors.point (c a) (Fin.natAdd U.n j)| < 1
    rw [Pi.add_apply, add_sub_cancel_left]
    linarith [sh j]
  · intro i
    change (U.anchors.point (c a) + ζ a) (Fin.natAdd U.n (U.oldFree i)) =
      U.anchors.point (c a) (Fin.natAdd U.n (U.oldFree i))
    rw [Pi.add_apply, fixed, add_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- One operation keeps the admission of moved anchors, with a stronger
condition, when a cut keeps the moved points. -/
theorem AdmitsMoves.step {U V : Endpoint source} {i : Instruction} (act : ActualStep U V i)
    {ret ret' : (ℕ → ℝ) → Prop} (h : U.AdmitsMoves ret) (shrink : ∀ f, ret' f → ret f)
    (cut : ∀ (Uc : Set (Space U.n)) (Wc : Set (Space U.k)), i = .narrow Uc Wc → U.CutKeeps Wc ret') :
    V.AdmitsMoves ret' := by
  cases act with
  | select U s grows =>
    intro c hc ζ small fixed adm
    exact h (s ∘ c) (grows.comp hc) ζ small fixed (adm.mono fun _ ha => shrink _ ha)
  | adjust U offset small fixed ok =>
    intro c hc ζ hζ fixedζ adm
    let ζU : ℕ → Space (U.n + U.k) := fun a => ζ a
    have anchorsE : (U.adjustCoordinates offset small fixed ok).anchors.point =
        fun a => U.anchors.point a + offset a := ok.choose_spec
    have e : ∀ a, (U.adjustCoordinates offset small fixed ok).anchors.point (c a) + ζ a =
        U.anchors.point (c a) + (offset (c a) + ζU a) := by
      intro a
      rw [anchorsE]
      exact add_assoc _ _ _
    have small' : Tendsto (fun a => offset (c a) + ζU a) atTop (𝓝 0) := by
      have t := (small.comp hc.tendsto_atTop).add (show Tendsto ζU atTop (𝓝 0) from hζ)
      rw [add_zero] at t
      exact t
    have fixed' : ∀ a i, (offset (c a) + ζU a) (Fin.natAdd U.n (U.oldFree i)) = 0 := by
      intro a i
      have fz : ζU a (Fin.natAdd U.n (U.oldFree i)) = 0 := fixedζ a i
      rw [Pi.add_apply, fixed, fz, add_zero]
    have adm' : ∀ᶠ a in atTop, ret (readFree (U.anchors.point (c a) + (offset (c a) + ζU a))) := by
      filter_upwards [adm] with a ha
      have h1 := shrink _ ha
      rw [e a] at h1
      exact h1
    filter_upwards [h c hc _ small' fixed' adm'] with a ha
    rw [e a]
    exact ha
  | narrow _ Uc Wc cutc points =>
    intro c hc ζ hζ fixedζ adm
    let ζU : ℕ → Space (U.n + U.k) := fun a => ζ a
    have hζU : Tendsto ζU atTop (𝓝 0) := hζ
    have inE := h c hc ζU hζU fixedζ (adm.mono fun _ ha => shrink _ ha)
    have inW := cut Uc Wc rfl c hc ζU hζU fixedζ adm inE
    have ordU : ∀ᶠ a in atTop, U.field.ordinaryInput (U.anchors.point (c a) + ζU a) ∈ Uc :=
      (U.moved_ordinary_tendsto hc hζU).eventually ((cutc.choose 0).1.mem_nhds (cutc.choose 0).2.1)
    filter_upwards [inW, ordU] with a hw hu
    change U.anchors.point (c a) + ζU a ∈ productSet Uc Wc
    exact ⟨hu, hw⟩
  | move U M ok points =>
    intro c hc ζ hζ fixedζ adm
    let V := U.afterMove M ok points
    have anchorsE : V.anchors.point = M.sample U.k U.anchors.point := points.choose_spec
    have freeV : ∀ a (j : Fin U.k), V.anchors.point (c a) (Fin.natAdd V.n j) =
        U.anchors.point (c a) (Fin.natAdd U.n j) := by
      intro a j
      rw [anchorsE]
      exact M.free_sample U.anchors.point (c a) j
    let ζ' : ℕ → Space (U.n + U.k) := fun a => freePart (ζ a)
    have freeEq : ∀ a, V.field.freeInput (V.anchors.point (c a) + ζ a) =
        U.field.freeInput (U.anchors.point (c a) + ζ' a) := by
      intro a
      funext j
      simp only [RealPacketField.freeInput, ζ', freePart, Pi.add_apply, Fin.append_right]
      rw [freeV a j]
    have readEq : ∀ a, readFree (U.anchors.point (c a) + ζ' a) = readFree (V.anchors.point (c a) + ζ a) := by
      intro a
      apply readFree_congr
      intro j
      have := congrFun (freeEq a) j
      simp only [RealPacketField.freeInput] at this
      exact this.symm
    have fixed' : ∀ a i, ζ' a (Fin.natAdd U.n (U.oldFree i)) = 0 := by
      intro a i
      simp only [ζ', freePart, Fin.append_right]
      exact fixedζ a i
    have adm' : ∀ᶠ a in atTop, ret (readFree (U.anchors.point (c a) + ζ' a)) := by
      filter_upwards [adm] with a ha
      rw [readEq a]
      exact shrink _ ha
    filter_upwards [h c hc ζ' (freePart_tendsto hζ) fixed' adm', V.moved_ordinary hc hζ] with a ha ordinary
    apply (V.field.core.real_domain_product _).mpr
    refine ⟨ordinary, ?_⟩
    have free := ((U.field.core.real_domain_product _).mp ha).2
    change V.field.freeInput (V.anchors.point (c a) + ζ a) ∈ V.field.core.freeDomain
    rw [freeEq a]
    exact Move.freeDomain_subset (Y := U.slots) M ok free
  | @solve Tag M K l q d G cc u Y B H idx reg ok s strict along =>
    intro c hc ζ hζ fixedζ adm
    let V := (H.implicit idx reg ok s strict along).endpoint
    have anchorsE : V.anchors.point = fun a => eraseGraphState (B.point (s a)) := along.choose_spec
    have freeV : ∀ a (j : Fin K), V.anchors.point (c a) (Fin.natAdd V.n j) =
        H.endpoint.anchors.point (s (c a)) (Fin.natAdd H.endpoint.n j) := by
      intro a j
      rw [anchorsE]
      show eraseGraphState (B.point (s (c a))) (Fin.natAdd l j) = B.point (s (c a)) (Fin.natAdd (l + q) j)
      simp [eraseGraphState]
    let ζ' : ℕ → Space (H.endpoint.n + H.endpoint.k) := fun a => freePart (ζ a)
    have freeEq : ∀ a, V.field.freeInput (V.anchors.point (c a) + ζ a) =
        H.endpoint.field.freeInput (H.endpoint.anchors.point (s (c a)) + ζ' a) := by
      intro a
      funext j
      simp only [RealPacketField.freeInput, ζ', freePart, Pi.add_apply, Fin.append_right]
      rw [freeV a j]
    have readEq : ∀ a, readFree (H.endpoint.anchors.point ((s ∘ c) a) + ζ' a) =
        readFree (V.anchors.point (c a) + ζ a) := by
      intro a
      apply readFree_congr
      intro j
      have := congrFun (freeEq a) j
      simp only [RealPacketField.freeInput] at this
      exact this.symm
    have fixed' : ∀ a i, ζ' a (Fin.natAdd H.endpoint.n (H.endpoint.oldFree i)) = 0 := by
      intro a i
      simp only [ζ', freePart, Fin.append_right]
      exact fixedζ a i
    have adm' : ∀ᶠ a in atTop, ret (readFree (H.endpoint.anchors.point ((s ∘ c) a) + ζ' a)) := by
      filter_upwards [adm] with a ha
      rw [readEq a]
      exact shrink _ ha
    have hsc : StrictMono (s ∘ c) := strict.comp hc
    have inU := h (s ∘ c) hsc ζ' (freePart_tendsto hζ) fixed' adm'
    let S := (Stage.solveWithRaws Y B idx H.ready reg).get ok
    filter_upwards [inU, S.free_near (reindex B (s ∘ c) hsc) 1, free_small hζ,
      V.moved_ordinary hc hζ] with a ha near sh ordinary
    apply (V.field.core.real_domain_product _).mpr
    refine ⟨ordinary, ?_⟩
    have free := ((H.endpoint.field.core.real_domain_product _).mp ha).2
    change V.field.freeInput (V.anchors.point (c a) + ζ a) ∈ V.field.core.freeDomain
    rw [freeEq a]
    refine near _ free (fun j => ?_)
    show |(H.endpoint.anchors.point (s (c a)) + ζ' a) (Fin.natAdd H.endpoint.n j) -
      H.endpoint.anchors.point (s (c a)) (Fin.natAdd H.endpoint.n j)| ≤ 1
    rw [Pi.add_apply, add_sub_cancel_left]
    simp only [ζ', freePart, Fin.append_right]
    exact (sh j).le.trans (by norm_num)
  | absorb U f adm ok pos can =>
    intro c hc ζ hζ fixedζ admζ
    let V := (U.history.absorb f adm ok pos can).endpoint
    let ζU : ℕ → Space (U.n + U.k) := fun a => ζ a
    have hζU : Tendsto ζU atTop (𝓝 0) := hζ
    let N := (Stage.store_tail U.slots U.anchors f ok U.history.ready can).choose
    have hcN : StrictMono (fun a => c a + N) := fun _ _ hab => Nat.add_lt_add_right (hc hab) _
    have adm' : ∀ᶠ a in atTop, ret (readFree (U.anchors.point (c a + N) + ζU a)) := by
      filter_upwards [admζ] with a ha
      exact shrink _ ha
    have inU := h (fun a => c a + N) hcN ζU hζU fixedζ adm'
    have r := Stage.store_restriction U.slots U.anchors f ok U.history.ready can
    filter_upwards [inU, restriction_keeps_tube r (reindex U.anchors _ hcN) 1, free_small hζU,
      V.moved_ordinary hc hζ] with a ha near sh ordinary
    apply (V.field.core.real_domain_product _).mpr
    refine ⟨ordinary, ?_⟩
    have free := ((U.field.core.real_domain_product _).mp ha).2
    refine near _ free (fun j => ?_)
    change |(U.anchors.point (c a + N) + ζU a) (Fin.natAdd U.n j) - U.anchors.point (c a + N) (Fin.natAdd U.n j)| ≤ 1
    rw [Pi.add_apply, add_sub_cancel_left]
    exact (sh j).le.trans (by norm_num)

/-- Along a history whose cuts keep the moved points, every stage admits them,
with conditions which strengthen along the history. -/
theorem AdmitsMoves.atStep (I : Endpoint source) (ret : ℕ → (ℕ → ℝ) → Prop)
    (shrink : ∀ j f, ret (j+1) f → ret j f)
    (cuts : ∀ j < I.path.length, ∀ (Uc : Set (Space (I.atStep j).n)) (Wc : Set (Space (I.atStep j).k)),
      I.instructions[j]? = some (.narrow Uc Wc) → (I.atStep j).CutKeeps Wc (ret (j+1))) :
    ∀ j ≤ I.path.length, (I.atStep j).AdmitsMoves (ret j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact AdmitsMoves.of_first (List.eq_nil_of_length_eq_zero (I.atStep_path_length (Nat.zero_le _))) _
  | succ j ih =>
    intro hj
    have hj' : j < I.path.length := by omega
    have hjI : j < I.instructions.length := by simpa [Endpoint.instructions] using hj'
    obtain ⟨i, hi⟩ : ∃ i, I.instructions[j]? = some i := ⟨_, List.getElem?_eq_getElem hjI⟩
    have act := I.each_actual j i hi
    exact AdmitsMoves.step act (ih hj'.le) (shrink j) (fun Uc Wc e => cuts j hj' Uc Wc (by rw [hi, e]))

end Endpoint

#print axioms readFree_congr
#print axioms Endpoint.AdmitsMoves.of_first
#print axioms Endpoint.AdmitsMoves.step
#print axioms Endpoint.AdmitsMoves.atStep

end Hilbert16.CleanRoom

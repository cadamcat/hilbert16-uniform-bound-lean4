import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Family
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Properties
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
/-! # Same-path relations for polynomial histories -/

noncomputable section

namespace Hilbert16.PacketCalculus.PolyForwardFamilies

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}
  {A : PacketTuple C s} {evalMap : ∀ i, LooseEvaluationMap C (A.core i)}
  {p : PacketPolynomial s} {D : PacketData C}
  (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)

theorem successor
    (shift : ℝ) {K Y R : PacketRequest m n k b}
    (S_base : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant Y)
    (S : SelectedHistoryFamily (polyOrdinaryAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant R)
    (himage : S_base.ImageAlong PolyHistory.baseHistory S)
    (hR : R = (polyDemand A evalMap p D K).overlay Y)
    {K' Y' Z' : PacketRequest m n k b} (zeros' : ListsFixedZeros C K')
    (hPY' : ((map (A := A) (evalMap := evalMap) (p := p)).prepare
      (polyDemand A evalMap p D K')).Refines Y')
    (hPZ' : ((map (A := A) (evalMap := evalMap) (p := p)).prepare
      (polyDemand A evalMap p D K')).Refines Z')
    (hjoins' : Y'.retainedJoins = K'.retainedJoins)
    (S'_base : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant Y')
    (hg : S'_base.GrowthAt Z' D.uniform_forward_anchors.growthBound)
    (hsucc : S_base.Successor shift S'_base) :
    let S' := family reads zeros' hPY' hPZ' hjoins' S'_base hg
    S.Successor shift S' := by
  intro S' q
  obtain ⟨hpath_base, hanchor_base, hlift_base, hjoins_base⟩ := hsucc q
  let V := D.availability
  let M := map (A := A) (evalMap := evalMap) (p := p)
  let V' := polyOrdinaryAvailability A evalMap p D reads
  let hq : V'.History := S.history q
  have hbase_eq : hq.baseHistory = S_base.history q := himage.1 q

  have hpath1 : (S.family.test q).path = ((V'.state hq).family.test ()).path :=
    (selectedPath_eq_of_heq (S.request q) (S.tests q)).symm
  have hpath2 : ((V'.state hq).family.test ()).path =
      ((V.state (S_base.history q)).family.test ()).path :=
    congr_arg (fun h => ((V.state h).family.test ()).path) hbase_eq
  have hpath3 : ((V.state (S_base.history q)).family.test ()).path =
      (S_base.family.test q).path :=
    selectedPath_eq_of_heq (S_base.request q) (S_base.tests q)
  have hpath_S : (S.family.test q).path = (S_base.family.test q).path :=
    hpath1.trans (hpath2.trans hpath3)
  have hpath_S' : (S'.family.test q).path = (S'_base.family.test q).path := rfl

  have hval1 : (S.family.test q).ordinary.value = ((V'.state hq).family.test ()).ordinary.value :=
    (selectedOrdinaryValue_fn_eq_of_heq (S.request q) (S.tests q)).symm
  have hval2 : ((V'.state hq).family.test ()).ordinary.value =
      ((V.state (S_base.history q)).family.test ()).ordinary.value :=
    congr_arg (fun h => ((V.state h).family.test ()).ordinary.value) hbase_eq
  have hval3 : ((V.state (S_base.history q)).family.test ()).ordinary.value =
      (S_base.family.test q).ordinary.value :=
    selectedOrdinaryValue_fn_eq_of_heq (S_base.request q) (S_base.tests q)
  have hval_S : (S.family.test q).ordinary.value = (S_base.family.test q).ordinary.value :=
    hval1.trans (hval2.trans hval3)
  have hval_S' : (S'.family.test q).ordinary.value = (S'_base.family.test q).ordinary.value := rfl

  have hanchor1 : (S.family.test q).workingAnchor = ((V'.state hq).family.test ()).workingAnchor :=
    (selectedWorkingAnchor_eq_of_heq (S.request q) (S.tests q)).symm
  have hanchor2 : ((V'.state hq).family.test ()).workingAnchor =
      ((V.state (S_base.history q)).family.test ()).workingAnchor :=
    congr_arg (fun h => ((V.state h).family.test ()).workingAnchor) hbase_eq
  have hanchor3 : ((V.state (S_base.history q)).family.test ()).workingAnchor =
      (S_base.family.test q).workingAnchor :=
    selectedWorkingAnchor_eq_of_heq (S_base.request q) (S_base.tests q)
  have hanchor_S : (S.family.test q).workingAnchor = (S_base.family.test q).workingAnchor :=
    hanchor1.trans (hanchor2.trans hanchor3)
  have hanchor_S' : (S'.family.test q).workingAnchor = (S'_base.family.test q).workingAnchor := rfl

  have heps_S : ∀ j, (S.family.test q).geometry.epsilon j = (S_base.family.test q).geometry.epsilon j := by
    intro j
    have h1 : (S.family.test q).geometry.epsilon j = ((V'.state hq).family.test ()).geometry.epsilon j :=
      (selectedEpsilon_eq_of_heq (S.request q) (S.tests q) j).symm
    have h2 : ((V'.state hq).family.test ()).geometry.epsilon j =
        ((V.state (S_base.history q)).family.test ()).geometry.epsilon j :=
      congr_arg (fun h => ((V.state h).family.test ()).geometry.epsilon j) hbase_eq
    have h3 : ((V.state (S_base.history q)).family.test ()).geometry.epsilon j =
        (S_base.family.test q).geometry.epsilon j :=
      selectedEpsilon_eq_of_heq (S_base.request q) (S_base.tests q) j
    exact h1.trans (h2.trans h3)
  have heps_S' : ∀ j, (S'.family.test q).geometry.epsilon j = (S'_base.family.test q).geometry.epsilon j := fun _ => rfl

  have stateRoom (sign : Bool) (j : Fin m) :
      ((V'.state hq).family.test ()).geometry.room sign j =
        ((V.state hq.baseHistory).family.test ()).geometry.room sign j :=
    ((V.state hq.baseHistory).family.test ()).weaken_room_of_backstep
      (PacketRequest.overlay_refines_right ((M.refines _).trans hq.prep_refines)) rfl sign j
  have nextRoom (sign : Bool) (j : Fin m) :
      (S'.family.test q).geometry.room sign j = (S'_base.family.test q).geometry.room sign j :=
    (S'_base.family.test q).weaken_room_of_backstep
      (PacketRequest.overlay_refines_right ((M.refines _).trans hPY')) rfl sign j
  have hstart_S : ∀ sign j, ((S.family.test q).geometry.room sign j).start = ((S_base.family.test q).geometry.room sign j).start := by
    intro sign j
    have h1 : ((S.family.test q).geometry.room sign j).start = (((V'.state hq).family.test ()).geometry.room sign j).start :=
      (selectedRoomStart_eq_of_heq (S.request q) (S.tests q) sign j).symm
    have h2 : (((V'.state hq).family.test ()).geometry.room sign j).start =
        (((V.state (S_base.history q)).family.test ()).geometry.room sign j).start :=
      (congrArg BandRoom.start (stateRoom sign j)).trans
        (congr_arg (fun h => (((V.state h).family.test ()).geometry.room sign j).start) hbase_eq)
    have h3 : (((V.state (S_base.history q)).family.test ()).geometry.room sign j).start =
        ((S_base.family.test q).geometry.room sign j).start :=
      selectedRoomStart_eq_of_heq (S_base.request q) (S_base.tests q) sign j
    exact h1.trans (h2.trans h3)
  have hstart_S' : ∀ sign j, ((S'.family.test q).geometry.room sign j).start = ((S'_base.family.test q).geometry.room sign j).start :=
    fun sign j => congrArg BandRoom.start (nextRoom sign j)

  have hgood_S : ∀ sign j u, ((S.family.test q).geometry.room sign j).good u = ((S_base.family.test q).geometry.room sign j).good u := by
    intro sign j u
    have h1 : ((S.family.test q).geometry.room sign j).good u = (((V'.state hq).family.test ()).geometry.room sign j).good u :=
      (selectedRoomGood_eq_of_heq (S.request q) (S.tests q) sign j u).symm
    have h2 : (((V'.state hq).family.test ()).geometry.room sign j).good u =
        (((V.state (S_base.history q)).family.test ()).geometry.room sign j).good u :=
      congr_arg (fun h => (((V.state h).family.test ()).geometry.room sign j).good u) hbase_eq
    have h3 : (((V.state (S_base.history q)).family.test ()).geometry.room sign j).good u =
        ((S_base.family.test q).geometry.room sign j).good u :=
      selectedRoomGood_eq_of_heq (S_base.request q) (S_base.tests q) sign j u
    exact h1.trans (h2.trans h3)
  have hgood_S' : ∀ sign j u, ((S'.family.test q).geometry.room sign j).good u = ((S'_base.family.test q).geometry.room sign j).good u := fun _ _ _ => rfl

  have hcollar_S : ∀ sign j z, z ∈ ((S.family.test q).geometry.room sign j).collar ↔ z ∈ ((S_base.family.test q).geometry.room sign j).collar := by
    intro sign j z
    have h1 : z ∈ ((S.family.test q).geometry.room sign j).collar ↔ z ∈ (((V'.state hq).family.test ()).geometry.room sign j).collar :=
      (selectedRoomCollar_iff_of_heq (S.request q) (S.tests q) sign j z).symm
    have h2 : z ∈ (((V'.state hq).family.test ()).geometry.room sign j).collar ↔
        z ∈ (((V.state (S_base.history q)).family.test ()).geometry.room sign j).collar := by
      have heq := congr_arg (fun h => z ∈ (((V.state h).family.test ()).geometry.room sign j).collar) hbase_eq
      rw [stateRoom]
      exact iff_of_eq heq
    have h3 : z ∈ (((V.state (S_base.history q)).family.test ()).geometry.room sign j).collar ↔
        z ∈ ((S_base.family.test q).geometry.room sign j).collar :=
      selectedRoomCollar_iff_of_heq (S_base.request q) (S_base.tests q) sign j z
    exact h1.trans (h2.trans h3)
  have hcollar_S' : ∀ sign j z, z ∈ ((S'.family.test q).geometry.room sign j).collar ↔ z ∈ ((S'_base.family.test q).geometry.room sign j).collar :=
    fun sign j z => by rw [nextRoom]

  have hlift1 : (S.evaluation q).lift = ((V'.state hq).evaluation ()).lift := (S.lifts q).symm
  have hlift2 : ((V'.state hq).evaluation ()).lift =
      ((V.state (S_base.history q)).evaluation ()).lift := by
    change (M.evaluateOverlay hq.prep_refines ((V.state hq.baseHistory).evaluation ())).lift = _
    rw [M.evaluateOverlay_lift]
    exact congr_arg (fun h => ((V.state h).evaluation ()).lift) hbase_eq
  have hlift3 : ((V.state (S_base.history q)).evaluation ()).lift =
      (S_base.evaluation q).lift := S_base.lifts q
  have hlift_S : (S.evaluation q).lift = (S_base.evaluation q).lift :=
    hlift1.trans (hlift2.trans hlift3)
  have hlift_S' : (S'.evaluation q).lift = (S'_base.evaluation q).lift := by
    change (M.evaluateOverlay hPY' (S'_base.evaluation q)).lift = _
    rw [M.evaluateOverlay_lift]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact samePacketPath_of_path_and_val hpath_S hpath_S' hval_S hval_S' hpath_base
  · rw [hanchor_S', hanchor_S]
    exact hanchor_base
  · rw [hlift_S', hlift_S]
    exact hlift_base
  · intro sign j hj
    have hj_base : j ∈ Y.retainedJoins := by
      rw [hR] at hj
      exact hj
    obtain ⟨heps, hgood, hcollar⟩ := hjoins_base sign j hj_base
    refine ⟨?_, ?_, ?_⟩
    · rw [heps_S' j, heps_S j]
      exact heps
    · intro u hu' hu
      rw [hstart_S' sign j] at hu'
      rw [hstart_S sign j] at hu
      rw [hgood_S' sign j u, hgood_S sign j u]
      exact hgood u hu' hu
    · intro z hz hstart
      rw [hcollar_S' sign j z] at hz
      rw [hstart_S sign j] at hstart
      rw [hcollar_S sign j z]
      exact hcollar z hz hstart

end Hilbert16.PacketCalculus.PolyForwardFamilies

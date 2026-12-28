import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.CompleteInterpolationAllScales
import Hilbert16.Blueprint.Pending.CompleteOrdinaryAllScales
import Hilbert16.Blueprint.Pending.InterpolantDerivBound
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftStrip
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonPacketTest
import Hilbert16.FlagPaths.FamilyCapControl
/-! # One controlled family of old tests at the broad comparison targets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {R : PacketRequest m n k b} {R' : PacketRequest m (n + q) k (Fin.append b u)}
  {Q : OrdinaryInterpolationRequest (n + q) (Fin.append b u)} {S : OrdinaryInterpolationScheme Q}
  {ι : Type} {I : OrdinaryInterpolationFamilyInput S ι}

private theorem background_cast_read {N L : ℕ} (h : N = L) (B : ControlledBackground N) :
    let C : ControlledBackground L := h ▸ B
    C.domain = B.domain ∧ C.value = B.value ∧ C.reference = B.reference ∧ C.constant = B.constant := by
  subst L
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- All the specified interpolants share the original path and angular
controls of their family. Positive jets, ordinary drift and return
times are those of the selected new ordinary functions. The old
background comparison order is preserved. The common cap estimates
pass to the new tests when their windows start no earlier.
Source: `04-calculus.tex:46–77,751–786,847–855`. -/
def comparisonPacketFamily (A : ControlledPacketTests F b R ι) (U : ControlledOrdinaryInterpolants I)
    (room : Q.room.larger ⊆ R'.ordinary.larger)
    (wide : ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → |z.im| < Q.width)
    (order : ∀ i, R'.jetOrder + R'.taylorOrder ≤ (A.test i).geometry.jetOrder)
    (side : ∀ i, R'.minimumSideWeight ≤ (A.test i).geometry.sideWeight)
    (joins : ∀ i j, (A.test i).geometry.epsilon j ≤ R'.maximumJoinEpsilon j)
    (after : ∀ i, (A.test i).path.anchor ≤ (I.datum i).anchor)
    (backstep : R'.backstep ≤ Q.backstep)
    (pathBack : ∀ i, (A.test i).path.start ≤ (I.datum i).anchor - R'.backstep)
    (roomBack : ∀ i sign j, ((A.test i).geometry.room sign j).start < (I.datum i).anchor - R'.backstep)
    (window : ∀ i, (A.test i).workingAnchor - R.backstep ≤ (I.datum i).anchor - R'.backstep)
    (taylor : R.taylorOrder = R'.taylorOrder) : ControlledPacketTests F (Fin.append b u) R' ι := by
  classical
  let existence := complete_ordinary_source_family_all_scales U R'.jetOrder
  let V := existence.choose
  let J := existence.choose_spec.choose
  have pos := existence.choose_spec.choose_spec.1
  have selected := existence.choose_spec.choose_spec.2.1
  have bound := existence.choose_spec.choose_spec.2.2
  let tests := fun i => comparisonPacketTest (A.test i) U i room (wide i) (order i) (side i)
    (joins i) (after i) backstep (pathBack i) (roomBack i)
  have sub (i : ι) (sign : Bool) (j : Fin m) :
      ((tests i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain :=
    fun _ hz => (A.test i).geometry.restrictStart_domain_subset _
      (((A.test i).geometry.common_start sign j).symm.trans_le (roomBack i sign j).le) hz
  have strip (i : ι) (z : ℂ) (_ : (tests i).geometry.commonStart < z.re)
      (_ : (tests i).workingAnchor - R'.backstep ≤ z.re)
      (hz : |z.im| < (tests i).ordinary.halfWidth) : z ∈ (tests i).ordinary.domain := by
    change z ∈ (U.selected i).test.domain
    change |z.im| < (U.selected i).test.halfWidth at hz
    rwa [(U.selected i).domain, ← (U.selected i).width]
  have width (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((tests i).geometry.room sign j).domain) : |z.im| < (tests i).ordinary.halfWidth := by
    change |z.im| < (U.selected i).test.halfWidth
    rw [(U.selected i).width]
    exact wide i sign j z (sub i sign j hz)
  have derivative (i : ι) (z : ℂ) (hz : z ∈ (tests i).ordinary.domain) :
      ‖deriv (tests i).ordinary.value z‖ ≤ S.constant * S.radius := U.deriv_le i z hz
  let background := fun i sign j l =>
    (taylor ▸ A.backgroundControl i sign j l : ControlledBackground R'.taylorOrder)
  have read i sign j l := background_cast_read taylor (A.backgroundControl i sign j l)
  exact {
    test := tests
    ordinary_forward_strip := strip
    ordinary_room_width := width
    startFloor := A.startFloor
    start_floor := fun i sign j hj => (A.start_floor i sign j hj).trans (roomBack i sign j).le
    anchorFloor := A.anchorFloor
    anchor_floor := A.anchor_floor
    polylogBound := A.polylogBound
    polylog_bound := A.polylog_bound
    bufferBound := A.bufferBound
    buffer_bound := A.buffer_bound
    free_rules := A.free_rules
    commonBound := max J A.commonBound
    commonBound_positive := pos.trans_le (le_max_left _ _)
    smallJets := fun _ => ⟨V.smallJetModulus, V.modulus_nonnegative, V.modulus_zero⟩
    threshold := A.threshold
    logarithm_comparisons := A.logarithm_comparisons
    speed_comparisons := A.speed_comparisons
    gap_comparisons := A.gap_comparisons
    speed_gap_comparisons := A.speed_gap_comparisons
    comparisons_diverge := A.comparisons_diverge
    ordinary_jet_bound := by
      intro i j a ha w _ _
      have h := bound i j a ha w
      rw [selected i] at h
      exact h.trans (le_max_left _ _)
    positive_jet_small := by
      intro _ i j a ha horder w hw _ _
      have h := V.jet_bound i j a ha horder w
      rw [selected i] at h
      exact h hw
    backgroundControl := background
    background_domain := by
      intro i sign j l
      rw [show (background i sign j l).domain = _ from (read i sign j l).1]
      exact fun _ hz => A.room_subset_background_domain i sign j l (sub i sign j hz.1)
    background_value := by
      intro i sign j l
      rw [show (background i sign j l).value = _ from (read i sign j l).2.1]
      exact (A.background_value i sign j l).mono (sub i sign j)
    background_reference := by
      intro i sign j l w
      rw [show (background i sign j l).reference = _ from (read i sign j l).2.2.1]
      exact A.background_reference i sign j l w
    background_bound := by
      intro i sign j l
      rw [show (background i sign j l).constant = _ from (read i sign j l).2.2.2]
      exact (A.background_bound i sign j l).trans (le_max_right _ _)
    geometry_bound := fun i => (A.geometry_bound i).trans (le_max_right _ _)
    geometry_error := A.geometry_error
    geometry_error_bound := fun i v hv => A.geometry_error_bound i v ((window i).trans hv)
    individual_return := by
      intro W openW baseW i
      obtain ⟨a, holds⟩ := V.individual_return W openW baseW i
      refine ⟨a, fun w hw => ?_⟩
      have h := holds w hw
      rw [selected i] at h
      exact h
    ordinary_room_growth := OrdinaryRoomGrowth.of_deriv_bound tests A.threshold A.bufferBound
      A.buffer_bound (S.constant * S.radius)
      (fun i sign j z hz _ _ => derivative i z ((tests i).room_ordinary_range hz).1)
    ordinary_room_drift := OrdinaryRoomDrift.of_strip_deriv tests (S.constant * S.radius)
      strip width (fun i z hz _ _ => derivative i z hz)
    ordinary_derivative_taylor := by
      let rooms := fun i sign j => ((tests i).geometry.room sign j).domain
      have higher := selectedInterpolants_ordinaryDerivativeTaylor U R'.taylorOrder rooms
        (fun i _ _ _ point => ((tests i).room_ordinary_range point).1)
      exact higher.restrict id (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => Set.Subset.rfl) le_rfl
    cap_control := A.cap_control.reindex id (fun _ => rfl) window
  }

#print axioms comparisonPacketFamily

end Hilbert16.CleanRoom

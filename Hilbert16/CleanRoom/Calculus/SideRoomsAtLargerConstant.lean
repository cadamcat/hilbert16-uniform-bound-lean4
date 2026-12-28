import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryWithRooms
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedStateContinueRetained
/-! # Side rooms at a larger common geometry constant -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Hilbert16.Blueprint
open private AngularGeometry.enlargeConstant from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedStateContinueRetained

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

private def BandRoom.shrinkAboveSide {sign : Bool} (T : BandRoom sign) (r : ℝ)
    (positive : 0 < r) (small : r ≤ 1) : BandRoom sign where
  start := T.start
  lower := T.lower
  good := T.good
  side := T.side
  upper := fun u => T.side u + r * (T.upper u - T.side u)
  collarWidth := T.collarWidth
  sideWidth := fun u => r * T.sideWidth u
  continuous_lower := T.continuous_lower
  continuous_good := T.continuous_good
  continuous_side := T.continuous_side
  continuous_upper := T.continuous_side.add
    (continuous_const.mul (T.continuous_upper.sub T.continuous_side))
  smooth_good := T.smooth_good
  collar_positive := T.collar_positive
  side_positive := fun u start => mul_pos positive (T.side_positive u start)
  collar_small := T.collar_small
  ordered := by
    intro u start
    obtain ⟨below, middle, above⟩ := T.ordered u start
    have width := (T.side_positive u start).le
    have shrunk : r * T.sideWidth u ≤ T.sideWidth u := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right small width
    have upper := mul_lt_mul_of_pos_left (show T.sideWidth u < T.upper u - T.side u by linarith) positive
    exact ⟨below, by linarith, by linarith⟩

private theorem BandRoom.shrinkAboveSide_domain_subset {sign : Bool}
    (T : BandRoom sign) (r : ℝ) (positive : 0 < r) (small : r ≤ 1) :
    (BandRoom.shrinkAboveSide T r positive small).domain ⊆ T.domain := by
  intro z hz
  have above := (T.ordered z.re hz.1).2.2
  have upper : T.side z.re ≤ T.upper z.re := by linarith [T.side_positive z.re hz.1]
  have scale := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr upper)
  refine ⟨hz.1, hz.2.1, ?_⟩
  have height := hz.2.2
  change signedHeight sign z < T.side z.re + r * (T.upper z.re - T.side z.re) at height
  linarith

private theorem BandRoom.shrinkAboveSide_upper {sign : Bool}
    (T : BandRoom sign) (r : ℝ) (positive : 0 < r) (small : r ≤ 1) {u : ℝ} (start : T.start < u) :
    T.side u < (BandRoom.shrinkAboveSide T r positive small).upper u := by
  change _ < T.side u + r * (T.upper u - T.side u)
  have above := (T.ordered u start).2.2
  have width := T.side_positive u start
  linarith [mul_pos positive (show 0 < T.upper u - T.side u by linarith)]

/-- Raise the common geometry constant by reducing the outward side
widths in proportion. The original good and side contours, entering
boundaries and collars stay fixed.
Source: 02-flags.tex:581–630; 03-separation.tex:106–112,142–172. -/
theorem AngularGeometry.enlargeConstant_retainingSide (G : AngularGeometry P)
    (M : ℝ) (larger : G.constant ≤ M) :
    ∃ B : AngularGeometry P,
      B.sideDefining = G.sideDefining ∧ B.constant = M ∧ B.commonStart = G.commonStart ∧ B.determination = G.determination ∧
      B.sideWeight = G.sideWeight ∧ B.sidePower = G.sidePower ∧ B.epsilon = G.epsilon ∧
      B.error = G.error ∧ B.jetOrder = G.jetOrder ∧ B.polylogPower = G.polylogPower ∧
      B.bufferPower = G.bufferPower ∧
      (∀ sign j, (B.room sign j).domain ⊆ (G.room sign j).domain) ∧
      ∀ sign j, (B.room sign j).lower = (G.room sign j).lower ∧
        (B.room sign j).good = (G.room sign j).good ∧ (B.room sign j).side = (G.room sign j).side ∧
        (B.room sign j).collarWidth = (G.room sign j).collarWidth ∧
        (∀ u, (B.room sign j).sideWidth u = G.constant / M * (G.room sign j).sideWidth u) ∧
        (∀ u, (B.room sign j).upper u = (G.room sign j).side u +
          (G.constant / M) * ((G.room sign j).upper u - (G.room sign j).side u)) := by
  have positive : 0 < M := G.constant_positive.trans_le larger
  let r := G.constant / M
  have ratio : 0 < r := div_pos G.constant_positive positive
  have small : r ≤ 1 := (div_le_one positive).mpr larger
  let H := AngularGeometry.enlargeConstant G M larger
  let room (sign : Bool) (j : Fin m) := BandRoom.shrinkAboveSide (G.room sign j) r ratio small
  have inside (sign : Bool) (j : Fin m) : (room sign j).domain ⊆ (G.room sign j).domain :=
    BandRoom.shrinkAboveSide_domain_subset (G.room sign j) r ratio small
  have belowUpper (sign : Bool) (j : Fin m) {u : ℝ} (start : (G.room sign j).start < u) :
      (G.room sign j).side u < (room sign j).upper u :=
    BandRoom.shrinkAboveSide_upper (G.room sign j) r ratio small start
  have nested (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (u : ℝ) (start : G.commonStart < u) :
      (G.room sign j).side u < (room sign ⟨j.val + 1, hj⟩).upper u := by
    have separated := G.contours_nested sign j hj u start
    have here : (G.room sign j).start < u := (G.common_start sign j).trans_lt start
    have next : (G.room sign ⟨j.val + 1, hj⟩).start < u :=
      (G.common_start sign ⟨j.val + 1, hj⟩).trans_lt start
    have ordered := (G.room sign ⟨j.val + 1, hj⟩).ordered u next
    have firstWidth := (G.room sign j).side_positive u here
    have nextWidth := (G.room sign ⟨j.val + 1, hj⟩).side_positive u next
    have collar := (G.room sign ⟨j.val + 1, hj⟩).collar_positive u next
    linarith [belowUpper sign ⟨j.val + 1, hj⟩ next, ordered.2.1]
  have widthUpper (sign : Bool) (j : Fin m) (u : ℝ) (past : G.commonStart < u) :
      (room sign j).sideWidth u ≤ (G.room sign j).sideWidth u := by
    have start : (G.room sign j).start < u := (G.common_start sign j).trans_lt past
    have width := ((G.room sign j).side_positive u start).le
    change r * (G.room sign j).sideWidth u ≤ (G.room sign j).sideWidth u
    simpa only [one_mul] using mul_le_mul_of_nonneg_right small width
  have widthLower (sign : Bool) (j : Fin m) (u : ℝ) (past : G.commonStart < u) :
      1 / (M * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower) ≤ (room sign j).sideWidth u := by
    have start : (G.room sign j).start < u := (G.common_start sign j).trans_lt past
    have rate := G.rates_positive sign j u start
    have ref := G.reference_positive sign j j u start
    have base : 0 < 1 + P.referenceLog j u := by linarith
    have h := mul_le_mul_of_nonneg_left (G.side_width_lower sign j u start) ratio.le
    change 1 / (M * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower) ≤
      r * (G.room sign j).sideWidth u
    convert h using 1
    dsimp [r]
    field_simp [ne_of_gt positive, ne_of_gt G.constant_positive, ne_of_gt rate, ne_of_gt base]
  have entering (sign : Bool) (j : Fin m) (positiveIndex : 0 < j.val) :
      (room sign ⟨j.val - 1, by omega⟩).collar ⊆ (room sign j).domain := by
    intro z hz
    let prev : Fin m := ⟨j.val - 1, by omega⟩
    have old : z ∈ (G.room sign prev).collar := ⟨inside sign prev hz.1, hz.2⟩
    have incident := G.entering_overlap sign j positiveIndex old
    refine ⟨incident.1, incident.2.1, ?_⟩
    have prevBound := ((G.room sign prev).ordered z.re old.1.1).2.1
    have width := (G.room sign prev).side_positive z.re old.1.1
    have height := (abs_lt.mp old.2).2
    have follows : prev.val + 1 < m := by dsimp [prev]; omega
    have next : (⟨prev.val + 1, follows⟩ : Fin m) = j := by apply Fin.ext; dsimp [prev]; omega
    have past : G.commonStart < z.re := G.common_start sign prev ▸ old.1.1
    have upper := nested sign prev follows z.re past
    rw [next] at upper
    linarith
  have fringe (sign : Bool) (j : Fin m) (follows : j.val + 1 < m) :
      (room sign j).fringe ⊆ (room sign ⟨j.val + 1, follows⟩).domain := by
    intro z hz
    have old : z ∈ (G.room sign j).fringe := ⟨inside sign j hz.1, hz.2.1, hz.2.2⟩
    have incident := G.fringe_overlap sign j follows old
    have past : G.commonStart < z.re := G.common_start sign j ▸ old.1.1
    exact ⟨incident.1, incident.2.1, old.2.2.trans_lt (nested sign j follows z.re past)⟩
  have ray (j : Fin m) (root : j.val = 0) (sign : Bool) (u : ℝ) (past : G.commonStart < u) :
      (u : ℂ) ∈ (room sign j).domain := by
    have start : (G.room sign j).start < u := (G.common_start sign j).trans_lt past
    have old := G.root_ray j root sign u start
    refine ⟨old.1, old.2.1, ?_⟩
    have good := (G.room sign j).collar_small u start
    have order := (G.room sign j).ordered u start
    have widths := (G.room sign j).collar_positive u start
    have other := (G.room sign j).side_positive u start
    have height : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
    rw [Complex.ofReal_re, height]
    linarith [belowUpper sign j start, good.1, order.2.1]
  obtain ⟨B, defining, rooms, start, det, side, power, angle, constant, error, order, logPower, buffer⟩ :=
    AngularGeometry.exists_withRooms_retainingSide H room G.bufferPower le_rfl G.common_start (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) inside widthUpper widthLower G.entering_boundary entering fringe ray G.first_lower
  refine ⟨B, defining, constant, start, det, side, power, angle, error, order, logPower, buffer,
      fun sign j => rooms.symm ▸ inside sign j, ?_⟩
  rw [rooms]
  exact fun _ _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- Raise the geometry constant by reducing the outward side widths. -/
theorem AngularGeometry.enlargeConstant_with_side_rooms (G : AngularGeometry P)
    (M : ℝ) (larger : G.constant ≤ M) :
    ∃ B : AngularGeometry P,
      B.constant = M ∧ B.commonStart = G.commonStart ∧ B.determination = G.determination ∧
      B.sideWeight = G.sideWeight ∧ B.sidePower = G.sidePower ∧ B.epsilon = G.epsilon ∧
      B.error = G.error ∧ B.jetOrder = G.jetOrder ∧ B.polylogPower = G.polylogPower ∧
      B.bufferPower = G.bufferPower ∧
      (∀ sign j, (B.room sign j).domain ⊆ (G.room sign j).domain) ∧
      ∀ sign j, (B.room sign j).lower = (G.room sign j).lower ∧
        (B.room sign j).good = (G.room sign j).good ∧ (B.room sign j).side = (G.room sign j).side ∧
        (B.room sign j).collarWidth = (G.room sign j).collarWidth ∧
        (∀ u, (B.room sign j).sideWidth u = G.constant / M * (G.room sign j).sideWidth u) ∧
        (∀ u, (B.room sign j).upper u = (G.room sign j).side u +
          (G.constant / M) * ((G.room sign j).upper u - (G.room sign j).side u)) := by
  obtain ⟨B, _, kept⟩ := AngularGeometry.enlargeConstant_retainingSide G M larger
  exact ⟨B, kept⟩

#print axioms AngularGeometry.enlargeConstant_retainingSide
#print axioms AngularGeometry.enlargeConstant_with_side_rooms

end Hilbert16.OneRateLayers.PathSupply

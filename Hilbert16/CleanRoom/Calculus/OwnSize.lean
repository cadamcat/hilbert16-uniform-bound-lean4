import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ScaleLoss
import Hilbert16.RequestRooms.AngularRooms
/-! # The size of a band at a point

The size of a band at a point is its own scale, with the exceptional constant off the fringe. Far out it is at least one, and it
is small against the cost of every cutoff which the band admits. So an exponential of a multiple of the size is absorbed by the
defects of the band, at half of their precision.
Source: `03-separation.tex:149–158,174–205`; `04-calculus.tex:46–77,95–127,407–489`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.Series

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

open Classical in
/-- The own scale at a point, with the exceptional constant off the fringe. Source: `03-separation.tex:149–172`. -/
def ownSize (T : PacketTest F n b R) (sign : Bool) (j : Fin m) (z : ℂ) : ℝ :=
  ((T.geometry.determination sign j).scale j z).re + if z ∈ (T.geometry.room sign j).fringe then 0 else T.path.enteringExceptional j

theorem ownSize_fringe (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ} (h : z ∈ (T.geometry.room sign j).fringe) :
    ownSize T sign j z = ((T.geometry.determination sign j).scale j z).re := by
  classical
  rw [ownSize, ite_eq_left h, add_zero]

theorem scale_le_ownSize (T : PacketTest F n b R) (sign : Bool) (j : Fin m) (z : ℂ) :
    ((T.geometry.determination sign j).scale j z).re ≤ ownSize T sign j z := by
  classical
  rw [ownSize]
  split_ifs
  · exact (add_zero _).ge
  · exact le_add_of_nonneg_right (enteringExceptional_nonneg T.path j)

theorem ownSize_le (T : PacketTest F n b R) (sign : Bool) (j : Fin m) (z : ℂ) {c : ℝ} (c0 : 0 ≤ c) :
    c * ownSize T sign j z ≤ growthSize (T.geometry.determination sign j) j c z := by
  classical
  unfold growthSize ownSize
  rw [mul_add]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ c0)
  split_ifs
  · exact enteringExceptional_nonneg T.path j
  · exact le_rfl

/-- A collar and a fringe lie below the side. -/
theorem ownerRegion_below (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {r : PacketRegion} {z : ℂ} (h : z ∈ T.ownerRegion sign j r) :
    z ∈ (T.geometry.room sign j).belowSide := by
  cases r with
  | band => exact h
  | fringe => exact BandRoom.fringe_subset_belowSide _ h
  | collar =>
    have room := (T.geometry.room sign j).ordered z.re h.1.1
    have width := (T.geometry.room sign j).side_positive z.re h.1.1
    exact ⟨h.1, by linarith [(abs_lt.mp h.2).2, room.2.1]⟩

/-- The fringe and the collar of a band lie below the side of the next band. Source: `02-flags.tex:581–612`. -/
theorem fringe_below_next (T : PacketTest F n b R) {sign : Bool} {j : Fin m} (next : j.val + 1 < m) {z : ℂ}
    (h : z ∈ (T.geometry.room sign j).fringe) : z ∈ (T.geometry.room sign ⟨j.val + 1, next⟩).belowSide := by
  have inside := T.geometry.fringe_overlap sign j next h
  have after : T.geometry.commonStart < z.re := (T.geometry.common_start sign j).symm.trans_lt h.1.1
  have nested := T.geometry.contours_nested sign j next z.re after
  have own := (T.geometry.room sign j).side_positive z.re h.1.1
  have order := (T.geometry.room sign ⟨j.val + 1, next⟩).ordered z.re inside.1
  have width := (T.geometry.room sign ⟨j.val + 1, next⟩).side_positive z.re inside.1
  have collar := (T.geometry.room sign ⟨j.val + 1, next⟩).collar_positive z.re inside.1
  exact ⟨inside, by linarith [h.2.2, order.2.1]⟩

theorem collar_subset_fringe (T : PacketTest F n b R) (sign : Bool) (j : Fin m) :
    (T.geometry.room sign j).collar ⊆ (T.geometry.room sign j).fringe := fun z h => by
  have room := (T.geometry.room sign j).ordered z.re h.1.1
  have width := (T.geometry.room sign j).side_positive z.re h.1.1
  exact ⟨h.1, by linarith [(abs_lt.mp h.2).1], by linarith [(abs_lt.mp h.2).2, room.2.1]⟩

variable (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) (order : m + 3 ≤ R.taylorOrder)

include rooms

/-- Far out the size of a band is at least one. Source: `02-flags.tex:602–612`; `04-calculus.tex:46–57`. -/
theorem exists_ownSize_large (M : ℝ) : ∃ L, ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → Far (A.test i).path L z.re →
    M ≤ (((A.test i).geometry.determination sign j).scale j z).re ∧ M ≤ ownSize (A.test i) sign j z := by
  obtain ⟨L₁, own⟩ := exists_own_scale A rooms
  obtain ⟨L₂, error⟩ := exists_error A (ε := 1) one_pos
  refine ⟨max L₁ (max L₂ (2 * |M| + 2)), fun i sign j z hz far => ?_⟩
  have h := own i sign j z hz (far.mono (le_max_left _ _)) j le_rfl
  have e := error i sign j z hz (far.mono ((le_max_left _ _).trans (le_max_right _ _)))
  have real := (abs_le.mp ((A.test i).geometry.angular_real sign j j z le_rfl hz)).1
  have log := (far.mono ((le_max_right _ _).trans (le_max_right _ _)) : Far _ (2 * |M| + 2) _).log j
  have size : (((A.test i).geometry.determination sign j).logarithm j z).re ≤
      logPlusNorm (((A.test i).geometry.determination sign j).scale j z) := by
    have value : ‖((A.test i).geometry.determination sign j).scale j z‖ =
        Real.exp (((A.test i).geometry.determination sign j).logarithm j z).re := Complex.norm_exp _
    refine (Real.le_log_iff_exp_le (zero_lt_one.trans_le (le_max_left _ _))).mpr ?_
    rw [← value]
    exact le_max_right _ _
  have positive := abs_nonneg (((A.test i).geometry.determination sign j).scale j z).re
  have big : M ≤ (((A.test i).geometry.determination sign j).scale j z).re := by
    have := le_abs_self M
    linarith
  exact ⟨big, big.trans (scale_le_ownSize _ _ _ _)⟩

include order

/-- Far out the defects of a band absorb every exponential of a multiple of its size, at half of the precision.
Source: `03-separation.tex:174–205`; `04-calculus.tex:101–127,407–489`. -/
theorem exists_absorption {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) :
    ∃ L C, 0 < C ∧ ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → Far (A.test i).path L z.re →
      Real.exp (c * ownSize (A.test i) sign j z) * defectSize ((A.test i).geometry.determination sign j) j p z ≤
        C * defectSize ((A.test i).geometry.determination sign j) j (p / 2) z := by
  classical
  let δ := p / (4 * (c + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have small : c * (2 * δ) ≤ p / 2 := by
    have : 2 * δ = p / (2 * (c + 1)) := by
      dsimp only [δ]
      field_simp
      ring
    rw [this, mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  obtain ⟨L₁, scales⟩ := exists_scale_loss A rooms order hδ
  obtain ⟨L₂, K, K0, exceptional⟩ := exists_exceptional_loss A rooms order hδ
  refine ⟨max L₁ L₂, Real.exp (c * (1 + K)), Real.exp_pos _, fun i sign j z below far => ?_⟩
  have hz := BandRoom.belowSide_subset_domain _ below
  unfold defectSize
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have h := mem_admissible.mp hx
  have cost0 := cutoffCost_nonneg (A.test i).geometry hz x.1 h.cosine
  have scale := scales x.1 h.dependent i sign j z h.earlier h.children hz (far.mono (le_max_left _ _)) x.2 h.cosine sign j j le_rfl hz
  have logPos : 0 ≤ logPlusNorm (((A.test i).geometry.determination sign j).scale j z) := Real.log_nonneg (le_max_left _ _)
  have own : ownSize (A.test i) sign j z ≤ 2 * δ * cutoffCost ((A.test i).geometry.determination sign j) x.1 x.2 z + (1 + K) := by
    have re := le_abs_self (((A.test i).geometry.determination sign j).scale j z).re
    have pos : 0 ≤ δ * cutoffCost ((A.test i).geometry.determination sign j) x.1 x.2 z := mul_nonneg hδ.le cost0
    unfold ownSize
    split_ifs with fringe
    · linarith
    · have := exceptional i sign j x.1 x.2 z h hz (far.mono (le_max_right _ _)) sign j below fringe
      linarith
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_left own hc
  have := mul_le_mul_of_nonneg_right small cost0
  linarith

#print axioms exists_ownSize_large
#print axioms exists_absorption

end Hilbert16.CleanRoom.ScaleLoss

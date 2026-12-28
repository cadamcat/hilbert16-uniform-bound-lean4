import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.ComplexJets
import Hilbert16.ImplicitRoots.Contraction
import Hilbert16.ImplicitRoots.Frames
/-! # A small map with a bounded second derivative has a small derivative

The derivative in the unknown directions is compared on one fixed ball from the values and from the second
unknown derivatives alone. Source: `04-calculus.tex:561–586,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Filter Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped ContDiff Topology

/-- A map with small values and a derivative that varies little on a ball has a small derivative at the
centre. -/
theorem fderiv_le_of_small {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E → G} {x : E} {h K ε : ℝ} (positive : 0 < h) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (diff : ∀ v ∈ closedBall x h, DifferentiableAt ℝ f v) (small : ∀ v ∈ closedBall x h, ‖f v‖ ≤ ε)
    (vary : ∀ v ∈ closedBall x h, ‖fderiv ℝ f v - fderiv ℝ f x‖ ≤ K) :
    ‖fderiv ℝ f x‖ ≤ 2 * ε / h + K := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun w unit => ?_
  have centre : x ∈ closedBall x h := mem_closedBall_self positive.le
  have edge : x + h • w ∈ closedBall x h := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, unit, mul_one, Real.norm_of_nonneg positive.le]
  have mean := (convex_closedBall x h).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) diff vary centre edge
  rw [add_sub_cancel_left, norm_smul, unit, mul_one, Real.norm_of_nonneg positive.le, map_smul] at mean
  have triangle : ‖h • fderiv ℝ f x w‖ ≤ K * h + (ε + ε) := by
    calc ‖h • fderiv ℝ f x w‖ = ‖(f (x + h • w) - f x) - (f (x + h • w) - f x - h • fderiv ℝ f x w)‖ := by
          congr 1; abel
      _ ≤ ‖f (x + h • w) - f x‖ + ‖f (x + h • w) - f x - h • fderiv ℝ f x w‖ := norm_sub_le _ _
      _ ≤ (ε + ε) + K * h :=
          add_le_add ((norm_sub_le _ _).trans (add_le_add (small _ edge) (small _ centre))) mean
      _ = _ := add_comm _ _
  rw [norm_smul, Real.norm_of_nonneg positive.le] at triangle
  have scaled : ‖fderiv ℝ f x w‖ ≤ (K * h + (ε + ε)) / h := by rwa [le_div_iff₀' positive]
  refine scaled.trans (le_of_eq ?_)
  field_simp
  ring

variable {p q r : ℕ}

/-- The insertion of the unknown coordinates. -/
def unknownInsert (p q : ℕ) : Space q →L[ℝ] Space (p + q) :=
  (appendL ℝ ℝ p q).comp (ContinuousLinearMap.inr ℝ _ _)

theorem unknownInsert_frame (i : Fin q) :
    unknownInsert p q ((realFrame q).vec i) = (realFrame (p + q)).vec (Fin.natAdd p i) := by
  funext j
  change (appendL ℝ ℝ p q) (0, Pi.single i 1) j = (Pi.single (Fin.natAdd p i) (1 : ℝ) : Space (p + q)) j
  rw [appendL_apply]
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · rw [Fin.append_left, Pi.single_eq_of_ne]
    · rfl
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
  · rw [Fin.append_right]
    by_cases h : l = i
    · subst h
      change (Pi.single l (1 : ℝ) : Space q) l = _
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · change (Pi.single i (1 : ℝ) : Space q) l = _
      rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (Fin.natAdd_injective _ _ h')]

theorem unknownInsert_hasFDerivAt (y : Space p) (x : Space q) :
    HasFDerivAt (fun v => Fin.append y v) (unknownInsert p q) x := by
  simpa only [unknownInsert, Function.comp_def, appendL_apply] using
    (appendL ℝ ℝ p q).hasFDerivAt.comp x (hasFDerivAt_prodMk_right y x)

theorem unknownInsert_norm (x : Space q) : ‖unknownInsert p q x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  change ‖(appendL ℝ ℝ p q) (0, x) j‖ ≤ _
  rw [appendL_apply]
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · rw [Fin.append_left]
    exact norm_zero.le.trans (norm_nonneg _)
  · rw [Fin.append_right]
    exact norm_le_pi_norm x l

private theorem frame_sum (w : Space q) : w = ∑ i, w i • (realFrame q).vec i := by
  have h := (realFrame q).decompose w
  exact h.trans rfl

/-- A bilinear map is bounded by its values on the unknown frame. -/
private theorem bilinear_le {B : Space (p + q) →L[ℝ] Space (p + q) →L[ℝ] Space r} {M : ℝ}
    (bound : ∀ i j : Fin q, ‖B ((realFrame (p + q)).vec (Fin.natAdd p i)) ((realFrame (p + q)).vec (Fin.natAdd p j))‖ ≤ M)
    (w w' : Space q) : ‖B (unknownInsert p q w) (unknownInsert p q w')‖ ≤ (q * q * M) * ‖w‖ * ‖w'‖ := by
  have expand : B (unknownInsert p q w) (unknownInsert p q w') = ∑ i, ∑ j, (w i * w' j) •
      B ((realFrame (p + q)).vec (Fin.natAdd p i)) ((realFrame (p + q)).vec (Fin.natAdd p j)) := by
    conv_lhs => rw [frame_sum w, frame_sum w']
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      unknownInsert_frame, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [expand]
  have each (i j : Fin q) : ‖(w i * w' j) • B ((realFrame (p + q)).vec (Fin.natAdd p i))
      ((realFrame (p + q)).vec (Fin.natAdd p j))‖ ≤ (‖w‖ * ‖w'‖) * M := by
    rw [norm_smul, norm_mul]
    exact mul_le_mul (mul_le_mul (norm_le_pi_norm w i) (norm_le_pi_norm w' j) (norm_nonneg _) (norm_nonneg _))
      (bound i j) (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => each i j)).trans (le_of_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The derivative in the unknown directions varies little on a ball on which the second unknown derivatives
are bounded. Source: `04-calculus.tex:561–586,675–687`. -/
theorem unknownDerivative_vary {f : Space (p + q) → Space r} {y : Space p} {x₀ : Space q} {h M : ℝ}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (smooth : ∀ x ∈ closedBall x₀ h, ContDiffAt ℝ 2 f (Fin.append y x))
    (bound : ∀ x ∈ closedBall x₀ h, ∀ word : Fin 2 → Fin q, ‖iteratedFDeriv ℝ 2 f (Fin.append y x)
      (fun e => (realFrame (p + q)).vec (Fin.natAdd p (word e)))‖ ≤ M) :
    ∀ x ∈ closedBall x₀ h, ‖fderiv ℝ (fun v => f (Fin.append y v)) x -
      fderiv ℝ (fun v => f (Fin.append y v)) x₀‖ ≤ (q * q * M) * h := by
  let L := unknownInsert p q
  let D := fun x : Space q => (fderiv ℝ f (Fin.append y x)).comp L
  have fiber (x : Space q) (hx : x ∈ closedBall x₀ h) : fderiv ℝ (fun v => f (Fin.append y v)) x = D x :=
    (((smooth x hx).differentiableAt (by norm_num)).hasFDerivAt.comp x (unknownInsert_hasFDerivAt y x)).fderiv
  have derivative (x : Space q) (hx : x ∈ closedBall x₀ h) : HasFDerivAt D
      (((ContinuousLinearMap.compL ℝ (Space q) (Space (p + q)) (Space r)).flip L).comp
        ((fderiv ℝ (fderiv ℝ f) (Fin.append y x)).comp L)) x := by
    have second : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (Fin.append y x)) (Fin.append y x) :=
      (((smooth x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    exact ((ContinuousLinearMap.compL ℝ (Space q) (Space (p + q)) (Space r)).flip L).hasFDerivAt.comp x
      (second.comp x (unknownInsert_hasFDerivAt y x))
  have total : 0 ≤ (q * q * M : ℝ) := by positivity
  have size (x : Space q) (hx : x ∈ closedBall x₀ h) :
      ‖((ContinuousLinearMap.compL ℝ (Space q) (Space (p + q)) (Space r)).flip L).comp
        ((fderiv ℝ (fderiv ℝ f) (Fin.append y x)).comp L)‖ ≤ q * q * M := by
    refine ContinuousLinearMap.opNorm_le_bound _ total fun w => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w' => ?_
    change ‖fderiv ℝ (fderiv ℝ f) (Fin.append y x) (L w) (L w')‖ ≤ _
    refine bilinear_le (fun i j => ?_) w w'
    have h := bound x hx ![i, j]
    rw [iteratedFDeriv_two_apply] at h
    exact h
  intro x hx
  have centre : x₀ ∈ closedBall x₀ h := mem_closedBall_self hh
  rw [fiber x hx, fiber x₀ centre]
  refine ((convex_closedBall x₀ h).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v hv => (derivative v hv).hasFDerivWithinAt) size centre hx).trans ?_
  exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hx) total

#print axioms fderiv_le_of_small
#print axioms unknownDerivative_vary

end Hilbert16.CleanRoom

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.ComplexLipschitz
import Hilbert16.TerminalAnnuli.L3Straighten
import Hilbert16.TerminalAnnuli.MixedField
/-!
# The slow factor of a logarithmic annulus

The pure-state profiles form a coordinate subset of the profile block. The
slow factor is the bounded factor with all other profiles set to zero, as an
analytic function of the ordinary block and the slow coordinates. Near a
center where the factor is normalized, a ball whose radius depends only on
the factor radius and bound keeps the slow factor within a quarter of one;
there its reciprocal is analytic and close to one.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

section SlowEmbed

variable {r : ℕ} (S0 : Finset (Fin r))

/-- Slow coordinates placed at their profile indices, zero elsewhere. -/
def slowEmbed (Xs : ComplexSpace S0.card) : ComplexSpace r := fun j =>
  if hj : j ∈ S0 then Xs ((S0.orderIsoOfFin rfl).symm ⟨j, hj⟩) else 0

/-- The slow embedding as a continuous linear map. -/
def slowEmbedCLM : ComplexSpace S0.card →L[ℂ] ComplexSpace r :=
  ContinuousLinearMap.pi fun j =>
    if hj : j ∈ S0 then ContinuousLinearMap.proj ((S0.orderIsoOfFin rfl).symm ⟨j, hj⟩) else 0

theorem slowEmbedCLM_apply (Xs : ComplexSpace S0.card) : slowEmbedCLM S0 Xs = slowEmbed S0 Xs := by
  funext j
  by_cases hj : j ∈ S0 <;> simp [slowEmbedCLM, slowEmbed, hj]

theorem slowEmbed_zero : slowEmbed S0 0 = 0 := by
  funext j; by_cases hj : j ∈ S0 <;> simp [slowEmbed, hj]

theorem norm_slowEmbed_le (Xs : ComplexSpace S0.card) : ‖slowEmbed S0 Xs‖ ≤ ‖Xs‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  by_cases hj : j ∈ S0
  · simp only [slowEmbed, hj, dite_true]; exact norm_le_pi_norm _ _
  · simp only [slowEmbed, hj, dite_false, norm_zero]; exact norm_nonneg _

end SlowEmbed

section SlowFactor

variable {k r : ℕ} (F : BoundedAnalyticField (k + r + 1)) (S0 : Finset (Fin r))

/-- Factor arguments from an ordinary block and slow coordinates. -/
def slowArgs (w : ComplexSpace (k + S0.card)) : ComplexSpace (k + r + 1) :=
  Fin.append (Fin.append (fun i => w (Fin.castAdd S0.card i))
    (slowEmbed S0 (fun i => w (Fin.natAdd k i)))) (fun _ : Fin 1 => (0 : ℂ))

/-- The slow factor. -/
def slowFactor (w : ComplexSpace (k + S0.card)) : ℂ := F.value (slowArgs S0 w)

theorem slowArgs_analytic (w : ComplexSpace (k + S0.card)) :
    AnalyticAt ℂ (slowArgs S0) w := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp only [slowArgs, Fin.append_left]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + S0.card) => ℂ)
        (Fin.castAdd S0.card l)).analyticAt w
    · simp only [slowArgs, Fin.append_left, Fin.append_right]
      have hlin : (fun w : ComplexSpace (k + S0.card) =>
          slowEmbed S0 (fun i => w (Fin.natAdd k i)) l) =
          fun w => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) l).comp
            ((slowEmbedCLM S0).comp (ContinuousLinearMap.pi fun i =>
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + S0.card) => ℂ)
                (Fin.natAdd k i))) w := by
        funext w
        simp [slowEmbedCLM_apply]
      rw [hlin]
      exact ContinuousLinearMap.analyticAt _ _
  · simp only [slowArgs, Fin.append_right]
    exact analyticAt_const

/-- The slow factor is analytic where its arguments lie in the field domain. -/
theorem slowFactor_analytic (w : ComplexSpace (k + S0.card)) (hw : slowArgs S0 w ∈ F.domain) :
    AnalyticAt ℂ (slowFactor F S0) w :=
  (F.analytic _ hw).comp (slowArgs_analytic S0 w)

/-- Distances of slow arguments are controlled by distances of the inputs. -/
theorem slowArgs_dist_le (w w' : ComplexSpace (k + S0.card)) :
    ‖slowArgs S0 w - slowArgs S0 w'‖ ≤ ‖w - w'‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp only [slowArgs, Pi.sub_apply, Fin.append_left]
      exact norm_le_pi_norm (w - w') (Fin.castAdd S0.card l)
    · simp only [slowArgs, Pi.sub_apply, Fin.append_left, Fin.append_right]
      by_cases hj : l ∈ S0
      · simp only [slowEmbed, hj, dite_true]
        exact norm_le_pi_norm (w - w') _
      · simp only [slowEmbed, hj, dite_false, sub_zero, norm_zero]; exact norm_nonneg _
  · simp only [slowArgs, Pi.sub_apply, Fin.append_right, sub_zero, norm_zero]
    exact norm_nonneg _

/-- Near a normalized center the slow factor stays within a quarter of one
on a ball of radius depending only on the factor room and bound. -/
theorem slowFactor_near_one (c : ComplexSpace (k + r + 1)) (ρ : ℝ) (hρ : 0 < ρ)
    (hroom : ball c (2 * ρ) ⊆ F.domain) (w0 : ComplexSpace (k + S0.card))
    (hw0 : dist (slowArgs S0 w0) c ≤ ρ) (hnorm : slowFactor F S0 w0 = 1)
    (w : ComplexSpace (k + S0.card))
    (hw : ‖w - w0‖ < min (ρ / 2) (ρ / (32 * F.bound))) :
    slowArgs S0 w ∈ F.domain ∧ ‖slowFactor F S0 w - 1‖ ≤ 1 / 4 := by
  have hB := F.bound_positive
  have hδ1 : ‖w - w0‖ < ρ / 2 := lt_of_lt_of_le hw (min_le_left _ _)
  have hδ2 : ‖w - w0‖ < ρ / (32 * F.bound) := lt_of_lt_of_le hw (min_le_right _ _)
  have hsub : ball (slowArgs S0 w0) ρ ⊆ F.domain := by
    intro y hy
    apply hroom
    rw [mem_ball] at hy ⊢
    calc dist y c ≤ dist y (slowArgs S0 w0) + dist (slowArgs S0 w0) c := dist_triangle _ _ _
      _ < ρ + ρ := add_lt_add_of_lt_of_le hy hw0
      _ = 2 * ρ := by ring
  have hargs : dist (slowArgs S0 w) (slowArgs S0 w0) ≤ ‖w - w0‖ := by
    rw [dist_eq_norm]; exact slowArgs_dist_le S0 w w0
  have hmem : slowArgs S0 w ∈ closedBall (slowArgs S0 w0) (ρ / 2) := by
    rw [mem_closedBall]; linarith
  refine ⟨hsub (closedBall_subset_ball (by linarith) hmem), ?_⟩
  have hdiff : DifferentiableOn ℂ F.value (ball (slowArgs S0 w0) ρ) :=
    fun y hy => (F.analytic y (hsub hy)).differentiableAt.differentiableWithinAt
  have hbd : ∀ y ∈ ball (slowArgs S0 w0) ρ, ‖F.value y‖ ≤ F.bound :=
    fun y hy => F.bounded y (hsub hy)
  have hlip := lipschitz_of_bounded_ball hρ hdiff hbd hmem
    (mem_closedBall_self (by linarith))
  have h1 : ‖slowFactor F S0 w - 1‖ = ‖F.value (slowArgs S0 w) - F.value (slowArgs S0 w0)‖ := by
    rw [← hnorm]; rfl
  rw [h1]
  calc ‖F.value (slowArgs S0 w) - F.value (slowArgs S0 w0)‖
      ≤ (4 * F.bound / ρ) * ‖slowArgs S0 w - slowArgs S0 w0‖ := hlip
    _ ≤ (4 * F.bound / ρ) * (ρ / (32 * F.bound)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← dist_eq_norm]; linarith
    _ = 1 / 8 := by field_simp; ring
    _ ≤ 1 / 4 := by norm_num

/-- The reciprocal slow factor on the uniform ball: analytic, within a third
of one, and bounded by four thirds. -/
theorem inv_slowFactor_facts (c : ComplexSpace (k + r + 1)) (ρ : ℝ) (hρ : 0 < ρ)
    (hroom : ball c (2 * ρ) ⊆ F.domain) (w0 : ComplexSpace (k + S0.card))
    (hw0 : dist (slowArgs S0 w0) c ≤ ρ) (hnorm : slowFactor F S0 w0 = 1) :
    AnalyticOnNhd ℂ (fun w => (slowFactor F S0 w)⁻¹)
        (ball w0 (min (ρ / 2) (ρ / (32 * F.bound)))) ∧
      (∀ w ∈ ball w0 (min (ρ / 2) (ρ / (32 * F.bound))),
        ‖(slowFactor F S0 w)⁻¹ - 1‖ ≤ 1 / 3 ∧ ‖(slowFactor F S0 w)⁻¹‖ ≤ 4 / 3) := by
  have key : ∀ w ∈ ball w0 (min (ρ / 2) (ρ / (32 * F.bound))),
      slowArgs S0 w ∈ F.domain ∧ ‖slowFactor F S0 w - 1‖ ≤ 1 / 4 := fun w hw =>
    slowFactor_near_one F S0 c ρ hρ hroom w0 hw0 hnorm w (by rwa [mem_ball, dist_eq_norm] at hw)
  have hne : ∀ w ∈ ball w0 (min (ρ / 2) (ρ / (32 * F.bound))), (3 : ℝ) / 4 ≤ ‖slowFactor F S0 w‖ := by
    intro w hw
    have h := (key w hw).2
    have := norm_sub_norm_le (1 : ℂ) (slowFactor F S0 w)
    rw [norm_one, norm_sub_rev] at this
    linarith
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have h0 : slowFactor F S0 w ≠ 0 := by
      intro h; have := hne w hw; rw [h, norm_zero] at this; linarith
    exact (slowFactor_analytic F S0 w (key w hw).1).inv h0
  · have hn := hne w hw
    have hpos : 0 < ‖slowFactor F S0 w‖ := by linarith
    have h0 : slowFactor F S0 w ≠ 0 := norm_pos_iff.mp hpos
    have hinv : ‖(slowFactor F S0 w)⁻¹‖ ≤ 4 / 3 := by
      rw [norm_inv]
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    refine ⟨?_, hinv⟩
    have e : (slowFactor F S0 w)⁻¹ - 1 = (slowFactor F S0 w)⁻¹ * (1 - slowFactor F S0 w) := by
      field_simp
    rw [e, norm_mul, norm_sub_rev]
    calc ‖(slowFactor F S0 w)⁻¹‖ * ‖slowFactor F S0 w - 1‖ ≤ 4 / 3 * (1 / 4) :=
          mul_le_mul hinv (key w hw).2 (norm_nonneg _) (by norm_num)
      _ = 1 / 3 := by norm_num

end SlowFactor

#print axioms slowEmbedCLM_apply
#print axioms slowFactor_near_one
#print axioms inv_slowFactor_facts

end Hilbert16.TerminalAnnuli

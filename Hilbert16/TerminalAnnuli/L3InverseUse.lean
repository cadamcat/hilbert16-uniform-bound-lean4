import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L3Inverse
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
/-!
# The inverse straightened profile change

The state shift, read on the product of the ordinary block and the slow
coordinates, satisfies the hypotheses of the uniform inverse of the diagonal
exponential profile change on the half ball around a normalized real
center. The chosen inverse sends straightened slow profiles back to the
original ones, fixes zero, and is real at real points.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real ComplexConjugate

section

variable {k s : ℕ}

theorem append_mem_ball_iff (o oc : ComplexSpace k) (X : ComplexSpace s) (δ : ℝ) (hδ : 0 < δ) :
    Fin.append o X ∈ ball (Fin.append oc (0 : ComplexSpace s)) δ ↔ o ∈ ball oc δ ∧ X ∈ ball 0 δ := by
  simp only [mem_ball, dist_eq_norm]
  rw [pi_norm_lt_iff hδ, pi_norm_lt_iff hδ, pi_norm_lt_iff hδ]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simpa using h (Fin.castAdd s i)
    · simpa using h (Fin.natAdd k i)
  · rintro ⟨h1, h2⟩ i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simpa using h1 l
    · simpa using h2 l

theorem append_mem_closedBall_of (o oc : ComplexSpace k) (X : ComplexSpace s) (δ : ℝ)
    (hδ : 0 ≤ δ) (ho : ‖o - oc‖ ≤ δ) (hX : ‖X‖ ≤ δ) :
    Fin.append o X ∈ closedBall (Fin.append oc (0 : ComplexSpace s)) δ := by
  rw [mem_closedBall, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg hδ).mpr fun i => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simpa using (norm_le_pi_norm (o - oc) l).trans ho
  · simpa using (norm_le_pi_norm X l).trans hX

theorem norm_append_sub_le (o o' : ComplexSpace k) (X X' : ComplexSpace s) (ho : o = o') :
    ‖Fin.append o X - Fin.append o' X'‖ ≤ ‖X - X'‖ := by
  subst ho
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp
  · simpa using norm_le_pi_norm (X - X') l

end

section

variable {k r : ℕ} (F : BoundedAnalyticField (k + r + 1)) (S0 : Finset (Fin r))

/-- The state shift on product coordinates. -/
def shiftProd (D : ℕ) (Ws : Fin S0.card → ℤ) (w : ComplexSpace k × ComplexSpace S0.card) : ℂ :=
  stateShift F S0 D Ws (Fin.append w.1 w.2)

/-- The slow weights as reals. -/
def slowBeta (D : ℕ) (Ws : Fin S0.card → ℤ) (j : Fin S0.card) : ℝ := (Ws j : ℝ) / D

/-- The inverse data: the state shift satisfies the hypotheses of the uniform
inverse, which yields the inverse slow profile map. -/
theorem shiftProd_inverse (c : ComplexSpace (k + r + 1)) (ρ : ℝ) (hρ : 0 < ρ)
    (hroom : ball c (2 * ρ) ⊆ F.domain)
    (hsym : ∀ z ∈ F.domain, conjV z ∈ F.domain → F.value (conjV z) = conj (F.value z))
    (o0 : ComplexSpace k) (ho0 : conjV o0 = o0)
    (hw0 : dist (slowArgs S0 (Fin.append o0 (0 : ComplexSpace S0.card))) c ≤ ρ)
    (hnorm : slowFactor F S0 (Fin.append o0 (0 : ComplexSpace S0.card)) = 1)
    (D : ℕ) (Ws : Fin S0.card → ℤ) (βmax : ℝ) (hβmax : 0 ≤ βmax)
    (hβ : ∀ j, |slowBeta S0 D Ws j| ≤ βmax) :
    ∃ Ψ : ComplexSpace k × ComplexSpace S0.card → ComplexSpace S0.card,
      AnalyticOnNhd ℂ Ψ (ball o0 (straightRadius F ρ / 2) ×ˢ
        ball (0 : ComplexSpace S0.card) (diagExpRadius (straightRadius F ρ) (2 * π * D)
          (4 * (2 * π * D) / straightRadius F ρ) βmax)) ∧
      (∀ w ∈ ball o0 (straightRadius F ρ / 2) ×ˢ ball (0 : ComplexSpace S0.card)
          (diagExpRadius (straightRadius F ρ) (2 * π * D) (4 * (2 * π * D) / straightRadius F ρ)
            βmax),
        ‖Ψ w‖ ≤ straightRadius F ρ / 2 ∧
          diagExpChange (slowBeta S0 D Ws) (shiftProd F S0 D Ws) w.1 (Ψ w) = w.2) ∧
      (∀ o ∈ ball o0 (straightRadius F ρ / 2),
        ∀ X ∈ closedBall (0 : ComplexSpace S0.card) (straightRadius F ρ / 2),
        ‖diagExpChange (slowBeta S0 D Ws) (shiftProd F S0 D Ws) o X‖ <
            diagExpRadius (straightRadius F ρ) (2 * π * D) (4 * (2 * π * D) / straightRadius F ρ)
              βmax →
          Ψ (o, diagExpChange (slowBeta S0 D Ws) (shiftProd F S0 D Ws) o X) = X) := by
  set δ := straightRadius F ρ with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (div_pos hρ (by have := F.bound_positive; positivity))
  have hw0r : conjV (Fin.append o0 (0 : ComplexSpace S0.card)) = Fin.append o0 0 := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · have := congrFun ho0 l; simpa [conjV] using this
    · simp [conjV]
  have hw0s : ∀ i : Fin S0.card, (Fin.append o0 (0 : ComplexSpace S0.card)) (Fin.natAdd k i) = 0 :=
    fun i => by simp
  obtain ⟨hA, -, -, -, -, -, hbd, hlip⟩ :=
    stateShift_facts F S0 c ρ hρ hroom hsym _ hw0r hw0 hnorm hw0s D Ws
  have hM : 0 ≤ 2 * π * D := by positivity
  apply diag_exp_inverse (slowBeta S0 D Ws) βmax hβmax hβ (shiftProd F S0 D Ws) o0 (δ / 2) δ
    (2 * π * D) (4 * (2 * π * D) / δ) (by linarith) hδ hM (by positivity)
  · rintro ⟨o, X⟩ ⟨ho, hX⟩
    have hmem : Fin.append o X ∈ ball (Fin.append o0 (0 : ComplexSpace S0.card)) δ :=
      (append_mem_ball_iff o o0 X δ hδ).mpr ⟨ball_subset_ball (by linarith) ho, hX⟩
    have han := hA _ hmem
    have hlin : AnalyticAt ℂ (fun w : ComplexSpace k × ComplexSpace S0.card =>
        (Fin.append w.1 w.2 : ComplexSpace (k + S0.card))) (o, X) := by
      refine AnalyticAt.pi fun i => ?_
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · simp only [Fin.append_left]
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) l).analyticAt _).comp
          analyticAt_fst
      · simp only [Fin.append_right]
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin S0.card => ℂ) l).analyticAt
          _).comp analyticAt_snd
    exact AnalyticAt.comp (g := stateShift F S0 D Ws) (f := fun w : ComplexSpace k × ComplexSpace S0.card => (Fin.append w.1 w.2 : ComplexSpace (k + S0.card))) han hlin
  · rintro ⟨o, X⟩ ⟨ho, hX⟩
    exact hbd _ ((append_mem_ball_iff o o0 X δ hδ).mpr ⟨ball_subset_ball (by linarith) ho, hX⟩)
  · intro o ho X hX X' hX'
    have h1 : Fin.append o X ∈ closedBall (Fin.append o0 (0 : ComplexSpace S0.card)) (δ / 2) :=
      append_mem_closedBall_of o o0 X (δ / 2) (by linarith)
        (by rw [← dist_eq_norm]; exact (mem_ball.mp ho).le) (by simpa using hX)
    have h2 : Fin.append o X' ∈ closedBall (Fin.append o0 (0 : ComplexSpace S0.card)) (δ / 2) :=
      append_mem_closedBall_of o o0 X' (δ / 2) (by linarith)
        (by rw [← dist_eq_norm]; exact (mem_ball.mp ho).le) (by simpa using hX')
    calc ‖shiftProd F S0 D Ws (o, X) - shiftProd F S0 D Ws (o, X')‖
        ≤ (4 * (2 * π * D) / δ) * ‖Fin.append o X - Fin.append o X'‖ := hlip _ h1 _ h2
      _ ≤ (4 * (2 * π * D) / δ) * ‖X - X'‖ :=
          mul_le_mul_of_nonneg_left (norm_append_sub_le o o X X' rfl) (by positivity)

end

#print axioms shiftProd_inverse

end Hilbert16.TerminalAnnuli

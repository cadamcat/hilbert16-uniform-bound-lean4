import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3Inverse
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
/-!
# The straightened factor as a bounded analytic field

On the box where the ordinary block is near the real center, the slow
straightened profiles lie in the inverse polydisc and the fast ones are
small, the straightened factor is analytic, bounded by four thirds of the
factor bound, real-symmetric, and flat in the fast profiles.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real ComplexConjugate

/-- Data of a straightening cell: a real-symmetric factor normalized at a real
center, weights, and an inverse slow profile map with its properties. -/
structure L3Setup (k r : ℕ) (S0 : Finset (Fin r)) where
  F : BoundedAnalyticField (k + r + 1)
  c : ComplexSpace (k + r + 1)
  ρ : ℝ
  ρ_pos : 0 < ρ
  room : ball c (2 * ρ) ⊆ F.domain
  sym : ∀ z ∈ F.domain, conjV z ∈ F.domain → F.value (conjV z) = conj (F.value z)
  o0 : ComplexSpace k
  o0_real : conjV o0 = o0
  center : dist (slowArgs S0 (Fin.append o0 (0 : ComplexSpace S0.card))) c ≤ ρ
  norm : slowFactor F S0 (Fin.append o0 (0 : ComplexSpace S0.card)) = 1
  D : ℕ
  D_pos : 0 < D
  Ws : Fin S0.card → ℤ
  β : Fin r → ℝ
  β_slow : ∀ i, β ((S0.orderIsoOfFin rfl i).1) = slowBeta S0 D Ws i
  βmax : ℝ
  βmax_nonneg : 0 ≤ βmax
  β_le : ∀ j, |β j| ≤ βmax
  Ψ : ComplexSpace k × ComplexSpace S0.card → ComplexSpace S0.card
  Ψ_analytic : AnalyticOnNhd ℂ Ψ (ball o0 (straightRadius F ρ / 2) ×ˢ
    ball (0 : ComplexSpace S0.card) (diagExpRadius (straightRadius F ρ) (2 * π * D)
      (4 * (2 * π * D) / straightRadius F ρ) βmax))
  Ψ_inv : ∀ w ∈ ball o0 (straightRadius F ρ / 2) ×ˢ ball (0 : ComplexSpace S0.card)
      (diagExpRadius (straightRadius F ρ) (2 * π * D) (4 * (2 * π * D) / straightRadius F ρ) βmax),
    ‖Ψ w‖ ≤ straightRadius F ρ / 2 ∧
      diagExpChange (slowBeta S0 D Ws) (shiftProd F S0 D Ws) w.1 (Ψ w) = w.2
  Ψ_unique : ∀ o ∈ ball o0 (straightRadius F ρ / 2),
    ∀ X ∈ closedBall (0 : ComplexSpace S0.card) (straightRadius F ρ / 2),
    ‖diagExpChange (slowBeta S0 D Ws) (shiftProd F S0 D Ws) o X‖ <
        diagExpRadius (straightRadius F ρ) (2 * π * D) (4 * (2 * π * D) / straightRadius F ρ)
          βmax →
      Ψ (o, diagExpChange (slowBeta S0 D Ws) (shiftProd F S0 D Ws) o X) = X

namespace L3Setup

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

def δ : ℝ := straightRadius T.F T.ρ

def r0 : ℝ := diagExpRadius T.δ (2 * π * T.D) (4 * (2 * π * T.D) / T.δ) T.βmax

def rF : ℝ := (T.δ / 2) * Real.exp (-(T.βmax * (2 * π * T.D)))

theorem δ_pos : 0 < T.δ :=
  lt_min (by linarith [T.ρ_pos]) (div_pos T.ρ_pos (by have := T.F.bound_positive; positivity))

theorem δ_le : T.δ ≤ T.ρ / 2 := min_le_left _ _

theorem r0_pos : 0 < T.r0 := by
  unfold r0 diagExpRadius
  have hδ := T.δ_pos
  have hD : (0 : ℝ) ≤ T.D := Nat.cast_nonneg _
  have hβ := T.βmax_nonneg
  refine mul_pos (Real.exp_pos _) (lt_min (by linarith) (div_pos one_pos ?_))
  have : 0 ≤ T.βmax * (4 * (2 * π * T.D) / T.δ) := by positivity
  linarith

theorem rF_pos : 0 < T.rF := mul_pos (by linarith [T.δ_pos]) (Real.exp_pos _)

/-- The domain of the straightened factor. -/
def dom : Set (ComplexSpace (k + r + 1)) :=
  {w | ‖wo w - T.o0‖ < T.δ / 2} ∩ ({w | ‖slowRestrict S0 (wy w)‖ < T.r0} ∩
    {w | ∀ j ∉ S0, ‖wy w j‖ < T.rF})

theorem wo_continuous : Continuous (wo : ComplexSpace (k + r + 1) → ComplexSpace k) :=
  continuous_pi fun i => continuous_apply _

theorem wy_continuous : Continuous (wy : ComplexSpace (k + r + 1) → ComplexSpace r) :=
  continuous_pi fun i => continuous_apply _

theorem slowRestrict_continuous : Continuous (slowRestrict S0 : ComplexSpace r → ComplexSpace S0.card) :=
  continuous_pi fun i => continuous_apply _

theorem dom_open : IsOpen T.dom := by
  refine IsOpen.inter (isOpen_lt (wo_continuous.sub continuous_const).norm continuous_const)
    (IsOpen.inter (isOpen_lt (slowRestrict_continuous.comp wy_continuous).norm continuous_const) ?_)
  have : {w : ComplexSpace (k + r + 1) | ∀ j ∉ S0, ‖wy w j‖ < T.rF} =
      ⋂ j ∈ (S0ᶜ : Finset (Fin r)), {w | ‖wy w j‖ < T.rF} := by
    ext w; simp
  rw [this]
  exact isOpen_biInter_finset fun j _ =>
    isOpen_lt ((continuous_apply j).comp wy_continuous).norm continuous_const

theorem norm_slowRestrict_le (Y : ComplexSpace r) : ‖slowRestrict S0 Y‖ ≤ ‖Y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm Y _

/-- The pointwise facts on the domain. -/
theorem point_facts (w : ComplexSpace (k + r + 1)) (hw : w ∈ T.dom) :
    (wo w, slowRestrict S0 (wy w)) ∈ ball T.o0 (T.δ / 2) ×ˢ ball (0 : ComplexSpace S0.card) T.r0 ∧
    ‖l3Xs S0 T.Ψ (wo w) (wy w)‖ ≤ T.δ / 2 ∧
    Fin.append (wo w) (l3Xs S0 T.Ψ (wo w) (wy w)) ∈
      ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ ∧
    ‖l3h S0 T.F T.D T.Ws T.Ψ (wo w) (wy w)‖ ≤ 2 * π * T.D ∧
    ‖l3X S0 T.F T.D T.Ws T.β T.Ψ (wo w) (wy w)‖ ≤ T.δ / 2 ∧
    Fin.append (Fin.append (wo w) (l3X S0 T.F T.D T.Ws T.β T.Ψ (wo w) (wy w)))
      (fun _ : Fin 1 => (0 : ℂ)) ∈ T.F.domain := by
  obtain ⟨ho, hs, hf⟩ := hw
  replace ho : ‖wo w - T.o0‖ < T.δ / 2 := ho
  replace hs : ‖slowRestrict S0 (wy w)‖ < T.r0 := hs
  replace hf : ∀ j ∉ S0, ‖wy w j‖ < T.rF := hf
  have hδ := T.δ_pos
  have hmem : (wo w, slowRestrict S0 (wy w)) ∈
      ball T.o0 (T.δ / 2) ×ˢ ball (0 : ComplexSpace S0.card) T.r0 :=
    ⟨by rw [mem_ball, dist_eq_norm]; exact ho, by rw [mem_ball, dist_zero_right]; exact hs⟩
  have hXs : ‖T.Ψ (wo w, slowRestrict S0 (wy w))‖ ≤ T.δ / 2 := (T.Ψ_inv _ hmem).1
  have hball : Fin.append (wo w) (l3Xs S0 T.Ψ (wo w) (wy w)) ∈
      ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ :=
    (append_mem_ball_iff _ _ _ _ hδ).mpr ⟨by rw [mem_ball, dist_eq_norm]; linarith,
      by rw [mem_ball, dist_zero_right]; unfold l3Xs; linarith⟩
  have hw0r : conjV (Fin.append T.o0 (0 : ComplexSpace S0.card)) = Fin.append T.o0 0 := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · have := congrFun T.o0_real l; simpa [conjV] using this
    · simp [conjV]
  obtain ⟨-, -, -, -, -, -, hbd, -⟩ := stateShift_facts T.F S0 T.c T.ρ T.ρ_pos T.room T.sym _ hw0r
    T.center T.norm (fun i => by simp) T.D T.Ws
  have hh : ‖l3h S0 T.F T.D T.Ws T.Ψ (wo w) (wy w)‖ ≤ 2 * π * T.D := hbd _ hball
  have hX : ‖l3X S0 T.F T.D T.Ws T.β T.Ψ (wo w) (wy w)‖ ≤ T.δ / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun j => ?_
    by_cases hj : j ∈ S0
    · simp only [l3X, hj, dite_true]
      exact (norm_le_pi_norm _ _).trans hXs
    · simp only [l3X, hj, dite_false, norm_mul]
      have h1 : ‖Complex.exp (-(T.β j : ℂ) * l3h S0 T.F T.D T.Ws T.Ψ (wo w) (wy w))‖ ≤
          Real.exp (T.βmax * (2 * π * T.D)) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        calc (-(T.β j : ℂ) * l3h S0 T.F T.D T.Ws T.Ψ (wo w) (wy w)).re
            ≤ ‖-(T.β j : ℂ) * l3h S0 T.F T.D T.Ws T.Ψ (wo w) (wy w)‖ := Complex.re_le_norm _
          _ = |T.β j| * ‖l3h S0 T.F T.D T.Ws T.Ψ (wo w) (wy w)‖ := by
              rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ T.βmax * (2 * π * T.D) :=
              mul_le_mul (T.β_le j) hh (norm_nonneg _) T.βmax_nonneg
      have h2 := hf j hj
      calc ‖wy w j‖ * ‖Complex.exp (-(T.β j : ℂ) * l3h S0 T.F T.D T.Ws T.Ψ (wo w) (wy w))‖
          ≤ T.rF * Real.exp (T.βmax * (2 * π * T.D)) :=
            mul_le_mul h2.le h1 (norm_nonneg _) T.rF_pos.le
        _ = T.δ / 2 := by
            unfold rF; rw [mul_assoc, ← Real.exp_add]; simp
  have hdom : Fin.append (Fin.append (wo w) (l3X S0 T.F T.D T.Ws T.β T.Ψ (wo w) (wy w)))
      (fun _ : Fin 1 => (0 : ℂ)) ∈ T.F.domain := by
    apply T.room
    rw [mem_ball]
    have hdc := T.center
    have hd1 : dist (Fin.append (Fin.append (wo w) (l3X S0 T.F T.D T.Ws T.β T.Ψ (wo w) (wy w)))
        (fun _ : Fin 1 => (0 : ℂ))) (slowArgs S0 (Fin.append T.o0 (0 : ComplexSpace S0.card)))
        ≤ T.δ / 2 := by
      rw [slowArgs_append, slowEmbed_zero, dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · have := (norm_le_pi_norm (wo w - T.o0) l)
          simp only [Pi.sub_apply, Fin.append_left] at this ⊢
          linarith
        · simp only [Pi.sub_apply, Fin.append_left, Fin.append_right, Pi.zero_apply, sub_zero]
          exact (norm_le_pi_norm _ l).trans hX
      · simp; linarith
    have hδρ := T.δ_le
    calc dist _ T.c ≤ dist _ (slowArgs S0 (Fin.append T.o0 (0 : ComplexSpace S0.card))) +
          dist (slowArgs S0 (Fin.append T.o0 (0 : ComplexSpace S0.card))) T.c := dist_triangle _ _ _
      _ < 2 * T.ρ := by linarith [T.ρ_pos]
  exact ⟨hmem, hXs, hball, hh, hX, hdom⟩

end L3Setup

#print axioms L3Setup.dom_open
#print axioms L3Setup.point_facts

end Hilbert16.TerminalAnnuli

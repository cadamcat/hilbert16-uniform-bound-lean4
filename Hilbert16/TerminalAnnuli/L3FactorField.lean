import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorAnalytic
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3Inverse
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3Real
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
/-!
# The straightened factor is a real-symmetric bounded analytic field

Conjugation preserves the domain, commutes with the inverse slow profile
map by uniqueness of its fixed point, and commutes with the real-symmetric
state shift and factor. Hence the straightened factor is real-symmetric and
real at real points, and it is a bounded analytic field.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real ComplexConjugate

namespace L3Setup

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

theorem shift_sym (y : ComplexSpace (k + S0.card))
    (hy : y ∈ ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ) :
    stateShift T.F S0 T.D T.Ws (conjV y) = conj (stateShift T.F S0 T.D T.Ws y) :=
  (stateShift_facts T.F S0 T.c T.ρ T.ρ_pos T.room T.sym _ T.hw0r
    T.center T.norm (fun i => by simp) T.D T.Ws).2.2.2.2.2.1 y hy

theorem conjV_sub_real {n : ℕ} (x c : ComplexSpace n) (hc : conjV c = c) :
    conjV x - c = conjV (x - c) := by
  funext i
  have := congrFun hc i
  simp only [conjV, Pi.sub_apply] at this ⊢
  rw [map_sub, this]

theorem wo_conjV (w : ComplexSpace (k + r + 1)) : wo (conjV w) = conjV (wo w) := rfl

theorem wy_conjV (w : ComplexSpace (k + r + 1)) : wy (conjV w) = conjV (wy w) := rfl

theorem slowRestrict_conjV (Y : ComplexSpace r) :
    slowRestrict S0 (conjV Y) = conjV (slowRestrict S0 Y) := rfl

theorem append_conjV {m n : ℕ} (a : ComplexSpace m) (b : ComplexSpace n) :
    Fin.append (conjV a) (conjV b) = conjV (Fin.append a b) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i <;> simp [conjV]

theorem dom_conj (w : ComplexSpace (k + r + 1)) (hw : w ∈ T.dom) : conjV w ∈ T.dom := by
  obtain ⟨ho, hs, hf⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · show ‖wo (conjV w) - T.o0‖ < T.δ / 2
    rw [wo_conjV, conjV_sub_real _ _ T.o0_real, norm_conjV]; exact ho
  · show ‖slowRestrict S0 (wy (conjV w))‖ < T.r0
    rw [wy_conjV, slowRestrict_conjV, norm_conjV]; exact hs
  · intro j hj
    show ‖wy (conjV w) j‖ < T.rF
    rw [wy_conjV]
    simpa [conjV] using hf j hj

/-- Conjugation commutes with the inverse slow profile map. -/
theorem Ψ_conj (o : ComplexSpace k) (Ys : ComplexSpace S0.card)
    (hw : (o, Ys) ∈ ball T.o0 (T.δ / 2) ×ˢ ball (0 : ComplexSpace S0.card) T.r0) :
    T.Ψ (conjV o, conjV Ys) = conjV (T.Ψ (o, Ys)) := by
  obtain ⟨hX, hinv⟩ := T.Ψ_inv _ hw
  set X := T.Ψ (o, Ys)
  change ‖X‖ ≤ T.δ / 2 at hX
  simp only at hinv
  have hδ := T.δ_pos
  have ho : o ∈ ball T.o0 (T.δ / 2) := hw.1
  have hball : Fin.append o X ∈ ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) T.δ :=
    (append_mem_ball_iff _ _ _ _ hδ).mpr ⟨ball_subset_ball (by linarith) ho,
      by rw [mem_ball, dist_zero_right]; change ‖X‖ < T.δ; linarith⟩
  have hchange : diagExpChange (slowBeta S0 T.D T.Ws) (shiftProd T.F S0 T.D T.Ws) (conjV o)
      (conjV X) = conjV Ys := by
    rw [← hinv]
    funext j
    simp only [diagExpChange, shiftProd]
    rw [append_conjV o X, T.shift_sym _ hball]
    simp only [conjV, diagExpChange, shiftProd]
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  have ho' : conjV o ∈ ball T.o0 (T.δ / 2) := by
    rw [mem_ball, dist_eq_norm, conjV_sub_real _ _ T.o0_real, norm_conjV, ← dist_eq_norm]
    exact ho
  have hX' : conjV X ∈ closedBall (0 : ComplexSpace S0.card) (T.δ / 2) := by
    rw [mem_closedBall, dist_zero_right, norm_conjV]; exact hX
  have hlt : ‖diagExpChange (slowBeta S0 T.D T.Ws) (shiftProd T.F S0 T.D T.Ws) (conjV o)
      (conjV X)‖ < T.r0 := by
    rw [hchange, norm_conjV]
    have := hw.2; rw [mem_ball, dist_zero_right] at this; exact this
  have h := T.Ψ_unique (conjV o) ho' (conjV X) hX' hlt
  rw [hchange] at h
  exact h

/-- The straightened factor is real-symmetric on its domain. -/
theorem l3Value_conj (w : ComplexSpace (k + r + 1)) (hw : w ∈ T.dom) :
    l3Value S0 T.F T.D T.Ws T.β T.Ψ (conjV w) = conj (l3Value S0 T.F T.D T.Ws T.β T.Ψ w) := by
  obtain ⟨hmem, -, hball, -, -, hdom⟩ := T.point_facts w hw
  obtain ⟨-, -, hball', -, -, hdom'⟩ := T.point_facts (conjV w) (T.dom_conj w hw)
  have hXs : l3Xs S0 T.Ψ (wo (conjV w)) (wy (conjV w)) = conjV (l3Xs S0 T.Ψ (wo w) (wy w)) := by
    unfold l3Xs
    rw [wo_conjV, wy_conjV, slowRestrict_conjV]
    exact T.Ψ_conj _ _ hmem
  have hA : Fin.append (wo (conjV w)) (l3Xs S0 T.Ψ (wo (conjV w)) (wy (conjV w))) =
      conjV (Fin.append (wo w) (l3Xs S0 T.Ψ (wo w) (wy w))) := by
    rw [hXs, wo_conjV, append_conjV]
  have hh : l3h S0 T.F T.D T.Ws T.Ψ (wo (conjV w)) (wy (conjV w)) =
      conj (l3h S0 T.F T.D T.Ws T.Ψ (wo w) (wy w)) := by
    unfold l3h; rw [hA]; exact T.shift_sym _ hball
  have hX : l3X S0 T.F T.D T.Ws T.β T.Ψ (wo (conjV w)) (wy (conjV w)) =
      conjV (l3X S0 T.F T.D T.Ws T.β T.Ψ (wo w) (wy w)) := by
    funext j
    by_cases hj : j ∈ S0
    · simp only [l3X, hj, dite_true, hXs, conjV]
    · simp only [l3X, hj, dite_false]
      rw [hh]
      simp only [wy_conjV, conjV, l3X, hj, dite_false]
      rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]
  have hargs : Fin.append (Fin.append (wo (conjV w))
      (l3X S0 T.F T.D T.Ws T.β T.Ψ (wo (conjV w)) (wy (conjV w)))) (fun _ : Fin 1 => (0 : ℂ)) =
      conjV (Fin.append (Fin.append (wo w) (l3X S0 T.F T.D T.Ws T.β T.Ψ (wo w) (wy w)))
        (fun _ : Fin 1 => (0 : ℂ))) := by
    rw [hX, wo_conjV, append_conjV]
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simp [conjV]
    · simp [conjV]
  have hF : T.F.value (Fin.append (Fin.append (wo (conjV w))
      (l3X S0 T.F T.D T.Ws T.β T.Ψ (wo (conjV w)) (wy (conjV w)))) (fun _ : Fin 1 => (0 : ℂ))) =
      conj (T.F.value (Fin.append (Fin.append (wo w) (l3X S0 T.F T.D T.Ws T.β T.Ψ (wo w) (wy w)))
        (fun _ : Fin 1 => (0 : ℂ)))) := by
    rw [hargs]; exact T.sym _ hdom (by rw [← hargs]; exact hdom')
  obtain ⟨hsd, -, -⟩ := T.slow_facts _ hball
  obtain ⟨hsd', -, -⟩ := T.slow_facts _ hball'
  have hS : slowFactor T.F S0 (Fin.append (wo (conjV w)) (l3Xs S0 T.Ψ (wo (conjV w)) (wy (conjV w)))) =
      conj (slowFactor T.F S0 (Fin.append (wo w) (l3Xs S0 T.Ψ (wo w) (wy w)))) := by
    unfold slowFactor
    rw [hA, slowArgs_conjV]
    exact T.sym _ hsd (by rw [← slowArgs_conjV, ← hA]; exact hsd')
  unfold l3Value
  rw [hF, hS, map_mul, map_inv₀]

/-- The straightened factor as a bounded analytic field. -/
def field : BoundedAnalyticField (k + r + 1) where
  domain := T.dom
  domain_open := T.dom_open
  value := l3Value S0 T.F T.D T.Ws T.β T.Ψ
  analytic := T.l3Value_analytic
  bound := T.F.bound * (4 / 3)
  bound_positive := by have := T.F.bound_positive; positivity
  bounded := T.l3Value_bound
  real_values := by
    intro x hx
    apply im_eq_zero_of_conj (g := l3Value S0 T.F T.D T.Ws T.β T.Ψ) x
    exact T.l3Value_conj _ hx

theorem field_value (w : ComplexSpace (k + r + 1)) :
    T.field.value w = l3Value S0 T.F T.D T.Ws T.β T.Ψ w := rfl

end L3Setup

#print axioms L3Setup.Ψ_conj
#print axioms L3Setup.l3Value_conj
#print axioms L3Setup.field

end Hilbert16.TerminalAnnuli

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorAnalytic
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3PathODE
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SpecData
/-!
# The flat straightened factor

Subtracting the value with the fast profiles removed and adding one gives a
bounded analytic field on the same domain which equals the straightened
factor there and is identically one at fast-zero arguments, with no domain
condition. One-rate passages of this field need no normalization hypothesis
along their trajectories.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped ComplexConjugate

namespace L3Setup

variable {k r : ℕ} {S0 : Finset (Fin r)} (T : L3Setup k r S0)

/-- Remove the fast profiles of factor arguments. -/
def fast0 (S0 : Finset (Fin r)) (w : ComplexSpace (k + r + 1)) : ComplexSpace (k + r + 1) :=
  Fin.append (Fin.append (wo w) (fun j => if j ∈ S0 then wy w j else 0)) (fun _ : Fin 1 => 0)

@[simp] theorem wo_fast0 (w : ComplexSpace (k + r + 1)) : wo (fast0 S0 w) = wo w := by
  simp [fast0]

@[simp] theorem wy_fast0 (w : ComplexSpace (k + r + 1)) :
    wy (fast0 S0 w) = fun j => if j ∈ S0 then wy w j else 0 := by
  simp [fast0]

theorem fast0_analytic (w : ComplexSpace (k + r + 1)) :
    AnalyticAt ℂ (fast0 (k := k) S0) w := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) l
    · simp only [fast0, Fin.append_left, wo]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + r + 1) => ℂ) _).analyticAt w
    · simp only [fast0, Fin.append_left, Fin.append_right, wy]
      by_cases hm : m ∈ S0
      · simp only [hm, ite_true]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + r + 1) => ℂ) _).analyticAt w
      · simp only [hm, ite_false]
        exact analyticAt_const
  · simp only [fast0, Fin.append_right]
    exact analyticAt_const

theorem fast0_mem (w : ComplexSpace (k + r + 1)) (hw : w ∈ T.dom) : fast0 S0 w ∈ T.dom := by
  obtain ⟨ho, hs, hf⟩ := hw
  refine ⟨?_, ?_, ?_⟩
  · show ‖wo (fast0 S0 w) - T.o0‖ < T.δ / 2
    rw [wo_fast0]; exact ho
  · show ‖slowRestrict S0 (wy (fast0 S0 w))‖ < T.r0
    have e : slowRestrict S0 (wy (fast0 S0 w)) = slowRestrict S0 (wy w) := by
      funext i
      simp [slowRestrict]
    rw [e]; exact hs
  · intro j hj
    show ‖wy (fast0 S0 w) j‖ < T.rF
    simp [hj, T.rF_pos]

theorem conjV_fast0 (w : ComplexSpace (k + r + 1)) :
    conjV (fast0 S0 w) = fast0 S0 (conjV w) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) l
    · simp [fast0, conjV, wo]
    · by_cases hm : m ∈ S0 <;> simp [fast0, conjV, wy, hm]
  · simp [fast0, conjV]

theorem l3Value_congr {w w' : ComplexSpace (k + r + 1)} (ho : wo w = wo w') (hy : wy w = wy w') :
    l3Value S0 T.F T.D T.Ws T.β T.Ψ w = l3Value S0 T.F T.D T.Ws T.β T.Ψ w' := by
  unfold l3Value; rw [ho, hy]

/-- The flat straightened factor. -/
def flatField : BoundedAnalyticField (k + r + 1) where
  domain := T.dom
  domain_open := T.dom_open
  value := fun w => 1 + (l3Value S0 T.F T.D T.Ws T.β T.Ψ w -
    l3Value S0 T.F T.D T.Ws T.β T.Ψ (fast0 S0 w))
  analytic := by
    intro w hw
    have h1 := T.l3Value_analytic w hw
    have h2 : AnalyticAt ℂ (fun w => l3Value S0 T.F T.D T.Ws T.β T.Ψ (fast0 S0 w)) w :=
      AnalyticAt.comp (g := l3Value S0 T.F T.D T.Ws T.β T.Ψ) (f := fast0 S0)
        (T.l3Value_analytic _ (T.fast0_mem w hw)) (fast0_analytic w)
    exact analyticAt_const.add (h1.sub h2)
  bound := 1 + 2 * (T.F.bound * (4 / 3))
  bound_positive := by have := T.F.bound_positive; positivity
  bounded := by
    intro w hw
    have h1 := T.l3Value_bound w hw
    have h2 := T.l3Value_bound _ (T.fast0_mem w hw)
    calc ‖1 + (l3Value S0 T.F T.D T.Ws T.β T.Ψ w -
          l3Value S0 T.F T.D T.Ws T.β T.Ψ (fast0 S0 w))‖
        ≤ ‖(1 : ℂ)‖ + (‖l3Value S0 T.F T.D T.Ws T.β T.Ψ w‖ +
          ‖l3Value S0 T.F T.D T.Ws T.β T.Ψ (fast0 S0 w)‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ 1 + 2 * (T.F.bound * (4 / 3)) := by rw [norm_one]; linarith
  real_values := by
    intro x hx
    have hcx : conjV (complexify x) = complexify x := conjV_complexify x
    have h1 := real_of_conj hcx (T.l3Value_conj _ hx)
    have hf : conjV (fast0 S0 (complexify x)) = fast0 S0 (complexify x) := by
      rw [conjV_fast0, hcx]
    have h2 := real_of_conj hf (T.l3Value_conj _ (T.fast0_mem _ hx))
    show (1 + (l3Value S0 T.F T.D T.Ws T.β T.Ψ (complexify x) -
      l3Value S0 T.F T.D T.Ws T.β T.Ψ (fast0 S0 (complexify x)))).im = 0
    rw [h1, h2]
    simp

theorem flatField_value (w : ComplexSpace (k + r + 1)) :
    T.flatField.value w = 1 + (l3Value S0 T.F T.D T.Ws T.β T.Ψ w -
      l3Value S0 T.F T.D T.Ws T.β T.Ψ (fast0 S0 w)) := rfl

/-- The flat factor is one at fast-zero arguments, everywhere. -/
theorem flat_one (w : ComplexSpace (k + r + 1)) (hw : ∀ j ∉ S0, wy w j = 0) :
    T.flatField.value w = 1 := by
  rw [flatField_value]
  have e : l3Value S0 T.F T.D T.Ws T.β T.Ψ (fast0 S0 w) = l3Value S0 T.F T.D T.Ws T.β T.Ψ w := by
    apply T.l3Value_congr (wo_fast0 w)
    rw [wy_fast0]
    funext j
    by_cases hj : j ∈ S0
    · simp [hj]
    · simp [hj, hw j hj]
  rw [e]; ring

/-- The flat factor agrees with the straightened factor on its domain. -/
theorem flat_eq (w : ComplexSpace (k + r + 1)) (hw : w ∈ T.dom) :
    T.flatField.value w = T.field.value w := by
  rw [flatField_value, field_value]
  have h := l3_value_one T _ (T.fast0_mem w hw) (fun j hj => by rw [wy_fast0]; simp [hj])
  rw [field_value] at h
  rw [h]; ring

/-- Real flatness: the flat factor is one at real fast-zero arguments. -/
theorem flat_realValue_one (x : Space (k + r + 1))
    (hx : ∀ j ∉ S0, x (Fin.castAdd 1 (Fin.natAdd k j)) = 0) :
    T.flatField.realValue x = 1 := by
  unfold BoundedAnalyticField.realValue
  rw [T.flat_one _ (fun j hj => by simp [wy, hx j hj])]
  simp

/-- Real agreement on the domain. -/
theorem flat_realValue_eq (x : Space (k + r + 1)) (hx : complexify x ∈ T.dom) :
    T.flatField.realValue x = T.field.realValue x := by
  unfold BoundedAnalyticField.realValue
  have := T.flat_eq _ hx
  exact congrArg Complex.re this

#print axioms flatField
#print axioms flat_one
#print axioms flat_eq
#print axioms flat_realValue_one
#print axioms flat_realValue_eq

end L3Setup

end Hilbert16.TerminalAnnuli

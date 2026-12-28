import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.Barrier
import Hilbert16.ProjectionCount.ExpressionAnalytic
import Hilbert16.ProjectionCount.ExpressionDeterminant
/-!
# Substitution of retained differential expressions

Linear coordinate changes and regular representatives of the equation and
margin atoms induce substitution of every differential and algebraic expression.
The substitution retains every original divisor restriction, including when
the ambient coordinate space has dimension zero.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set Filter
open scoped BigOperators Topology

variable {a n m extra : ℕ} {S : OpenSystem a n m}

/-- A component of a linear coordinate map as a finite expression. -/
def linearMapExpression {d : ℕ} (C : Space (a + n + extra) →L[ℝ] Space d)
    (j : Fin d) : Expression S extra :=
  sumExpression fun i => .mul (.constant (C (Pi.single i 1) j)) (.coordinate i)

theorem linearMapExpression_eval {d : ℕ}
    (C : Space (a + n + extra) →L[ℝ] Space d) (j : Fin d)
    (z : Space (a + n + extra)) :
    (linearMapExpression (S := S) C j).eval z = C z j := by
  have hz : (∑ i, z i • (Pi.single i 1 : Space (a + n + extra))) = z := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using Finset.univ_sum_single z
  simp only [linearMapExpression, sumExpression_eval, Expression.eval]
  conv_rhs => rw [← hz, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem linearMapExpression_regularAt {d : ℕ}
    (C : Space (a + n + extra) →L[ℝ] Space d) (j : Fin d)
    (z : Space (a + n + extra)) :
    (linearMapExpression (S := S) C j).RegularAt z := by
  simp [linearMapExpression, Expression.RegularAt]

/-- Data replacing equation and margin atoms under a linear change of all
independent coordinates, with the original domains and regularity retained. -/
structure ExpressionSubstitution {b k l : ℕ} (T : OpenSystem b k l)
    (S : OpenSystem a n m) (extra more : ℕ) where
  coordinates : Space (b + k + more) ≃L[ℝ] Space (a + n + extra)
  equation : Fin l → Expression S extra
  margin : Fin T.marginCount → Expression S extra
  domain_map : ∀ z, T.original more z ∈ T.domain →
    S.original extra (coordinates z) ∈ S.domain
  equation_regularAt : ∀ z, T.original more z ∈ T.domain →
    ∀ j, (equation j).RegularAt (coordinates z)
  equation_eval : ∀ z, T.original more z ∈ T.domain →
    ∀ j, (equation j).eval (coordinates z) = T.equation (T.original more z) j
  margin_regularAt : ∀ z, T.original more z ∈ T.domain →
    ∀ j, (margin j).RegularAt (coordinates z)
  margin_eval : ∀ z, T.original more z ∈ T.domain →
    ∀ j, (margin j).eval (coordinates z) = T.margin j (T.original more z)

namespace ExpressionSubstitution

variable {b k l more : ℕ} {T : OpenSystem b k l}

/-- Substitute atoms and transform differentiation by the constant chain rule.
The zero multiple of the child retains its regularity independently of the
number of terms in the directional derivative. -/
def translate (σ : ExpressionSubstitution T S extra more) :
    Expression T more → Expression S extra
  | .constant v => .constant v
  | .coordinate j => linearMapExpression σ.coordinates.symm.toContinuousLinearMap j
  | .equation j => σ.equation j
  | .margin j => σ.margin j
  | .add f g => .add (σ.translate f) (σ.translate g)
  | .mul f g => .mul (σ.translate f) (σ.translate g)
  | .inv f => .inv (σ.translate f)
  | .differentiate j f => .add (.mul (.constant 0) (σ.translate f))
      (directionalDerivativeExpression (σ.coordinates (Pi.single j 1)) (σ.translate f))

/-- Substitution preserves regularity exactly and evaluation at every regular
point over the source domain. -/
theorem translate_regularAt_eval (σ : ExpressionSubstitution T S extra more)
    (f : Expression T more) :
    ∀ (z : Space (b + k + more)), T.original more z ∈ T.domain →
      ((σ.translate f).RegularAt (σ.coordinates z) ↔ f.RegularAt z) ∧
        (f.RegularAt z → (σ.translate f).eval (σ.coordinates z) = f.eval z) := by
  induction f with
  | constant v => intro z hz; exact ⟨Iff.rfl, fun _ => rfl⟩
  | coordinate j =>
      intro z hz
      refine ⟨iff_true_intro (linearMapExpression_regularAt _ _ _), fun _ => ?_⟩
      simp only [translate, linearMapExpression_eval, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, Expression.eval]
  | equation j =>
      intro z hz
      exact ⟨iff_true_intro (σ.equation_regularAt z hz j), fun _ => σ.equation_eval z hz j⟩
  | margin j =>
      intro z hz
      exact ⟨iff_true_intro (σ.margin_regularAt z hz j), fun _ => σ.margin_eval z hz j⟩
  | add f g ihf ihg =>
      intro z hz
      obtain ⟨hfr, hfe⟩ := ihf z hz
      obtain ⟨hgr, hge⟩ := ihg z hz
      refine ⟨hfr.and hgr, fun h => ?_⟩
      change (σ.translate f).eval (σ.coordinates z) + (σ.translate g).eval (σ.coordinates z) =
        f.eval z + g.eval z
      rw [hfe h.1, hge h.2]
  | mul f g ihf ihg =>
      intro z hz
      obtain ⟨hfr, hfe⟩ := ihf z hz
      obtain ⟨hgr, hge⟩ := ihg z hz
      refine ⟨hfr.and hgr, fun h => ?_⟩
      change (σ.translate f).eval (σ.coordinates z) * (σ.translate g).eval (σ.coordinates z) =
        f.eval z * g.eval z
      rw [hfe h.1, hge h.2]
  | inv f ih =>
      intro z hz
      obtain ⟨hfr, hfe⟩ := ih z hz
      constructor
      · change ((σ.translate f).RegularAt (σ.coordinates z) ∧
          (σ.translate f).eval (σ.coordinates z) ≠ 0) ↔ f.RegularAt z ∧ f.eval z ≠ 0
        constructor
        · intro h
          have hf := hfr.mp h.1
          exact ⟨hf, by simpa only [hfe hf] using h.2⟩
        · intro h
          exact ⟨hfr.mpr h.1, by simpa only [hfe h.1] using h.2⟩
      · intro h
        change ((σ.translate f).eval (σ.coordinates z))⁻¹ = (f.eval z)⁻¹
        rw [hfe h.1]
  | differentiate j f ih =>
      intro z hz
      obtain ⟨hfr, _⟩ := ih z hz
      constructor
      · change ((True ∧ (σ.translate f).RegularAt (σ.coordinates z)) ∧
          (directionalDerivativeExpression (σ.coordinates (Pi.single j 1))
            (σ.translate f)).RegularAt (σ.coordinates z)) ↔ f.RegularAt z
        constructor
        · exact fun h => hfr.mp h.1.2
        · intro h
          have hf := hfr.mpr h
          exact ⟨⟨trivial, hf⟩, directionalDerivativeExpression_regularAt _ _ _ hf⟩
      · intro hf
        have hopen : IsOpen (σ.coordinates.symm ⁻¹' expressionDomain f) :=
          (expressionDomain_isOpen f).preimage σ.coordinates.symm.continuous
        have hneigh : σ.coordinates.symm ⁻¹' expressionDomain f ∈ 𝓝 (σ.coordinates z) :=
          hopen.mem_nhds (by simpa only [mem_preimage,
            ContinuousLinearEquiv.symm_apply_apply] using (show z ∈ expressionDomain f from ⟨hz, hf⟩))
        have hevent : (σ.translate f).eval =ᶠ[𝓝 (σ.coordinates z)]
            f.eval ∘ σ.coordinates.symm := by
          filter_upwards [hneigh] with w hw
          simpa only [ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply] using
            (ih (σ.coordinates.symm w) hw.1).2 hw.2
        have hdiff : DifferentiableAt ℝ f.eval z :=
          (expression_analyticAt f hz hf).differentiableAt
        have hdiff' : HasFDerivAt f.eval (fderiv ℝ f.eval z)
            (σ.coordinates.symm (σ.coordinates z)) := by
          simpa only [ContinuousLinearEquiv.symm_apply_apply] using hdiff.hasFDerivAt
        have hcomp := hdiff'.comp (σ.coordinates z)
          σ.coordinates.symm.toContinuousLinearMap.hasFDerivAt
        change 0 * (σ.translate f).eval (σ.coordinates z) +
          (directionalDerivativeExpression (σ.coordinates (Pi.single j 1))
            (σ.translate f)).eval (σ.coordinates z) =
          fderiv ℝ f.eval z (Pi.single j 1)
        rw [zero_mul, zero_add, directionalDerivativeExpression_eval, hevent.fderiv_eq]
        have hcomp' : fderiv ℝ (f.eval ∘ σ.coordinates.symm) (σ.coordinates z) =
            (fderiv ℝ f.eval z).comp σ.coordinates.symm.toContinuousLinearMap := by
          simpa only [ContinuousLinearEquiv.symm_apply_apply] using hcomp.fderiv
        rw [hcomp', ContinuousLinearMap.comp_apply]
        simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

theorem translate_regularAt (σ : ExpressionSubstitution T S extra more)
    (f : Expression T more) {z : Space (b + k + more)}
    (hz : T.original more z ∈ T.domain) :
    (σ.translate f).RegularAt (σ.coordinates z) ↔ f.RegularAt z :=
  (σ.translate_regularAt_eval f z hz).1

theorem translate_eval (σ : ExpressionSubstitution T S extra more)
    (f : Expression T more) {z : Space (b + k + more)}
    (hz : T.original more z ∈ T.domain) (hf : f.RegularAt z) :
    (σ.translate f).eval (σ.coordinates z) = f.eval z :=
  (σ.translate_regularAt_eval f z hz).2 hf

end ExpressionSubstitution

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.linearMapExpression_eval
#print axioms Hilbert16.ProjectionCount.ExpressionSubstitution.translate_regularAt_eval
#print axioms Hilbert16.ProjectionCount.ExpressionSubstitution.translate_regularAt
#print axioms Hilbert16.ProjectionCount.ExpressionSubstitution.translate_eval

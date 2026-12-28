import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.Barrier
import Hilbert16.ProjectionCount.BlockDerivative
import Hilbert16.ProjectionCount.ExpressionAnalytic
import Hilbert16.ProjectionCount.ExpressionRename
import Hilbert16.ProjectionCount.ExpressionSubstitution
import Hilbert16.ProjectionCount.GeneratedLift
import Hilbert16.ProjectionCount.GeneratedSubstitution
import Hilbert16.ProjectionCount.MultiplierDeterminant
import Hilbert16.ProjectionCount.MultiplierRegularity
import Hilbert16.ProjectionCount.MultiplierSystem
import Hilbert16.ProjectionCount.RetainedProjection
import Hilbert16.ProjectionCount.ZeroLevelChart
/-!
# Absolute zero closure of regular multiplier systems

Every differential expression in a regular multiplier system can be expressed
in the original grammar while retaining the multipliers and every later added
coordinate. Flattening these expressions transfers absolute isolated-zero
finiteness to the multiplier system.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set

/-- Extend the multiplier coordinate change while retaining later coordinates. -/
def extendedMultiplierCoordinates (b r n m more : ℕ) :
    Space ((b + ((r + n) + m)) + more) ≃L[ℝ] Space (((b + r) + n) + (m + more)) :=
  (appendCoordinates (b + ((r + n) + m)) more).symm.trans
    (((multiplierAmbientCoordinates b r n m).prodCongr
      (ContinuousLinearEquiv.refl ℝ (Space more))).trans
      ((appendCoordinates (((b + r) + n) + m) more).trans
        (((regroupCoordinates ((b + r) + n) m more).symm).trans
          (appendCoordinates ((b + r) + n) (m + more)))))

theorem extendedMultiplierCoordinates_append {b r n m more : ℕ}
    (u : Space (b + ((r + n) + m))) (v : Space more) :
    extendedMultiplierCoordinates b r n m more (Fin.append u v) =
      Fin.append (parameterCoordinates (multiplierAmbientCoordinates b r n m u))
        (Fin.append (fun j => multiplierAmbientCoordinates b r n m u
          (Fin.natAdd ((b + r) + n) j)) v) := by
  have hp : parameterCoordinates (Fin.append u v) = u := by
    ext j
    change (Fin.append u v) (Fin.castAdd more j) = u j
    simp only [Fin.append_left]
  simp [extendedMultiplierCoordinates]
  rw [hp]

/-- Projecting out only the later coordinates recovers the original multiplier
coordinate change, with all its original coordinates and multipliers retained. -/
theorem extendedMultiplierCoordinates_project {b r n m more : ℕ}
    (z : Space ((b + ((r + n) + m)) + more)) :
    (RetainedCoordinateEmbedding.append ((b + r) + n) m more).project
      (extendedMultiplierCoordinates b r n m more z) =
        multiplierAmbientCoordinates b r n m (parameterCoordinates z) := by
  obtain ⟨⟨u, v⟩, rfl⟩ := (appendCoordinates (b + ((r + n) + m)) more).surjective z
  rw [appendCoordinates_apply, extendedMultiplierCoordinates_append,
    RetainedCoordinateEmbedding.append_project]
  change Fin.append
    (fun j => multiplierAmbientCoordinates b r n m u (Fin.castAdd m j))
    (fun j => multiplierAmbientCoordinates b r n m u (Fin.natAdd ((b + r) + n) j)) =
      multiplierAmbientCoordinates b r n m (fun j => (Fin.append u v) (Fin.castAdd more j))
  simp only [Fin.append_left]
  exact Fin.append_castAdd_natAdd

theorem extendedMultiplierCoordinates_original {b r n m more : ℕ}
    (S : OpenSystem (b + r) n m) (z : Space ((b + ((r + n) + m)) + more)) :
    S.original (m + more) (extendedMultiplierCoordinates b r n m more z) =
      S.original m (multiplierAmbientCoordinates b r n m (parameterCoordinates z)) := by
  rw [← original_coordinateProjection S
    (RetainedCoordinateEmbedding.append ((b + r) + n) m more),
    extendedMultiplierCoordinates_project]

/-- The margins of the multiplier system represented in the original grammar. -/
def multiplierMarginExpressions {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n)) :
    Fin (S.marginCount + 1) → Expression S m :=
  Fin.addCases (fun j => .margin j) (fun _ : Fin 1 =>
    .mul (multiplierDeterminantExpression S directions ell)
      (multiplierDeterminantExpression S directions ell))

theorem multiplierMarginExpressions_regularAt {b r n m : ℕ}
    (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n))
    {z : Space (((b + r) + n) + m)} (hz : S.original m z ∈ S.domain)
    (j : Fin (S.marginCount + 1)) :
    (multiplierMarginExpressions S directions ell j).RegularAt z := by
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [multiplierMarginExpressions, Expression.RegularAt]
  · intro i
    have hd := multiplierDeterminantExpression_regularAt S directions ell hz
    simpa only [multiplierMarginExpressions, Fin.addCases_right, Expression.RegularAt] using
      And.intro hd hd

theorem multiplierMarginExpressions_eval {b r n m : ℕ}
    (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n))
    (u : Space (b + ((r + n) + m))) (j : Fin (S.marginCount + 1)) :
    (multiplierMarginExpressions S directions ell j).eval (multiplierAmbientCoordinates b r n m u) =
      (regularMultiplierSystem S directions ell).margin j u := by
  refine Fin.addCases ?_ ?_ j <;> intro i <;>
    simp [multiplierMarginExpressions, regularMultiplierSystem, regularMultiplierMargin,
      Expression.eval, pow_two]

theorem extendedMultiplierCoordinates_domain {b r n m more : ℕ}
    (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n))
    {z : Space ((b + ((r + n) + m)) + more)}
    (hz : (regularMultiplierSystem S directions ell).original more z ∈
      (regularMultiplierSystem S directions ell).domain) :
    S.original (m + more) (extendedMultiplierCoordinates b r n m more z) ∈ S.domain := by
  rw [extendedMultiplierCoordinates_original]
  exact hz.1

/-- Substitute all equation and margin atoms of a multiplier system into the
original grammar, under the extended ambient coordinate change. -/
def multiplierExpressionSubstitution {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n)) (more : ℕ) :
    ExpressionSubstitution (regularMultiplierSystem S directions ell) S (m + more) more where
  coordinates := extendedMultiplierCoordinates b r n m more
  equation := fun j => liftExpression more (multiplierEquationExpressions S directions ell j)
  margin := fun j => liftExpression more (multiplierMarginExpressions S directions ell j)
  domain_map := fun _ hz => extendedMultiplierCoordinates_domain S directions ell hz
  equation_regularAt := by
    intro z hz j
    rw [liftExpression_regularAt more _ (extendedMultiplierCoordinates_domain S directions ell hz),
      extendedMultiplierCoordinates_project]
    exact multiplierEquationExpressions_regularAt S directions ell hz.1 j
  equation_eval := by
    intro z hz j
    have hr : (multiplierEquationExpressions S directions ell j).RegularAt
        ((RetainedCoordinateEmbedding.append ((b + r) + n) m more).project
          (extendedMultiplierCoordinates b r n m more z)) := by
      rw [extendedMultiplierCoordinates_project]
      exact multiplierEquationExpressions_regularAt S directions ell hz.1 j
    rw [liftExpression_eval more _ (extendedMultiplierCoordinates_domain S directions ell hz) hr,
      extendedMultiplierCoordinates_project, multiplierEquationExpressions_eval]
    rfl
  margin_regularAt := by
    intro z hz j
    rw [liftExpression_regularAt more _ (extendedMultiplierCoordinates_domain S directions ell hz),
      extendedMultiplierCoordinates_project]
    exact multiplierMarginExpressions_regularAt S directions ell hz.1 j
  margin_eval := by
    intro z hz j
    have hr : (multiplierMarginExpressions S directions ell j).RegularAt
        ((RetainedCoordinateEmbedding.append ((b + r) + n) m more).project
          (extendedMultiplierCoordinates b r n m more z)) := by
      rw [extendedMultiplierCoordinates_project]
      exact multiplierMarginExpressions_regularAt S directions ell hz.1 j
    rw [liftExpression_eval more _ (extendedMultiplierCoordinates_domain S directions ell hz) hr,
      extendedMultiplierCoordinates_project]
    exact multiplierMarginExpressions_eval S directions ell (parameterCoordinates z) j

/-- The lifted base restrictions retain exactly the multiplier system domain. -/
theorem multiplierSubstitution_base_domain_iff {b r n m : ℕ}
    (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n))
    (more : ℕ) (z : Space ((b + ((r + n) + m)) + more)) :
    (multiplierExpressionSubstitution S directions ell more).coordinates z ∈
        (liftGenerated more (regularMultiplierGenerated S directions ell)).domain ↔
      (regularMultiplierSystem S directions ell).original more z ∈
        (regularMultiplierSystem S directions ell).domain := by
  rw [liftGenerated_domain_iff]
  change (RetainedCoordinateEmbedding.append ((b + r) + n) m more).project
      (extendedMultiplierCoordinates b r n m more z) ∈
        (regularMultiplierGenerated S directions ell).domain ↔ _
  rw [extendedMultiplierCoordinates_project]
  rfl

/-- The lifted base zero locus retains exactly the multiplier system zeros. -/
theorem multiplierSubstitution_base_zeros_iff {b r n m : ℕ}
    (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n))
    (more : ℕ) (z : Space ((b + ((r + n) + m)) + more)) :
    (multiplierExpressionSubstitution S directions ell more).coordinates z ∈
        (liftGenerated more (regularMultiplierGenerated S directions ell)).zeros ↔
      (regularMultiplierSystem S directions ell).original more z ∈
        (regularMultiplierSystem S directions ell).zeros := by
  rw [liftGenerated_zeros_iff]
  change (RetainedCoordinateEmbedding.append ((b + r) + n) m more).project
      (extendedMultiplierCoordinates b r n m more z) ∈
        (regularMultiplierGenerated S directions ell).zeros ↔ _
  rw [extendedMultiplierCoordinates_project, regularMultiplierSystem_zeros]
  rfl

/-- Absolute isolated-zero finiteness is inherited by the admissible regular
multiplier system, with all added coordinates and restrictions retained. -/
theorem regularMultiplierSystem_absoluteZeroClosure {b r n m : ℕ}
    (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n))
    (hS : S.AbsoluteZeroClosure) :
    (regularMultiplierSystem S directions ell).AbsoluteZeroClosure := by
  apply absoluteZeroClosure_of_substitutions hS
  intro more
  exact ⟨m + more, multiplierExpressionSubstitution S directions ell more,
    liftGenerated more (regularMultiplierGenerated S directions ell),
    multiplierSubstitution_base_domain_iff S directions ell more,
    multiplierSubstitution_base_zeros_iff S directions ell more⟩

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.extendedMultiplierCoordinates_project
#print axioms Hilbert16.ProjectionCount.multiplierExpressionSubstitution
#print axioms Hilbert16.ProjectionCount.multiplierSubstitution_base_domain_iff
#print axioms Hilbert16.ProjectionCount.multiplierSubstitution_base_zeros_iff
#print axioms Hilbert16.ProjectionCount.regularMultiplierSystem_absoluteZeroClosure

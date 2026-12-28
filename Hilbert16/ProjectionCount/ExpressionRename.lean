import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.ExpressionAnalytic
/-!
# Retained coordinate renaming of expressions

Adding unused independent coordinates preserves differential expressions and
their regularity conditions. More generally, any injective coordinate renaming
that retains the original coordinates has this property on the source domain.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set Filter
open scoped Topology

/-- An embedding of independent coordinates that fixes the original prefix. -/
structure RetainedCoordinateEmbedding (base extra extra' : ℕ) where
  index : Fin (base + extra) → Fin (base + extra')
  injective : Function.Injective index
  preserves_original : ∀ j : Fin base, index (Fin.castAdd extra j) = Fin.castAdd extra' j

namespace RetainedCoordinateEmbedding

/-- Recover the old independent coordinates from the enlarged coordinate space. -/
def project {base extra extra' : ℕ} (c : RetainedCoordinateEmbedding base extra extra') :
    Space (base + extra') →L[ℝ] Space (base + extra) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (c.index j)

@[simp] theorem project_apply {base extra extra' : ℕ}
    (c : RetainedCoordinateEmbedding base extra extra') (z : Space (base + extra'))
    (j : Fin (base + extra)) : c.project z j = z (c.index j) := rfl

theorem project_single {base extra extra' : ℕ}
    (c : RetainedCoordinateEmbedding base extra extra') (j : Fin (base + extra)) :
    c.project (Pi.single (c.index j) 1) = (Pi.single j 1 : Space (base + extra)) := by
  ext i
  simp [Pi.single_apply, c.injective.eq_iff]

/-- The natural embedding obtained by appending more unused coordinates. -/
def append (base extra more : ℕ) : RetainedCoordinateEmbedding base extra (extra + more) := by
  let ι : Fin (base + extra) → Fin (base + (extra + more)) :=
    Fin.addCases (Fin.castAdd (extra + more))
      (fun j => Fin.natAdd base (Fin.castAdd more j))
  refine ⟨ι, ?_, ?_⟩
  · have hv : ∀ i, (ι i).val = i.val := by
      intro i
      refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [ι]
    intro i j hij
    apply Fin.ext
    simpa only [hv] using congrArg Fin.val hij
  · intro j
    simp [ι]

@[simp] theorem append_project {base extra more : ℕ}
    (p : Space base) (x : Space extra) (w : Space more) :
    (append base extra more).project (Fin.append p (Fin.append x w)) = Fin.append p x := by
  ext j
  refine Fin.addCases ?_ ?_ j <;> intro i <;> simp [append]

end RetainedCoordinateEmbedding

variable {a n m extra extra' : ℕ} {S : OpenSystem a n m}

@[simp] theorem original_coordinateProjection
    (S : OpenSystem a n m) (c : RetainedCoordinateEmbedding (a + n) extra extra')
    (z : Space (a + n + extra')) :
    S.original extra (c.project z) = S.original extra' z := by
  ext j
  change z (c.index (Fin.castAdd extra j)) = z (Fin.castAdd extra' j)
  rw [c.preserves_original]

/-- Rename independent coordinates and derivative indices while keeping the
original equation and margin atoms. -/
def renameExpression (c : RetainedCoordinateEmbedding (a + n) extra extra') :
    Expression S extra → Expression S extra'
  | .constant v => .constant v
  | .coordinate j => .coordinate (c.index j)
  | .equation j => .equation j
  | .margin j => .margin j
  | .add f g => .add (renameExpression c f) (renameExpression c g)
  | .mul f g => .mul (renameExpression c f) (renameExpression c g)
  | .inv f => .inv (renameExpression c f)
  | .differentiate j f => .differentiate (c.index j) (renameExpression c f)

/-- Retained coordinate renaming preserves regularity and evaluation on the
original source domain. The two statements are proved together to handle inverses. -/
theorem renameExpression_regularAt_eval
    (c : RetainedCoordinateEmbedding (a + n) extra extra') (f : Expression S extra) :
    ∀ (z : Space (a + n + extra')), S.original extra' z ∈ S.domain →
      ((renameExpression c f).RegularAt z ↔ f.RegularAt (c.project z)) ∧
        (f.RegularAt (c.project z) → (renameExpression c f).eval z = f.eval (c.project z)) := by
  induction f with
  | constant v => intro z hz; exact ⟨Iff.rfl, fun _ => rfl⟩
  | coordinate j => intro z hz; exact ⟨Iff.rfl, fun _ => rfl⟩
  | equation j =>
      intro z hz
      refine ⟨Iff.rfl, fun _ => ?_⟩
      simp only [renameExpression, Expression.eval, original_coordinateProjection]
  | margin j =>
      intro z hz
      refine ⟨Iff.rfl, fun _ => ?_⟩
      simp only [renameExpression, Expression.eval, original_coordinateProjection]
  | add f g ihf ihg =>
      intro z hz
      obtain ⟨hfr, hfe⟩ := ihf z hz
      obtain ⟨hgr, hge⟩ := ihg z hz
      constructor
      · exact hfr.and hgr
      · intro h
        change (renameExpression c f).eval z + (renameExpression c g).eval z =
          f.eval (c.project z) + g.eval (c.project z)
        rw [hfe h.1, hge h.2]
  | mul f g ihf ihg =>
      intro z hz
      obtain ⟨hfr, hfe⟩ := ihf z hz
      obtain ⟨hgr, hge⟩ := ihg z hz
      constructor
      · exact hfr.and hgr
      · intro h
        change (renameExpression c f).eval z * (renameExpression c g).eval z =
          f.eval (c.project z) * g.eval (c.project z)
        rw [hfe h.1, hge h.2]
  | inv f ih =>
      intro z hz
      obtain ⟨hfr, hfe⟩ := ih z hz
      constructor
      · change ((renameExpression c f).RegularAt z ∧ (renameExpression c f).eval z ≠ 0) ↔
          f.RegularAt (c.project z) ∧ f.eval (c.project z) ≠ 0
        constructor
        · intro h
          have hf := hfr.mp h.1
          exact ⟨hf, by simpa only [hfe hf] using h.2⟩
        · intro h
          exact ⟨hfr.mpr h.1, by simpa only [hfe h.1] using h.2⟩
      · intro h
        change ((renameExpression c f).eval z)⁻¹ = (f.eval (c.project z))⁻¹
        rw [hfe h.1]
  | differentiate j f ih =>
      intro z hz
      obtain ⟨hfr, _⟩ := ih z hz
      refine ⟨hfr, ?_⟩
      intro hf
      have hsource : S.original extra (c.project z) ∈ S.domain := by
        simpa only [original_coordinateProjection] using hz
      have hopen : IsOpen (c.project ⁻¹' expressionDomain f) :=
        (expressionDomain_isOpen f).preimage c.project.continuous
      have hneigh : c.project ⁻¹' expressionDomain f ∈ 𝓝 z :=
        hopen.mem_nhds ⟨hsource, hf⟩
      have hevent : (renameExpression c f).eval =ᶠ[𝓝 z] f.eval ∘ c.project := by
        filter_upwards [hneigh] with w hw
        exact (ih w (by simpa only [original_coordinateProjection] using hw.1)).2 hw.2
      have hdiff : DifferentiableAt ℝ f.eval (c.project z) :=
        (expression_analyticAt f hsource hf).differentiableAt
      have hcomp := hdiff.hasFDerivAt.comp z c.project.hasFDerivAt
      change fderiv ℝ (renameExpression c f).eval z (Pi.single (c.index j) 1) =
        fderiv ℝ f.eval (c.project z) (Pi.single j 1)
      rw [hevent.fderiv_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply, c.project_single]

theorem renameExpression_regularAt
    (c : RetainedCoordinateEmbedding (a + n) extra extra') (f : Expression S extra)
    {z : Space (a + n + extra')} (hz : S.original extra' z ∈ S.domain) :
    (renameExpression c f).RegularAt z ↔ f.RegularAt (c.project z) :=
  (renameExpression_regularAt_eval c f z hz).1

theorem renameExpression_eval
    (c : RetainedCoordinateEmbedding (a + n) extra extra') (f : Expression S extra)
    {z : Space (a + n + extra')} (hz : S.original extra' z ∈ S.domain)
    (hf : f.RegularAt (c.project z)) :
    (renameExpression c f).eval z = f.eval (c.project z) :=
  (renameExpression_regularAt_eval c f z hz).2 hf

/-- Add any number of unused independent coordinates to an expression. -/
def liftExpression (more : ℕ) (f : Expression S extra) : Expression S (extra + more) :=
  renameExpression (RetainedCoordinateEmbedding.append (a + n) extra more) f

theorem liftExpression_regularAt (more : ℕ) (f : Expression S extra)
    {z : Space (a + n + (extra + more))} (hz : S.original (extra + more) z ∈ S.domain) :
    (liftExpression more f).RegularAt z ↔
      f.RegularAt ((RetainedCoordinateEmbedding.append (a + n) extra more).project z) :=
  renameExpression_regularAt _ f hz

theorem liftExpression_eval (more : ℕ) (f : Expression S extra)
    {z : Space (a + n + (extra + more))} (hz : S.original (extra + more) z ∈ S.domain)
    (hf : f.RegularAt ((RetainedCoordinateEmbedding.append (a + n) extra more).project z)) :
    (liftExpression more f).eval z =
      f.eval ((RetainedCoordinateEmbedding.append (a + n) extra more).project z) :=
  renameExpression_eval _ f hz hf

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.renameExpression_regularAt_eval
#print axioms Hilbert16.ProjectionCount.renameExpression_regularAt
#print axioms Hilbert16.ProjectionCount.renameExpression_eval
#print axioms Hilbert16.ProjectionCount.liftExpression_regularAt
#print axioms Hilbert16.ProjectionCount.liftExpression_eval

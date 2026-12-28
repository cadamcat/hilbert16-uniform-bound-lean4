import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Hilbert16.Blueprint.Systems
/-!
# Analyticity of retained differential expressions

Finite differential and algebraic expressions are analytic wherever the original
coordinates lie in the analytic domain and every divisor is nonzero. These
regular domains, including the domains of finite generated systems, are open.
-/

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint
open Hilbert16.Blueprint.OpenSystem
open Set
open scoped ContDiff

variable {a n m extra : ℕ} {S : OpenSystem a n m}

/-- Retaining original coordinates is an analytic linear operation. -/
theorem original_analytic (S : OpenSystem a n m) (extra : ℕ) :
    AnalyticOnNhd ℝ (S.original extra) univ := by
  intro z _
  exact AnalyticAt.pi fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd extra j)).analyticAt z

/-- Each expression is analytic at every regular point over the original domain.
In particular, differentiation in an independent coordinate preserves analyticity. -/
theorem expression_analyticAt (e : Expression S extra)
    {z : Space (a + n + extra)} (hz : S.original extra z ∈ S.domain)
    (he : e.RegularAt z) : AnalyticAt ℝ e.eval z := by
  induction e with
  | constant c => exact analyticAt_const
  | coordinate j => exact (ContinuousLinearMap.proj (R := ℝ) j).analyticAt z
  | equation j =>
      exact ((ContinuousLinearMap.proj (R := ℝ) j).analyticAt _).comp
        ((S.equation_analytic _ hz).comp (original_analytic S extra z (mem_univ z)))
  | margin j =>
      exact (S.margin_analytic j _ hz).comp (original_analytic S extra z (mem_univ z))
  | add f g hf hg => exact (hf he.1).add (hg he.2)
  | mul f g hf hg => exact (hf he.1).mul (hg he.2)
  | inv f hf => exact (hf he.1).inv he.2
  | differentiate j f hf =>
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).analyticAt _).comp
        (hf he).fderiv

/-- The regular domain keeps the original open restrictions and every divisor. -/
def expressionDomain (e : Expression S extra) : Set (Space (a + n + extra)) :=
  {z | S.original extra z ∈ S.domain ∧ e.RegularAt z}

theorem expression_analyticOnNhd (e : Expression S extra) :
    AnalyticOnNhd ℝ e.eval (expressionDomain e) :=
  fun _ hz => expression_analyticAt e hz.1 hz.2

/-- Regularity of a finite expression is an open condition inside the source domain. -/
theorem expressionDomain_isOpen (e : Expression S extra) :
    IsOpen (expressionDomain e) := by
  have hsource : IsOpen ((S.original extra) ⁻¹' S.domain) :=
    S.domain_open.preimage (original_analytic S extra).continuous
  induction e with
  | constant c => simpa [expressionDomain, Expression.RegularAt, preimage] using hsource
  | coordinate j => simpa [expressionDomain, Expression.RegularAt, preimage] using hsource
  | equation j => simpa [expressionDomain, Expression.RegularAt, preimage] using hsource
  | margin j => simpa [expressionDomain, Expression.RegularAt, preimage] using hsource
  | add f g hf hg =>
      convert hf.inter hg using 1
      ext z
      simp only [expressionDomain, Expression.RegularAt, mem_ofPred_eq, mem_inter_iff]
      tauto
  | mul f g hf hg =>
      convert hf.inter hg using 1
      ext z
      simp only [expressionDomain, Expression.RegularAt, mem_ofPred_eq, mem_inter_iff]
      tauto
  | inv f hf =>
      convert (expression_analyticOnNhd f).continuousOn.isOpen_inter_preimage hf
        (isOpen_ne (x := (0 : ℝ))) using 1
      ext z
      simp only [expressionDomain, Expression.RegularAt, mem_ofPred_eq,
        mem_inter_iff, mem_preimage]
      tauto
  | differentiate j f hf => exact hf

/-- Generated expressions are smooth on their regular domains. -/
theorem expression_contDiffOn (e : Expression S extra) :
    ContDiffOn ℝ ∞ e.eval (expressionDomain e) :=
  (expression_analyticOnNhd e).contDiffOn_of_completeSpace

/-- Finitely many regularity and strict margin restrictions define an open set. -/
theorem generated_domain_isOpen (G : Generated S extra) : IsOpen G.domain := by
  classical
  let source : Set (Space (a + n + extra)) := (S.original extra) ⁻¹' S.domain
  let positive : Expression S extra → Set (Space (a + n + extra)) :=
    fun e => expressionDomain e ∩ e.eval ⁻¹' Ioi 0
  have hsource : IsOpen source :=
    S.domain_open.preimage (original_analytic S extra).continuous
  have hpositive (e : Expression S extra) : IsOpen (positive e) :=
    (expression_analyticOnNhd e).continuousOn.isOpen_inter_preimage
      (expressionDomain_isOpen e) isOpen_Ioi
  have hdom : G.domain = source ∩
      (⋂ e ∈ G.equations.toFinset, expressionDomain e) ∩
      (⋂ e ∈ G.margins.toFinset, positive e) := by
    ext z
    simp only [Generated.domain, mem_ofPred_eq, source, positive, expressionDomain,
      mem_inter_iff, mem_iInter, List.mem_toFinset, mem_preimage, mem_Ioi]
    constructor
    · intro hz
      exact ⟨⟨hz.1, fun e he => ⟨hz.1, hz.2.1 e he⟩⟩,
        fun e he => ⟨⟨hz.1, (hz.2.2 e he).1⟩, (hz.2.2 e he).2⟩⟩
    · intro hz
      exact ⟨hz.1.1, (fun e he => (hz.1.2 e he).2),
        fun e he => ⟨(hz.2 e he).1.2, (hz.2 e he).2⟩⟩
  rw [hdom]
  exact (hsource.inter (isOpen_biInter_finset fun e _ => expressionDomain_isOpen e)).inter
    (isOpen_biInter_finset fun e _ => hpositive e)

/-- Every retained generated equation is analytic on the generated domain. -/
theorem generated_equation_analytic (G : Generated S extra)
    (e : Expression S extra) (he : e ∈ G.equations) :
    AnalyticOnNhd ℝ e.eval G.domain :=
  fun _ hz => expression_analyticAt e hz.1 (hz.2.1 e he)

/-- Every retained generated margin is analytic on the generated domain. -/
theorem generated_margin_analytic (G : Generated S extra)
    (e : Expression S extra) (he : e ∈ G.margins) :
    AnalyticOnNhd ℝ e.eval G.domain :=
  fun _ hz => expression_analyticAt e hz.1 (hz.2.2 e he).1

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.expression_analyticAt
#print axioms Hilbert16.ProjectionCount.expressionDomain_isOpen
#print axioms Hilbert16.ProjectionCount.expression_contDiffOn
#print axioms Hilbert16.ProjectionCount.generated_domain_isOpen
#print axioms Hilbert16.ProjectionCount.generated_equation_analytic
#print axioms Hilbert16.ProjectionCount.generated_margin_analytic

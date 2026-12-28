import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceFormulaDefect
import Hilbert16.ExponentialMonomial.Pending.FormulaSourceExact
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceAtomDefects
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceFormulaScope
import Hilbert16.ExponentialMonomial.SourceJetForms
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # Exact finite source expansion of a nonroot displayed raw -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Every linear term of the finite source expansion carries an atom of the
expanded formula itself, so each literal atom defect substituted below is one
of the original retained atoms; factor updates leave the atom untouched. -/
private theorem expansion_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (f : PacketFormula C) :
    ∀ (word : List (ComplexDerivativeSlot (n + k))) (q : FormulaSourceTerm C),
      q ∈ formulaSourceExpansion f word → q.atom ∈ f.atoms := by
  induction f with
  | constant _ => intro word q hq; simp only [formulaSourceExpansion] at hq; cases hq
  | coordinate _ => intro word q hq; simp only [formulaSourceExpansion] at hq; cases hq
  | atom a =>
      intro word q hq
      simp only [formulaSourceExpansion, List.mem_singleton] at hq
      subst hq
      exact List.mem_singleton_self a
  | add f g ihf ihg =>
      intro word q hq
      simp only [formulaSourceExpansion, PacketFormula.atoms, List.mem_append] at hq ⊢
      rcases hq with hq | hq
      · exact Or.inl (ihf word q hq)
      · exact Or.inr (ihg word q hq)
  | mul f g ihf ihg =>
      intro word q hq
      simp only [formulaSourceExpansion, PacketFormula.atoms, List.mem_append] at hq ⊢
      simp only [List.mem_flatMap] at hq
      obtain ⟨uv, -, hq⟩ := hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact Or.inl (ihf uv.1 q₀ hq₀)
      · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact Or.inr (ihg uv.2 q₀ hq₀)
  | exp f ih =>
      intro word q hq
      simp only [formulaSourceExpansion, List.mem_flatMap] at hq
      obtain ⟨p, -, hq⟩ := hq
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      simpa only [PacketFormula.atoms] using ih p.sourceWord q₀ hq₀
  | inv _ => intro word q hq; simp only [formulaSourceExpansion] at hq; cases hq
  | differentiate _ _ =>
      intro word q hq; simp only [formulaSourceExpansion] at hq; cases hq

/-- Match the displayed defect with its actual ambient formula. Apply
formulaSourceExact on S.domain, using Taylor formula admissibility and V.smooth.
Independent coordinates satisfy the original coordinate identity, and the
path coordinates satisfy it by PacketTest.input_analyticAt. Finally substitute
taylorSourceRealization_atomDefects term by term, retaining the literal list
and all multiplicities. The domain hypotheses are supplied by the original
requested raw admission and base source decompositions.
Source: 04-calculus.tex:95–109,315–367,407–452. -/
theorem displayedNonroot_sourceFormula_exact {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (sign : Bool) (band : Fin m) (hpos : band.val ≠ 0) (alpha : Space band.val)
    (S : TaylorRoom C sign band (displayedTerms C gamma sign band alpha))
    (V : TaylorSourceRealization S) (hlift : S.room.lift = E.lift sign band)
    {z : ℂ} (hrawdomain : z ∈
      (displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src E).domain
        sign ⟨band.castSucc, alpha⟩)
    (hdomains : ∀ a ∈ (sourceDisplayedFormula C gamma sign band alpha).atoms,
      z ∈ a.domain E)
    (hz : z ∈ (T.geometry.room sign band).domain) (hS : T.input z ∈ S.domain)
    (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) :
    liftedDefect ((displayedEvaluationOfBase F C gamma scaleCoeff scaleRep h_src E).raw
      sign ⟨band.castSucc, alpha⟩) word direction z =
        ((formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word).map
          fun q => q.factor.eval V.valuation (T.input z) *
            liftedDefect (q.atom.evaluation E) q.sourceWord direction z).sum := by
  have hfadm : formulaSourceAdmissible (sourceDisplayedFormula C gamma sign band alpha) :=
    (sourceTaylorSeriesFormula_scope C sign band (displayedTerms C gamma sign band alpha)).1
  have hvsm : ∀ a ∈ (sourceDisplayedFormula C gamma sign band alpha).atoms,
      ContDiffOn ℝ (⊤ : ℕ∞) (V.valuation a) S.domain := V.smooth
  have hatoms := expansion_atoms (sourceDisplayedFormula C gamma sign band alpha) word
  have hsub := taylorSourceRealization_atomDefects E S V hlift hdomains hz hS
  rw [displayedNonroot_defect_eq_sourceFormula C gamma scaleCoeff scaleRep h_src E sign band
    hpos alpha S V hlift hrawdomain hz hS word direction]
  cases direction with
  | independent j =>
      have hcoord : ∀ i : Fin (n + k),
          ambientSourceDefect (Pi.single j Complex.I) (Pi.single j (1 : ℂ))
            (fun x : ComplexSpace (n + k) => x) (T.input z) (fun y => y i) [] = 0 := fun i =>
        analyticAt_inputDefect_zero
          ((ContinuousLinearMap.proj i : ComplexSpace (n + k) →L[ℂ] ℂ).analyticAt _) j
      simp only [evaluatedAmbientSourceDefect]
      rw [formulaSourceExact (sourceDisplayedFormula C gamma sign band alpha) V.valuation
        (U := S.domain) S.domain_open hfadm hvsm (Pi.single j Complex.I) (Pi.single j (1 : ℂ))
        (fun x : ComplexSpace (n + k) => x) (T.input z) hS differentiableAt_id hcoord word]
      refine list_sum_congr _ _ _ fun q hq => ?_
      rw [← hsub q.atom (hatoms q hq) q.sourceWord (.independent j)]
      rfl
  | path =>
      have hin : AnalyticAt ℂ T.input z :=
        PacketTest.input_analyticAt T (T.room_ordinary_range hz).1
          (T.geometry.path_domain sign band hz)
      have hdiff : DifferentiableAt ℝ T.input z :=
        hin.differentiableAt.restrictScalars (𝕜 := ℝ)
      have hcoord : ∀ i : Fin (n + k),
          ambientSourceDefect (Complex.I) (1 : ℂ) T.input z (fun y => y i) [] = 0 := fun i =>
        analyticAt_pathDefect_zero
          (((ContinuousLinearMap.proj i : ComplexSpace (n + k) →L[ℂ] ℂ).analyticAt _).comp hin)
      simp only [evaluatedAmbientSourceDefect]
      rw [formulaSourceExact (sourceDisplayedFormula C gamma sign band alpha) V.valuation
        (U := S.domain) S.domain_open hfadm hvsm Complex.I (1 : ℂ) T.input z hS hdiff hcoord word]
      refine list_sum_congr _ _ _ fun q hq => ?_
      rw [← hsub q.atom (hatoms q hq) q.sourceWord .path]
      rfl

end Hilbert16.ExponentialMonomial

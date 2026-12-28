import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluationJets
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.OmittedPairs
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceExpansions
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.Pending.SourceProductRegroup
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Retained nonterminal product jets on the actual input family

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) {ι : Type} (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

set_option maxHeartbeats 2000000

private theorem list_sum_finset_comm {ι κ : Type} (l : List ι) (s : Finset κ)
    (f : ι → κ → ℂ) :
    (l.map fun x => ∑ i ∈ s, f x i).sum = ∑ i ∈ s, (l.map fun x => f x i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private theorem list_finset_sum_comm' {ι κ : Type} [Fintype κ] (l : List ι)
    (f : ι → κ → ℂ) :
    (l.map fun x => ∑ i : κ, f x i).sum = ∑ i : κ, (l.map fun x => f x i).sum :=
  list_sum_finset_comm l Finset.univ f

/-- The retained nonterminal product expansion equals the retained pair sum
of the actual factor source children, before taking norms.
Source: 04-calculus.tex:245–268,280–313. -/
theorem frameSourceNonterminalProduct_retained
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (f g : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hmul : (.mul f g, α, M) ∈ polyTransitionSources A t.sign p t.band
      t.prefixValues t.budget)
    (i : ι) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band) :
    frameSourceNonterminalExpansionJet A p R X O hsrc hXO T context source bands i t ht hj (.mul f g) α M hmul word z =
    ∑ u : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α,
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A f).tree
          t.sign t.band u.val.1 (sourceFactorBudget (polyRawFamily A g).tree
            t.sign t.band u.val.2 M)).terms.attach,
        ∑ c ∈ (sourcePrefixTruncation (polyRawFamily A g).tree
            t.sign t.band u.val.2 (sourceFactorBudget (polyRawFamily A f).tree
              t.sign t.band u.val.1 M)).terms.attach,
          if a.val + c.val ∈ (sourcePrefixTruncation
              (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms
          then frameSourceNonterminalProductPairJet A p R X O hsrc hXO T context source bands i t ht hj f g α M hmul u a c word z else 0 := by
  classical
  let jn : Fin m := ⟨t.band.val + 1, hj⟩
  let cov : PacketPolynomial s → Space (t.band.val + 1) → Prop := fun q β =>
    ∀ γ ∈ polyRawSourcePrefixes A t.sign q jn.castSucc β,
      FrameFringeOperandRequested X t hj γ
  let value : Space (t.band.val + 1) × Space (t.band.val + 1) → ℂ := fun pr =>
    if h : cov f pr.1 ∧ cov g pr.2 then
      ((wordSplits word).map fun uv =>
        ((wordSplits uv.2).map fun vw =>
          transitionWeightJet (context i) t.sign t.band (pr.1 (Fin.last _) + pr.2 (Fin.last _)) uv.1 z *
            ((frameSubFringeEvaluation A X O hXO T source context bands i t hj
                f pr.1 h.1).jet vw.1 z *
              (frameSubFringeEvaluation A X O hXO T source context bands i t hj
                g pr.2 h.2).jet vw.2 z)).sum).sum
    else 0
  -- left side: expand every retained product child and regroup by fibers
  have hleft : frameSourceNonterminalExpansionJet A p R X O hsrc hXO T context source bands i t ht hj (.mul f g) α M hmul word z =
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A (.mul f g)).tree
          t.sign t.band α M).terms,
        ∑ u : RawProductIndex (polyRawFamily A f)
            (polyRawFamily A g) t.sign t.band.succ (Fin.snoc α a),
          value u.val := by
    unfold frameSourceNonterminalExpansionJet
    conv_rhs => rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro a _
    have hexp : ∀ uv ∈ wordSplits word,
        transitionWeightJet (context i) t.sign t.band a.val uv.1 z *
          (frameSourceChildEvaluation A p R X O hsrc hXO T context source bands i t ht hj (.mul f g) α M hmul a.val
            a.property).jet uv.2 z =
        ∑ u : RawProductIndex (polyRawFamily A f)
            (polyRawFamily A g) t.sign t.band.succ (Fin.snoc α a.val),
          ((wordSplits uv.2).map fun vw =>
            transitionWeightJet (context i) t.sign t.band a.val uv.1 z *
              ((frameSubFringeEvaluation A X O hXO T source context bands i t hj
                  f u.val.1 (fun β hβ => frameSourceChildFringePrefixes A p R X hsrc t ht hj
                    (.mul f g) α M hmul a.val a.property β (Finset.mem_biUnion.mpr
                      ⟨u.val, u.property, Finset.mem_union_left _ hβ⟩))).jet vw.1 z *
                (frameSubFringeEvaluation A X O hXO T source context bands i t hj
                  g u.val.2 (fun β hβ => frameSourceChildFringePrefixes A p R X hsrc t ht hj
                    (.mul f g) α M hmul a.val a.property β (Finset.mem_biUnion.mpr
                      ⟨u.val, u.property, Finset.mem_union_right _ hβ⟩))).jet vw.2 z)).sum := by
      intro uv _
      change transitionWeightJet (context i) t.sign t.band a.val uv.1 z *
          (frameSubFringeEvaluation A X O hXO T source context bands i t hj
            (.mul f g) (Fin.snoc α a.val)
            (frameSourceChildFringePrefixes A p R X hsrc t ht hj (.mul f g) α M hmul a.val
              a.property)).jet uv.2 z = _
      rw [frameSubFringeEvaluation_mul_jet A X O hXO T source context bands i t hj f g (Fin.snoc α a.val) _ uv.2 hz, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [← List.sum_map_mul_left]
    rw [list_sum_congr _ _ _ hexp, list_finset_sum_comm']
    apply Finset.sum_congr rfl
    intro u _
    have hcov : cov f u.val.1 ∧ cov g u.val.2 :=
      ⟨fun β hβ => frameSourceChildFringePrefixes A p R X hsrc t ht hj
          (.mul f g) α M hmul a.val a.property β (Finset.mem_biUnion.mpr
            ⟨u.val, u.property, Finset.mem_union_left _ hβ⟩),
        fun β hβ => frameSourceChildFringePrefixes A p R X hsrc t ht hj
          (.mul f g) α M hmul a.val a.property β (Finset.mem_biUnion.mpr
            ⟨u.val, u.property, Finset.mem_union_right _ hβ⟩)⟩
    have hfib : u.val ∈ rawPrefixProductFiber (polyRawFamily A f).tree
        (polyRawFamily A g).tree t.sign (by omega) (Fin.snoc α a.val) :=
      (finite_rawPrefixProductFiber _ _ _ _ _).mem_toFinset.mp u.property
    have hlast : u.val.1 (Fin.last _) + u.val.2 (Fin.last _) = a.val := by
      have h := congrFun hfib.2.2 (Fin.last t.band.val)
      simpa only [Pi.add_apply, Fin.snoc_last] using h
    simp only [value, dif_pos hcov, hlast]
  rw [hleft]
  erw [rawProduct_source_children_regroup (polyRawFamily A f)
    (polyRawFamily A g) t.sign t.band α M value]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hkeep : a.val + c.val ∈ (sourcePrefixTruncation
      (rawProductTree (polyRawFamily A f).tree
        (polyRawFamily A g).tree) t.sign t.band α M).terms
  · have hkeep' : a.val + c.val ∈ (sourcePrefixTruncation
        (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms := hkeep
    rw [if_pos hkeep, if_pos hkeep']
    have hcov : cov f (Fin.snoc u.val.1 a.val) ∧ cov g (Fin.snoc u.val.2 c.val) :=
      ⟨frameSourceChildFringePrefixes A p R X hsrc t ht hj f u.val.1 _
          (polySourceProductFactors_mem A t.sign t.band p f g
            t.prefixValues α t.budget M hmul u).1 a.val a.property,
        frameSourceChildFringePrefixes A p R X hsrc t ht hj g u.val.2 _
          (polySourceProductFactors_mem A t.sign t.band p f g
            t.prefixValues α t.budget M hmul u).2 c.val c.property⟩
    simp only [value, dif_pos hcov, Fin.snoc_last]
    rfl
  · have hkeep' : a.val + c.val ∉ (sourcePrefixTruncation
        (polyRawFamily A (.mul f g)).tree t.sign t.band α M).terms := hkeep
    rw [if_neg hkeep, if_neg hkeep']

end Hilbert16.FramePolynomial

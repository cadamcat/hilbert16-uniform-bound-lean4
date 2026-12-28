import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.Pending.SourceProductRegroup
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceChildScopedEval
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Retained nonterminal product jets on the original preparation -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

set_option maxHeartbeats 2000000

private theorem probe_list_sum_finset_comm {ι κ : Type} (l : List ι) (s : Finset κ)
    (f : ι → κ → ℂ) :
    (l.map fun x => ∑ i ∈ s, f x i).sum = ∑ i ∈ s, (l.map fun x => f x i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private theorem probe_list_finset_sum_comm' {ι κ : Type} [Fintype κ] (l : List ι)
    (f : ι → κ → ℂ) :
    (l.map fun x => ∑ i : κ, f x i).sum = ∑ i : κ, (l.map fun x => f x i).sum :=
  probe_list_sum_finset_comm l Finset.univ f

/- Source: 04-calculus.tex:245–268,280–313.
Unfold the finite expansion and apply polySubFringeScopedEval_mul_jet_eq at
all actual retained children. Interchange finite sums before any norms and
apply rawProduct_source_children_regroup to the combined weighted pair jet.
For its total numeric value function, use prepared-prefix coverage conditionally
away from the proved prepared set; prove the condition at EVERY actual summand
using source_child_prefixes and polySourceProductFactors_mem. Prefix and source
proof arguments agree by proof irrelevance. Keep complete reachable fibers,
including zero total coefficients, and both exact deeper budgets.
-/
/-- The retained nonterminal product expansion equals the retained pair sum
of the actual factor source children, before taking norms.
Source: 04-calculus.tex:245–268,280–313. -/
theorem polySourceNonterminalProduct_retained
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (f g : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hmul : (.mul f g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ polyOperandFringe A.toPacketTuple A.evaluationMap p R Q hsrc E t.sign t.band) :
    polySourceNonterminalExpansionJet A p hsrc E t ht hj (.mul f g) α M hmul word z =
    ∑ u : RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α,
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple f).tree
          t.sign t.band u.val.1 (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree
            t.sign t.band u.val.2 M)).terms.attach,
        ∑ c ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple g).tree
            t.sign t.band u.val.2 (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree
              t.sign t.band u.val.1 M)).terms.attach,
          if a.val + c.val ∈ (sourcePrefixTruncation
              (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms
          then polySourceNonterminalProductPairJet A p hsrc E t ht hj f g α M hmul u a c word z else 0 := by
  classical
  let jn : Fin m := ⟨t.band.val + 1, hj⟩
  let cov : PacketPolynomial s → Space (t.band.val + 1) → Prop := fun q β =>
    ∀ γ ∈ polyRawSourcePrefixes A.toPacketTuple t.sign q jn.castSucc β,
      PolyFringeOperandRequested A.toPacketTuple p R t hj γ
  let value : Space (t.band.val + 1) × Space (t.band.val + 1) → ℂ := fun pr =>
    if h : cov f pr.1 ∧ cov g pr.2 then
      ((wordSplits word).map fun uv =>
        ((wordSplits uv.2).map fun vw =>
          transitionWeightJet E t.sign t.band (pr.1 (Fin.last _) + pr.2 (Fin.last _)) uv.1 z *
            ((polySubFringeScopedEval A.toPacketTuple A.evaluationMap p R Q hsrc E t hj
                f pr.1 h.1).jet vw.1 z *
              (polySubFringeScopedEval A.toPacketTuple A.evaluationMap p R Q hsrc E t hj
                g pr.2 h.2).jet vw.2 z)).sum).sum
    else 0
  -- left side: expand every retained product child and regroup by fibers
  have hleft : polySourceNonterminalExpansionJet A p hsrc E t ht hj (.mul f g) α M hmul word z =
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple (.mul f g)).tree
          t.sign t.band α M).terms,
        ∑ u : RawProductIndex (polyRawFamily A.toPacketTuple f)
            (polyRawFamily A.toPacketTuple g) t.sign t.band.succ (Fin.snoc α a),
          value u.val := by
    unfold polySourceNonterminalExpansionJet
    conv_rhs => rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro a _
    have hexp : ∀ uv ∈ wordSplits word,
        transitionWeightJet E t.sign t.band a.val uv.1 z *
          (polySourceChildEvaluation A p hsrc E t ht hj (.mul f g) α M hmul a.val
            a.property).jet uv.2 z =
        ∑ u : RawProductIndex (polyRawFamily A.toPacketTuple f)
            (polyRawFamily A.toPacketTuple g) t.sign t.band.succ (Fin.snoc α a.val),
          ((wordSplits uv.2).map fun vw =>
            transitionWeightJet E t.sign t.band a.val uv.1 z *
              ((polySubFringeScopedEval A.toPacketTuple A.evaluationMap p R Q hsrc E t hj
                  f u.val.1 (fun β hβ => source_child_prefixes A.toPacketTuple p R t ht
                    (.mul f g) α M hmul a.val a.property β (Finset.mem_biUnion.mpr
                      ⟨u.val, u.property, Finset.mem_union_left _ hβ⟩))).jet vw.1 z *
                (polySubFringeScopedEval A.toPacketTuple A.evaluationMap p R Q hsrc E t hj
                  g u.val.2 (fun β hβ => source_child_prefixes A.toPacketTuple p R t ht
                    (.mul f g) α M hmul a.val a.property β (Finset.mem_biUnion.mpr
                      ⟨u.val, u.property, Finset.mem_union_right _ hβ⟩))).jet vw.2 z)).sum := by
      intro uv _
      change transitionWeightJet E t.sign t.band a.val uv.1 z *
          (polySubFringeScopedEval A.toPacketTuple A.evaluationMap p R Q hsrc E t hj
            (.mul f g) (Fin.snoc α a.val)
            (source_child_prefixes A.toPacketTuple p R t ht (.mul f g) α M hmul a.val
              a.property)).jet uv.2 z = _
      rw [polySubFringeScopedEval_mul_jet_eq A.toPacketTuple A.evaluationMap p R Q hsrc E
        t hj f g (Fin.snoc α a.val) _ uv.2 hz, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [← List.sum_map_mul_left]
    rw [list_sum_congr _ _ _ hexp, probe_list_finset_sum_comm']
    apply Finset.sum_congr rfl
    intro u _
    have hcov : cov f u.val.1 ∧ cov g u.val.2 :=
      ⟨fun β hβ => source_child_prefixes A.toPacketTuple p R t ht
          (.mul f g) α M hmul a.val a.property β (Finset.mem_biUnion.mpr
            ⟨u.val, u.property, Finset.mem_union_left _ hβ⟩),
        fun β hβ => source_child_prefixes A.toPacketTuple p R t ht
          (.mul f g) α M hmul a.val a.property β (Finset.mem_biUnion.mpr
            ⟨u.val, u.property, Finset.mem_union_right _ hβ⟩)⟩
    have hfib : u.val ∈ rawPrefixProductFiber (polyRawFamily A.toPacketTuple f).tree
        (polyRawFamily A.toPacketTuple g).tree t.sign (by omega) (Fin.snoc α a.val) :=
      (finite_rawPrefixProductFiber _ _ _ _ _).mem_toFinset.mp u.property
    have hlast : u.val.1 (Fin.last _) + u.val.2 (Fin.last _) = a.val := by
      have h := congrFun hfib.2.2 (Fin.last t.band.val)
      simpa only [Pi.add_apply, Fin.snoc_last] using h
    simp only [value, dif_pos hcov, hlast]
  rw [hleft]
  erw [rawProduct_source_children_regroup (polyRawFamily A.toPacketTuple f)
    (polyRawFamily A.toPacketTuple g) t.sign t.band α M value]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hkeep : a.val + c.val ∈ (sourcePrefixTruncation
      (rawProductTree (polyRawFamily A.toPacketTuple f).tree
        (polyRawFamily A.toPacketTuple g).tree) t.sign t.band α M).terms
  · have hkeep' : a.val + c.val ∈ (sourcePrefixTruncation
        (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms := hkeep
    rw [if_pos hkeep, if_pos hkeep']
    have hcov : cov f (Fin.snoc u.val.1 a.val) ∧ cov g (Fin.snoc u.val.2 c.val) :=
      ⟨source_child_prefixes A.toPacketTuple p R t ht f u.val.1 _
          (polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
            t.prefixValues α t.budget M hmul u).1 a.val a.property,
        source_child_prefixes A.toPacketTuple p R t ht g u.val.2 _
          (polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
            t.prefixValues α t.budget M hmul u).2 c.val c.property⟩
    simp only [value, dif_pos hcov, Fin.snoc_last]
    rfl
  · have hkeep' : a.val + c.val ∉ (sourcePrefixTruncation
        (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms := hkeep
    rw [if_neg hkeep, if_neg hkeep']

end Hilbert16.PacketCalculus.SourceAlgebra

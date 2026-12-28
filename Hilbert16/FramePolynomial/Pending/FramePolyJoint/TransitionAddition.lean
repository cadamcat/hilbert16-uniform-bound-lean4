import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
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
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluationJets
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionEvaluations
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionRemainders
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Addition of transition remainders on the original inputs

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (X O : PacketRequest m n k b) (hXO : X.Refines O)
  {ι : Type} (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

private theorem list_map_add_sum {α : Type*} (l : List α) (f g : α → ℂ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem list_map_zero_sum {α : Type*} (l : List α) :
    (l.map fun _ : α => (0 : ℂ)).sum = 0 := by
  induction l with
  | nil => simp
  | cons _ tl ih => simp only [List.map_cons, List.sum_cons, ih, zero_add]

/-- Nonterminal addition splits over the same retained child set. -/
theorem frameSubNonterminalRemainderJet_add_same_terms (i : ι)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (f g : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        X.labels)
    (hchild : ∀ c ∈ terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      FrameFringeOperandRequested X t h β)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    frameSubNonterminalRemainderJet A X O hXO T context source bands i t h
      (.add f g) terms hparent hchild word z =
      frameSubNonterminalRemainderJet A X O hXO T context source bands i t h
        f terms
        (fun β hβ => hparent β (Finset.mem_union_left _ hβ))
        (fun c hc β hβ => hchild c hc β (Finset.mem_union_left _ hβ))
        word z +
      frameSubNonterminalRemainderJet A X O hXO T context source bands i t h
        g terms
        (fun β hβ => hparent β (Finset.mem_union_right _ hβ))
        (fun c hc β hβ => hchild c hc β (Finset.mem_union_right _ hβ))
        word z := by
  unfold frameSubNonterminalRemainderJet
  rw [frameSubBandEvaluation_add_jet]
  have hsum :
      ∑ c ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (context i) t.sign t.band c.1 qp.1 z *
            (frameSubFringeEvaluation A X O hXO T source context bands i t h
              (.add f g) (Fin.snoc t.prefixValues c.1) (hchild c.1 c.2)).jet qp.2 z).sum =
      (∑ c ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (context i) t.sign t.band c.1 qp.1 z *
            (frameSubFringeEvaluation A X O hXO T source context bands i t h
              f (Fin.snoc t.prefixValues c.1)
              (fun β hβ => hchild c.1 c.2 β (Finset.mem_union_left _ hβ))).jet qp.2 z).sum) +
      (∑ c ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (context i) t.sign t.band c.1 qp.1 z *
            (frameSubFringeEvaluation A X O hXO T source context bands i t h
              g (Fin.snoc t.prefixValues c.1)
              (fun β hβ => hchild c.1 c.2 β (Finset.mem_union_right _ hβ))).jet qp.2 z).sum) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [← list_map_add_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro qp _
    rw [frameSubFringeEvaluation_add_jet, mul_add]
  rw [hsum]
  ring


/-- Children absent from the raw support contribute zero on the incoming fringe. -/
theorem frameSubNonterminalRemainderJet_subset_eq (i : ι)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (q : PacketPolynomial s) (terms terms_sub : Finset ℝ)
    (hsub : terms_sub ⊆ terms)
    (habsent : ∀ c ∈ terms, c ∉ terms_sub →
      c ∉ (polyRawFamily A q).tree.children t.sign t.band t.prefixValues)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        X.labels)
    (hchild : ∀ c ∈ terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      FrameFringeOperandRequested X t h β)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz' : z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band) :
    frameSubNonterminalRemainderJet A X O hXO T context source bands i t h
      q terms hparent hchild word z =
      frameSubNonterminalRemainderJet A X O hXO T context source bands i t h
        q terms_sub hparent (fun c hc => hchild c (hsub hc)) word z := by
  classical
  unfold frameSubNonterminalRemainderJet
  congr 1
  let F_term : ℝ → ℂ := fun c =>
    if hc : c ∈ terms then
      ((wordSplits word).map fun qp =>
        transitionWeightJet (context i) t.sign t.band c qp.1 z *
          (frameSubFringeEvaluation A X O hXO T source context bands i t h q
            (Fin.snoc t.prefixValues c) (hchild c hc)).jet qp.2 z).sum
    else 0
  have h1 :
      ∑ c ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (context i) t.sign t.band c.1 qp.1 z *
            (frameSubFringeEvaluation A X O hXO T source context bands i t h q
              (Fin.snoc t.prefixValues c.1) (hchild c.1 c.2)).jet qp.2 z).sum =
      ∑ c ∈ terms, F_term c := by
    rw [← Finset.sum_attach terms F_term]
    apply Finset.sum_congr rfl
    intro c _
    dsimp only [F_term]
    rw [dite_eq_left c.2]
  have h2 :
      ∑ c ∈ terms_sub.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (context i) t.sign t.band c.1 qp.1 z *
            (frameSubFringeEvaluation A X O hXO T source context bands i t h q
              (Fin.snoc t.prefixValues c.1) (hchild c.1 (hsub c.2))).jet qp.2 z).sum =
      ∑ c ∈ terms_sub, F_term c := by
    rw [← Finset.sum_attach terms_sub F_term]
    apply Finset.sum_congr rfl
    intro c _
    dsimp only [F_term]
    rw [dite_eq_left (hsub c.2)]
  rw [h1, h2]
  symm
  apply Finset.sum_subset hsub
  intro c hc hnot
  dsimp only [F_term]
  rw [dite_eq_left hc]
  have hzero :
      ((wordSplits word).map fun qp =>
        transitionWeightJet (context i) t.sign t.band c qp.1 z *
          (frameSubFringeEvaluation A X O hXO T source context bands i t h q
            (Fin.snoc t.prefixValues c) (hchild c hc)).jet qp.2 z) =
      (wordSplits word).map (fun _ => (0 : ℂ)) := by
    apply List.map_congr_left
    intro qp _
    have hj0 : (frameSubFringeEvaluation A X O hXO T source context bands i t h q
        (Fin.snoc t.prefixValues c) (hchild c hc)).jet qp.2 z = 0 :=
      liftedEvaluation_jet_zero_of_absent_raw A q t.sign t.band t.prefixValues c
        (habsent c hc hnot)
        (frameSubFringeEvaluation A X O hXO T source context bands i t h q
          (Fin.snoc t.prefixValues c) (hchild c hc))
        qp.2 hz'
    rw [hj0, mul_zero]
  rw [hzero, list_map_zero_sum]


/-- Nonterminal addition splits into the two canonical source remainders. -/
theorem frameSubNonterminalRemainderJet_add_eq (i : ι)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (f g : PacketPolynomial s)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        X.labels)
    (hchild : ∀ c ∈ (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree t.sign t.band
        t.prefixValues t.budget).terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      FrameFringeOperandRequested X t h β)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz' : z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band) :
    frameSubNonterminalRemainderJet A X O hXO T context source bands i t h
      (.add f g)
      (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree t.sign t.band t.prefixValues t.budget).terms
      hparent hchild word z =
      frameSubNonterminalRemainderJet A X O hXO T context source bands i t h
        f
        (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => hparent β (Finset.mem_union_left _ hβ))
        (fun c hc β hβ => hchild c
          (sourcePrefixTruncation_terms_subset (Set.subset_union_left) hc)
          β (Finset.mem_union_left _ hβ))
        word z +
      frameSubNonterminalRemainderJet A X O hXO T context source bands i t h
        g
        (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => hparent β (Finset.mem_union_right _ hβ))
        (fun c hc β hβ => hchild c
          (sourcePrefixTruncation_terms_subset (Set.subset_union_right) hc)
          β (Finset.mem_union_right _ hβ))
        word z := by
  rw [frameSubNonterminalRemainderJet_add_same_terms]
  congr 1
  · exact frameSubNonterminalRemainderJet_subset_eq A X O hXO T context source bands i t h f
      _ _ (sourcePrefixTruncation_terms_subset Set.subset_union_left)
      (fun _ hc hnot => not_mem_children_of_not_mem_sourcePrefixTruncation hc hnot)
      _ _ word hz'
  · exact frameSubNonterminalRemainderJet_subset_eq A X O hXO T context source bands i t h g
      _ _ (sourcePrefixTruncation_terms_subset Set.subset_union_right)
      (fun _ hc hnot => not_mem_children_of_not_mem_sourcePrefixTruncation hc hnot)
      _ _ word hz'


/-- Absent terminal children have identically zero coefficient jets. -/
theorem frameSubTerminalRemainderJet_subset_eq (i : ι)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (q : PacketPolynomial s) (terms terms_sub : Finset ℝ)
    (hsub : terms_sub ⊆ terms)
    (habsent : ∀ c ∈ terms, c ∉ terms_sub →
      c ∉ (polyRawFamily A q).tree.children t.sign t.band t.prefixValues)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        X.labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    frameSubTerminalRemainderJet A X O hXO T context source bands i t hlast
      q terms hparent word z =
      frameSubTerminalRemainderJet A X O hXO T context source bands i t hlast
        q terms_sub hparent word z := by
  unfold frameSubTerminalRemainderJet
  congr 1
  symm
  apply Finset.sum_subset hsub
  intro c hc hnot
  have hzero :
      ((wordSplits word).map fun qp =>
        transitionWeightJet (context i) t.sign t.band c qp.1 z *
          complexIndependentJet qp.2
            (fun y => (polyTerminalCoefficient A q t.sign
              (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
              (ordinaryProjection y))
            ((T.test i).input z)) =
      (wordSplits word).map (fun _ => (0 : ℂ)) := by
    apply List.map_congr_left
    intro qp _
    have hval0 : (fun y : ComplexSpace (n + k) => (polyTerminalCoefficient A q t.sign
        (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
        (ordinaryProjection y)) = (0 : ComplexSpace (n + k) → ℂ) := by
      funext y
      exact congrFun (polyTerminalCoefficient_zero_of_absent_child A q t.sign t.band hlast
        t.prefixValues c (habsent c hc hnot)) (ordinaryProjection y)
    rw [hval0, congrFun (complexIndependentJet_zero qp.2) ((T.test i).input z), Pi.zero_apply, mul_zero]
  rw [hzero, list_map_zero_sum]


/-- Terminal addition splits over one child set inside the coefficient domains. -/
theorem frameSubTerminalRemainderJet_add_same_terms (i : ι)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        X.labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ}
    (hdom : ∀ c ∈ terms,
      (T.test i).ordinary.value z ∈
        (polyTerminalCoefficient A (.add f g) t.sign
          (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain) :
    frameSubTerminalRemainderJet A X O hXO T context source bands i t hlast
      (.add f g) terms hparent word z =
      frameSubTerminalRemainderJet A X O hXO T context source bands i t hlast
        f terms (fun β hβ => hparent β (Finset.mem_union_left _ hβ)) word z +
      frameSubTerminalRemainderJet A X O hXO T context source bands i t hlast
        g terms (fun β hβ => hparent β (Finset.mem_union_right _ hβ)) word z := by
  unfold frameSubTerminalRemainderJet
  rw [frameSubBandEvaluation_add_jet]
  have hsum :
      ∑ c ∈ terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (context i) t.sign t.band c qp.1 z *
            complexIndependentJet qp.2
              (fun y => (polyTerminalCoefficient A (.add f g) t.sign
                (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
                (ordinaryProjection y))
              ((T.test i).input z)).sum =
      (∑ c ∈ terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (context i) t.sign t.band c qp.1 z *
            complexIndependentJet qp.2
              (fun y => (polyTerminalCoefficient A f t.sign
                (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
                (ordinaryProjection y))
              ((T.test i).input z)).sum) +
      (∑ c ∈ terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet (context i) t.sign t.band c qp.1 z *
            complexIndependentJet qp.2
              (fun y => (polyTerminalCoefficient A g t.sign
                (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
                (ordinaryProjection y))
              ((T.test i).input z)).sum) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    rw [← list_map_add_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro qp _
    have hdom_c := hdom c hc
    rw [← ordinaryProjection_test_input (T.test i) z] at hdom_c
    let ν := castLeaf (PacketLabel.child t.band t.prefixValues c) hlast
    refine Eq.trans ?_ (mul_add _ _ _)
    exact congrArg (transitionWeightJet (context i) t.sign t.band c qp.1 z * ·)
      (ordinaryCoefficientAdd_jet_eq
        (polyTerminalCoefficient A f t.sign ν)
        (polyTerminalCoefficient A g t.sign ν)
        qp.2 hdom_c.1 hdom_c.2)
  rw [hsum]
  ring


/-- Terminal addition splits into the two canonical source remainders. -/
theorem frameSubTerminalRemainderJet_add_eq (i : ι)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        X.labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ}
    (hdom : ∀ c ∈ (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree t.sign t.band
        t.prefixValues t.budget).terms,
      (T.test i).ordinary.value z ∈
        (polyTerminalCoefficient A (.add f g) t.sign
          (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain) :
    frameSubTerminalRemainderJet A X O hXO T context source bands i t hlast
      (.add f g)
      (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree t.sign t.band t.prefixValues t.budget).terms
      hparent word z =
      frameSubTerminalRemainderJet A X O hXO T context source bands i t hlast
        f
        (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => hparent β (Finset.mem_union_left _ hβ)) word z +
      frameSubTerminalRemainderJet A X O hXO T context source bands i t hlast
        g
        (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => hparent β (Finset.mem_union_right _ hβ)) word z := by
  rw [frameSubTerminalRemainderJet_add_same_terms A X O hXO T context source bands i
    t hlast f g _ hparent word hdom]
  congr 1
  · exact frameSubTerminalRemainderJet_subset_eq A X O hXO T context source bands i t hlast f
      _ _ (sourcePrefixTruncation_terms_subset Set.subset_union_left)
      (fun _ hc hnot => not_mem_children_of_not_mem_sourcePrefixTruncation hc hnot)
      _ word z
  · exact frameSubTerminalRemainderJet_subset_eq A X O hXO T context source bands i t hlast g
      _ _ (sourcePrefixTruncation_terms_subset Set.subset_union_right)
      (fun _ hc hnot => not_mem_children_of_not_mem_sourcePrefixTruncation hc hnot)
      _ word z

end Hilbert16.FramePolynomial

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
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FactorErrors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NonterminalExpansionProduct
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NonterminalProductRetained
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.OmittedPairs
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceExpansions
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderControl
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalExpansionProduct
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalProductRetained
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionEvaluations
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Exact product cancellation on the actual input family

Source: 04-calculus.tex:46–49,291–309.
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

set_option maxHeartbeats 1000000

private theorem split_factor_errors {ι : Type} (l : List ι) (Rf Tf Rg Tg : ι → ℂ) :
    (l.map fun qp => (Rf qp + Tf qp) * (Rg qp + Tg qp)).sum =
      (l.map fun uv => Rf uv * Tg uv + Tf uv * Rg uv + Rf uv * Rg uv).sum +
        (l.map fun uv => Tf uv * Tg uv).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem subtract_retained (X Pair Keep Omit TT : ℂ)
    (hE : TT = Pair) (hKO : Pair = Keep + Omit) :
    (X + TT) - Keep = X + Omit := by
  rw [hE, hKO]; ring

private theorem split_kept_omitted {κ L : Type} (S : Finset κ) (T : κ → Finset L)
    (keep : κ → L → Prop) {dec : ∀ a c, Decidable (keep a c)} (v : κ → L → ℂ) :
    (∑ a ∈ S, ∑ c ∈ T a, v a c) =
      (∑ a ∈ S, ∑ c ∈ T a, if keep a c then v a c else 0) +
        ∑ a ∈ S, ∑ c ∈ T a, if keep a c then 0 else v a c := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro c _
  split_ifs <;> simp

/-- The nonterminal product remainder is exactly the factor-error sum plus the omitted-pair sum. -/
theorem frameSourceNonterminalProduct_remainder (i : ι)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (f g : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hmul : (.mul f g, α, M) ∈ polyTransitionSources A t.sign p t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room t.sign t.band).domain)
    (parentD : z ∈ frameRawBandDomain A X O hXO T source i t.sign t.band)
    (hz' : z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band)
    : frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i
        t ht hj (.mul f g) α M hmul word z =
      frameSourceNonterminalFactorErrorJet A p R X O hsrc hXO T context source bands i
        t ht hj f g α M hmul word z +
      frameSourceNonterminalOmittedPairJet A p R X O hsrc hXO T context source bands i
        t ht hj f g α M hmul word z := by
  unfold frameSourceNonterminalFactorErrorJet frameSourceNonterminalOmittedPairJet
  have hR := eq_sub_of_add_eq (frameSourceNonterminalParent_split A p R X O hsrc hXO T context source bands i
    t ht hj (.mul f g) α M hmul word z).symm
  have hPf : ∀ (u : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α)
      (h : ∀ β ∈ polyRawSourcePrefixes A t.sign f t.band.castSucc u.val.1,
        (t.sign, ⟨t.band.castSucc, β⟩) ∈ X.labels)
      (w : List (ComplexDerivativeSlot (n + k))),
      (frameSubBandEvaluation A X O hXO T context source bands i t.sign t.band
        f u.val.1 h).jet w z =
      frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj f u.val.1
          (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)
          (polySourceProductFactors_mem A t.sign t.band p f g
            t.prefixValues α t.budget M hmul u).1 w z +
        frameSourceNonterminalExpansionJet A p R X O hsrc hXO T context source bands i t ht hj f u.val.1
          (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)
          (polySourceProductFactors_mem A t.sign t.band p f g
            t.prefixValues α t.budget M hmul u).1 w z :=
    fun u h w => frameSourceNonterminalParent_split A p R X O hsrc hXO T context source bands i t ht hj f u.val.1 _ _ w z
  have hPg : ∀ (u : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α)
      (h : ∀ β ∈ polyRawSourcePrefixes A t.sign g t.band.castSucc u.val.2,
        (t.sign, ⟨t.band.castSucc, β⟩) ∈ X.labels)
      (w : List (ComplexDerivativeSlot (n + k))),
      (frameSubBandEvaluation A X O hXO T context source bands i t.sign t.band
        g u.val.2 h).jet w z =
      frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj g u.val.2
          (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)
          (polySourceProductFactors_mem A t.sign t.band p f g
            t.prefixValues α t.budget M hmul u).2 w z +
        frameSourceNonterminalExpansionJet A p R X O hsrc hXO T context source bands i t ht hj g u.val.2
          (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)
          (polySourceProductFactors_mem A t.sign t.band p f g
            t.prefixValues α t.budget M hmul u).2 w z :=
    fun u h w => frameSourceNonterminalParent_split A p R X O hsrc hXO T context source bands i t ht hj g u.val.2 _ _ w z
  rw [hR, frameSourceNonterminalProduct_retained A p R X O hsrc hXO T context source bands t ht hj f g α M hmul i word z hz',
    frameSubBandEvaluation_mul_jet A X O hXO T context source bands i
      t.sign t.band f g α _ word parentD]
  simp only [hPf, hPg]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [split_factor_errors]
  exact subtract_retained _ _ _ _ _
    (frameSourceNonterminalProduct_expansions A p R X O hsrc hXO T context source bands t ht hj f g α M hmul u i word z hz)
    (split_kept_omitted _ _ _ _)


/-- The terminal product remainder is exactly the factor-error sum plus the omitted-pair sum. -/
theorem frameSourceTerminalProduct_remainder (i : ι)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hmul : (.mul f g, α, M) ∈ polyTransitionSources A t.sign p t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room t.sign t.band).domain)
    (parentD : z ∈ frameRawBandDomain A X O hXO T source i t.sign t.band)
    : frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i
        t ht hlast (.mul f g) α M hmul word z =
      frameSourceTerminalFactorErrorJet A p R X O hsrc hXO T context source bands i
        t ht hlast f g α M hmul word z +
      frameSourceTerminalOmittedPairJet A p R X O hXO T context i
        t ht hlast f g α M hmul word z := by
  unfold frameSourceTerminalFactorErrorJet frameSourceTerminalOmittedPairJet
  have hR := eq_sub_of_add_eq (frameSourceTerminalParent_split A p R X O hsrc hXO T context source bands i
    t ht hlast (.mul f g) α M hmul word z).symm
  have hPf : ∀ (u : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α)
      (h : ∀ β ∈ polyRawSourcePrefixes A t.sign f t.band.castSucc u.val.1,
        (t.sign, ⟨t.band.castSucc, β⟩) ∈ X.labels)
      (w : List (ComplexDerivativeSlot (n + k))),
      (frameSubBandEvaluation A X O hXO T context source bands i t.sign
        t.band f u.val.1 h).jet w z =
      frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast f u.val.1
          (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)
          (polySourceProductFactors_mem A t.sign t.band p f g
            t.prefixValues α t.budget M hmul u).1 w z +
        polySourceTerminalExpansionJet A (context i) t.sign t.band hlast f u.val.1
          (sourceFactorBudget (polyRawFamily A g).tree t.sign t.band u.val.2 M)
          w z :=
    fun u h w => frameSourceTerminalParent_split A p R X O hsrc hXO T context source bands i t ht hlast f u.val.1 _ _ w z
  have hPg : ∀ (u : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) t.sign t.band.castSucc α)
      (h : ∀ β ∈ polyRawSourcePrefixes A t.sign g t.band.castSucc u.val.2,
        (t.sign, ⟨t.band.castSucc, β⟩) ∈ X.labels)
      (w : List (ComplexDerivativeSlot (n + k))),
      (frameSubBandEvaluation A X O hXO T context source bands i t.sign
        t.band g u.val.2 h).jet w z =
      frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast g u.val.2
          (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)
          (polySourceProductFactors_mem A t.sign t.band p f g
            t.prefixValues α t.budget M hmul u).2 w z +
        polySourceTerminalExpansionJet A (context i) t.sign t.band hlast g u.val.2
          (sourceFactorBudget (polyRawFamily A f).tree t.sign t.band u.val.1 M)
          w z :=
    fun u h w => frameSourceTerminalParent_split A p R X O hsrc hXO T context source bands i t ht hlast g u.val.2 _ _ w z
  rw [hR, frameSourceTerminalProduct_retained A p R X O hsrc hXO T context t ht hlast f g α M hmul i word z hz,
    frameSubBandEvaluation_mul_jet A X O hXO T context source bands i
      t.sign t.band f g α _ word parentD]
  simp only [hPf, hPg]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [split_factor_errors]
  exact subtract_retained _ _ _ _ _
    (frameSourceTerminalProduct_expansions A p R X O hXO T context t ht hlast f g α M hmul u i word z hz)
    (split_kept_omitted _ _ _ _)


end Hilbert16.FramePolynomial

import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.SourceProductFactorSources
import Hilbert16.PacketCalculus.Pending.SourceTerminalExpansionProduct
import Hilbert16.PacketCalculus.Pending.SourceTerminalProductRetained
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceProductPairs
import Hilbert16.PacketCalculus.SourceRemainders
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Exact cancellation for actual terminal product remainders -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

set_option maxHeartbeats 1000000

private theorem probe_parent_split_terminal {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hlast : t.band.val + 1 = m)
    (q : PacketPolynomial s) (β : Space t.band.val) (N : ℝ)
    (hq : (q, β, N) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget)
    (h : ∀ γ ∈ polyRawSourcePrefixes A.toPacketTuple t.sign q t.band.castSucc β,
      (t.sign, ⟨t.band.castSucc, γ⟩) ∈
        (polyOrdinarySourceRequest A.toPacketTuple p
          (polyTransitionClosure A.toPacketTuple p R)).labels)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (polySubBandScopedEval A.toPacketTuple A.evaluationMap p R Q hsrc E t.sign t.band
        q β h).jet w z =
      polySourceTerminalRemainderJet A p hsrc E t ht hlast q β N hq w z +
        polySourceTerminalExpansionJet A.toPacketTuple E t.sign t.band hlast q β N w z := by
  unfold polySourceTerminalRemainderJet polySubTerminalTransitionRemainderJet
    polySourceTerminalExpansionJet
  rw [Finset.sum_attach (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
      t.sign t.band β N).terms (fun a =>
    ((wordSplits w).map fun uv =>
      transitionWeightJet E t.sign t.band a uv.1 z *
        complexIndependentJet uv.2
          (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
            (castLeaf (PacketLabel.child t.band β a) hlast)).value (ordinaryProjection y))
          (T.input z)).sum)]
  ring

private theorem probe_split {ι : Type} (l : List ι) (Rf Tf Rg Tg : ι → ℂ) :
    (l.map fun qp => (Rf qp + Tf qp) * (Rg qp + Tg qp)).sum =
      (l.map fun uv => Rf uv * Tg uv + Tf uv * Rg uv + Rf uv * Rg uv).sum +
        (l.map fun uv => Tf uv * Tg uv).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem probe_per_u (X Pair Keep Omit TT : ℂ)
    (hE : TT = Pair) (hKO : Pair = Keep + Omit) :
    (X + TT) - Keep = X + Omit := by
  rw [hE, hKO]; ring

private theorem probe_keep_omit {κ L : Type} (S : Finset κ) (T : κ → Finset L)
    (keep : κ → L → Prop) {dec : ∀ a c, Decidable (keep a c)} (v : κ → L → ℂ) :
    (∑ a ∈ S, ∑ c ∈ T a, v a c) =
      (∑ a ∈ S, ∑ c ∈ T a, if keep a c then v a c else 0) +
        ∑ a ∈ S, ∑ c ∈ T a, if keep a c then 0 else v a c := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro c _
  split_ifs <;> simp

/- Source: 04-calculus.tex:46–49,291–309.
Expand the actual parent product jet with polySubBandScopedEval_mul_jet_eq.
Use polySourceTerminalProduct_retained for the retained expansion and
polySourceTerminalProduct_expansions for each full factor expansion.
Apply finiteSourceProductRemainder_identity to the finite parent/split indices
and the finite parent/child-pair indices. Unfold each source remainder as its
actual parent jet minus its finite expansion; source membership projections
align all proof arguments. Interchange finite sums BEFORE any norms. Every
repeated derivative allocation and every reachable fiber remains in the sum.
-/
/-- Exact cancellation expresses the terminal product remainder as
three factor-remainder products plus only the omitted source pairs.
Source: 04-calculus.tex:46–49,291–309. -/
theorem polySourceTerminalProduct_remainder
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hmul : (.mul f g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget)
    (i : ι) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ polyOperandBand A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i)
      t.sign t.band) :
    polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast
      (.mul f g) α M hmul word z =
      (∑ u : RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α,
        ((wordSplits word).map fun uv =>
          let Rf := polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast f u.val.1
            (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2 M)
            (polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
              t.prefixValues α t.budget M hmul u).1 uv.1 z
          let Rg := polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast g u.val.2
            (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1 M)
            (polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
              t.prefixValues α t.budget M hmul u).2 uv.2 z
          let Tf := polySourceTerminalExpansionJet A.toPacketTuple (E_base i) t.sign t.band hlast
            f u.val.1 (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2 M) uv.1 z
          let Tg := polySourceTerminalExpansionJet A.toPacketTuple (E_base i) t.sign t.band hlast
            g u.val.2 (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1 M) uv.2 z
          Rf * Tg + Tf * Rg + Rf * Rg).sum) +
      (∑ u : RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α,
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple f).tree
          t.sign t.band u.val.1 (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree
            t.sign t.band u.val.2 M)).terms.attach,
        ∑ c ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple g).tree
            t.sign t.band u.val.2 (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree
              t.sign t.band u.val.1 M)).terms.attach,
          if a.val + c.val ∈ (sourcePrefixTruncation
              (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms
          then 0 else polySourceTerminalProductPairJet A.toPacketTuple (E_base i) t.sign t.band hlast
            f g α u a.val c.val word z) := by
  have hR := eq_sub_of_add_eq (probe_parent_split_terminal A p hsrc (E_base i) t ht hlast
    (.mul f g) α M hmul (source_parent_prefixes A.toPacketTuple p R t ht (.mul f g) α M hmul)
    word z).symm
  have hPf : ∀ (u : RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α)
      (h : ∀ β ∈ polyRawSourcePrefixes A.toPacketTuple t.sign f t.band.castSucc u.val.1,
        (t.sign, ⟨t.band.castSucc, β⟩) ∈ (polyOrdinarySourceRequest A.toPacketTuple p
          (polyTransitionClosure A.toPacketTuple p R)).labels)
      (w : List (ComplexDerivativeSlot (n + k))),
      (polySubBandScopedEval A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) t.sign
        t.band f u.val.1 h).jet w z =
      polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast f u.val.1
          (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2 M)
          (polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
            t.prefixValues α t.budget M hmul u).1 w z +
        polySourceTerminalExpansionJet A.toPacketTuple (E_base i) t.sign t.band hlast f u.val.1
          (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree t.sign t.band u.val.2 M)
          w z :=
    fun u h w => probe_parent_split_terminal A p hsrc (E_base i) t ht hlast f u.val.1 _ _ h w z
  have hPg : ∀ (u : RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α)
      (h : ∀ β ∈ polyRawSourcePrefixes A.toPacketTuple t.sign g t.band.castSucc u.val.2,
        (t.sign, ⟨t.band.castSucc, β⟩) ∈ (polyOrdinarySourceRequest A.toPacketTuple p
          (polyTransitionClosure A.toPacketTuple p R)).labels)
      (w : List (ComplexDerivativeSlot (n + k))),
      (polySubBandScopedEval A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) t.sign
        t.band g u.val.2 h).jet w z =
      polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast g u.val.2
          (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1 M)
          (polySourceProductFactors_mem A.toPacketTuple t.sign t.band p f g
            t.prefixValues α t.budget M hmul u).2 w z +
        polySourceTerminalExpansionJet A.toPacketTuple (E_base i) t.sign t.band hlast g u.val.2
          (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree t.sign t.band u.val.1 M)
          w z :=
    fun u h w => probe_parent_split_terminal A p hsrc (E_base i) t ht hlast g u.val.2 _ _ h w z
  rw [hR, polySourceTerminalProduct_retained A p hsrc A_base E_base t ht hlast f g α M hmul
      i word z hz.1,
    polySubBandScopedEval_mul_jet_eq A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i)
      t.sign t.band f g α _ word hz]
  simp only [hPf, hPg]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [probe_split]
  exact probe_per_u _ _ _ _ _
    (polySourceTerminalProduct_expansions A p hsrc A_base E_base t ht hlast f g α M hmul u i
      word z hz.1)
    (probe_keep_omit _ _ _ _)

end Hilbert16.PacketCalculus.SourceAlgebra

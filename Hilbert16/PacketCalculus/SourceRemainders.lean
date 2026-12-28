import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.SourceListTransitive
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Remainders at the actual recursive source prefixes and budgets -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Parent evaluation using the original polynomial's preparation.
Source: 04-calculus.tex:280–313. -/
def polySourceParentEvaluation (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget) :
    LiftedEvaluation ((polyRawFamily A.toPacketTuple q).raw t.sign
      ⟨t.band.castSucc, α⟩) (polyOperandBand A.toPacketTuple A.evaluationMap p R Q hsrc E
        t.sign t.band) T.input :=
  polySubBandScopedEval A.toPacketTuple A.evaluationMap p R Q hsrc E
    t.sign t.band q α
    (source_parent_prefixes A.toPacketTuple p R t ht q α M hq)

/-- The nonterminal source remainder, retaining the source tuple's own
prefix and budget and the original polynomial's prepared inputs.
Source: 04-calculus.tex:291–313. -/
def polySourceNonterminalRemainderJet (A : LooseSourceTuple C s)
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  polySubNonterminalTransitionRemainderJet A.toPacketTuple A.evaluationMap p
    R Q hsrc E ⟨t.sign, t.band, α, M⟩ hj q
    (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
      t.sign t.band α M).terms
    (source_parent_prefixes A.toPacketTuple p R t ht q α M hq)
    (source_child_prefixes A.toPacketTuple p R t ht q α M hq) word z

/-- The terminal source remainder with the actual ordinary coefficients
and the source tuple's own finite truncation.
Source: 04-calculus.tex:46–49,291–313. -/
def polySourceTerminalRemainderJet (A : LooseSourceTuple C s)
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hlast : t.band.val + 1 = m)
    (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  polySubTerminalTransitionRemainderJet A.toPacketTuple A.evaluationMap p
    R Q hsrc E ⟨t.sign, t.band, α, M⟩ hlast q
    (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
      t.sign t.band α M).terms
    (source_parent_prefixes A.toPacketTuple p R t ht q α M hq) word z

/-- One uniform control over all actual source occurrences of a fixed
sub-expression. This is an induction invariant on the original preparation.
Source: 04-calculus.tex:291–309. -/
structure PolySourceRemainderControl (A : LooseSourceTuple C s)
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (q : PacketPolynomial s) where
  /-- A common threshold for the finite source list.
  Source: 04-calculus.tex:299–304. -/
  threshold : RateThreshold m
  /-- A common prefactor for all requested source jets.
  Source: 04-calculus.tex:291–309. -/
  constant : ℝ
  /-- The prefactor is nonnegative, permitting finite summation.
  Source: 04-calculus.tex:291–309. -/
  constant_nonnegative : 0 ≤ constant
  /-- Narrowing uses only comparison exponents of the original family.
  Source: 04-calculus.tex:299–304. -/
  exponents : ∀ e ∈ threshold.comparisons,
    ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1
  /-- Nonterminal remainders retain their exact recursive budgets.
  Source: 04-calculus.tex:291–309. -/
  nonterminal : ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hj : t.band.val + 1 < m) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget) (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
    word ∈ R.derivatives → ∀ z : ℂ,
    z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
    ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
    threshold.Ready (A_base.test i).path z.re →
    ‖polySourceNonterminalRemainderJet A p hsrc (E_base i) t ht hj q α M hq word z‖ ≤
      constant * Real.exp (-M *
        (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re)
  /-- Terminal remainders use the same threshold and constant.
  Source: 04-calculus.tex:46–49,291–309. -/
  terminal : ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hlast : t.band.val + 1 = m) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget) (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
    word ∈ R.derivatives → ∀ z : ℂ,
    z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
    ((A_base.test i).InWindow B_base.threshold z.re ∧
          PolyOperandReadsAt A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i) z) →
    threshold.Ready (A_base.test i).path z.re →
    ‖polySourceTerminalRemainderJet A p hsrc (E_base i) t ht hlast q α M hq word z‖ ≤
      constant * Real.exp (-M *
        (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re)

end Hilbert16.PacketCalculus.SourceAlgebra

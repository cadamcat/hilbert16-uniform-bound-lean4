import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.SourceChildScopedEval
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Evaluations of recursive polynomial source children -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The actual finite child labels of one recursive source budget.
Source: 04-calculus.tex:280–304. -/
def polySourceChildLabels (A : PacketTuple C s) (q : PacketPolynomial s)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    Finset (Bool × PacketLabel m) :=
  (sourcePrefixTruncation (polyRawFamily A q).tree sign j α M).terms.image
    fun a => (sign, PacketLabel.child j α a)

/-- A child evaluation on the same prepared parent inputs, with the actual
source-prefix coverage. No separate preparation of the sub-polynomial is used.
Source: 04-calculus.tex:280–313. -/
def polySourceChildEvaluation (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget)
    (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
      t.sign t.band α M).terms) :
    LiftedEvaluation ((polyRawFamily A.toPacketTuple q).raw t.sign
      (PacketLabel.child t.band α a))
      (polyOperandFringe A.toPacketTuple A.evaluationMap p R Q hsrc E
        t.sign t.band) T.input :=
  polySubFringeScopedEval A.toPacketTuple A.evaluationMap p R Q hsrc E
    t hj q (Fin.snoc α a)
    (source_child_prefixes A.toPacketTuple p R t ht q α M hq a ha)

/-- The explicit finite Leibniz prefactor for a weighted source child.
Source: 04-calculus.tex:299–309. -/
def polySourceChildWeightFactor (F : FlagSignature m k) (j : Fin m)
    (a B K : ℝ) (word : List (ComplexDerivativeSlot (n + k))) : ℝ :=
  ((wordSplits word).map fun qp =>
    transitionWeightJetFactor F j qp.1 a B (((m : ℝ) + 1) * Real.exp 1) *
      Real.exp K).sum

end Hilbert16.PacketCalculus.SourceAlgebra

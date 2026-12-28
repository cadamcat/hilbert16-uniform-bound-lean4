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
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.SourceRemainders
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Constant source remainder controls -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- Source: 04-calculus.tex:245–268,291–309.
Take the empty threshold and prefactor zero. Unfold each source wrapper
and apply polySubNonterminalTransitionRemainderJet_constant_eq_zero or
polySubTerminalTransitionRemainderJet_constant_eq_zero at the actual
source transition (sign,band,alpha,M). Prefix witnesses agree by proof
irrelevance. Both bounds then reduce to zero<=zero.
-/
/-- Constant sub-expressions have identically zero source remainders.
Source: 04-calculus.tex:245–268,291–309. -/
theorem polySourceRemainderControl_constant (A : LooseSourceTuple C s)
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (c : ℂ) :
    Nonempty (PolySourceRemainderControl A p hsrc A_base E_base B_base (.constant c)) := by
  refine ⟨{
    threshold := ⟨[]⟩
    constant := 0
    constant_nonnegative := le_rfl
    exponents := ?_
    nonterminal := ?_
    terminal := ?_
  }⟩
  · intro e he
    simp at he
  · intro t ht hj α M hq i word hw z hz hready hthreshold
    have hparent := source_parent_prefixes A.toPacketTuple p R t ht
      (.constant c) α M hq
    have hchild := source_child_prefixes A.toPacketTuple p R t ht
      (.constant c) α M hq
    change ‖polySubNonterminalTransitionRemainderJet A.toPacketTuple A.evaluationMap p
      R Q hsrc (E_base i) ⟨t.sign, t.band, α, M⟩ hj (.constant c)
      (sourcePrefixTruncation (polyRawFamily A.toPacketTuple (.constant c)).tree
        t.sign t.band α M).terms hparent hchild word z‖ ≤
      0 * Real.exp (-M * (((A_base.test i).geometry.determination t.sign t.band).scale
        t.band z).re)
    rw [polySubNonterminalTransitionRemainderJet_constant_eq_zero
      A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i)
      ⟨t.sign, t.band, α, M⟩ hj c hparent hchild word z]
    simp
  · intro t ht hlast α M hq i word hw z hz hready hthreshold
    have hparent := source_parent_prefixes A.toPacketTuple p R t ht
      (.constant c) α M hq
    change ‖polySubTerminalTransitionRemainderJet A.toPacketTuple A.evaluationMap p
      R Q hsrc (E_base i) ⟨t.sign, t.band, α, M⟩ hlast (.constant c)
      (sourcePrefixTruncation (polyRawFamily A.toPacketTuple (.constant c)).tree
        t.sign t.band α M).terms hparent word z‖ ≤
      0 * Real.exp (-M * (((A_base.test i).geometry.determination t.sign t.band).scale
        t.band z).re)
    rw [polySubTerminalTransitionRemainderJet_constant_eq_zero
      A.toPacketTuple A.evaluationMap p R Q hsrc (E_base i)
      ⟨t.sign, t.band, α, M⟩ hlast c hparent word z]
    simp

end Hilbert16.PacketCalculus.SourceAlgebra

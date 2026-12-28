import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FrameExtendMap
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialPacket
import Hilbert16.FrameMaps.Pending.DisplayedMapScaleAssembly
import Hilbert16.FrameMaps.Pending.FramePolynomialFamily
import Hilbert16.RawPackets.Scalar
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Raw and monomial operands of a frame product family

The `2 s` packets sit on the context: raw slot `finSumFinEquiv (Sum.inl j)` and
monomial slot `finSumFinEquiv (Sum.inr j)`.
Source: `04-calculus.tex:245–354`; `11-counting.tex:872–879`.
-/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPackets

/-- Centres of packets with equal cores agree (the proofs of membership are irrelevant). -/
theorem frame_realCentral_value_eq {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} {c c' : PacketCore Tag F n b} (h : c = c') {x : Space (n + k)}
    (hx : x ∈ c.realDomain) (hx' : x ∈ c'.realDomain) :
    (c.realCentral x hx).value = (c'.realCentral x hx').value := by
  subst h
  rfl

/-- The raw cores and the monomial cores, indexed by the two summands of `Fin n ⊕ Fin n`. -/
def frameTupleCore {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ))) :
    Fin T.equationCount ⊕ Fin T.equationCount →
      PacketCore source.Tag source.signature source.ordinaryCount source.point :=
  Sum.elim (fun j => (source.raw j).core) (fun j => (Mon j).core)

/-- The data of `frameTupleCore`. -/
def frameTupleData {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (x : Fin T.equationCount ⊕ Fin T.equationCount) :
    PacketData (frameTupleCore source δ Mon x) :=
  match x with
  | Sum.inl j => (source.raw j).data
  | Sum.inr j => (Mon j).data

/-- The path supplies of `frameTupleCore`. -/
def frameTuplePath {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (x : Fin T.equationCount ⊕ Fin T.equationCount) :
    PacketPathSupply (frameTupleCore source δ Mon x) (frameTupleData source δ Mon x) :=
  match x with
  | Sum.inl j => (source.raw j).path_supply
  | Sum.inr j => (Mon j).path_supply

theorem frameTupleCore_backgroundAtlas {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (x : Fin T.equationCount ⊕ Fin T.equationCount) :
    (frameTupleCore source δ Mon x).backgroundAtlas = source.context.core.backgroundAtlas := by
  rcases x with j | j
  · exact source.backgroundAtlas j
  · exact (Mon j).actual.restriction.backgroundAtlas.trans (source.backgroundAtlas j)

theorem frameTupleCore_background {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (x : Fin T.equationCount ⊕ Fin T.equationCount) :
    (frameTupleCore source δ Mon x).background = source.context.core.background := by
  rcases x with j | j
  · exact source.background j
  · exact (Mon j).actual.restriction.background.trans (source.background j)

theorem frameTupleCore_logarithm {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (x : Fin T.equationCount ⊕ Fin T.equationCount) :
    (frameTupleCore source δ Mon x).logarithm = source.context.core.logarithm := by
  rcases x with j | j
  · exact source.logarithm j
  · exact (Mon j).actual.restriction.logarithm.trans (source.logarithm j)

theorem frameTupleCore_lift {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (x : Fin T.equationCount ⊕ Fin T.equationCount) :
    (frameTupleCore source δ Mon x).realLift = source.context.core.realLift := by
  rcases x with j | j
  · exact source.lift j
  · exact (Mon j).actual.restriction.lift.trans (source.lift j)

theorem frameTupleCore_freeDomain {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (x : Fin T.equationCount ⊕ Fin T.equationCount) :
    (frameTupleCore source δ Mon x).freeDomain = source.context.core.freeDomain := by
  rcases x with j | j
  · exact source.free_domain j
  · exact (Mon j).free_domain.trans (source.free_domain j)

/-- The `2 n` packets of the raws and their monomials, as one tuple on the context: the first `n`
are the raw packets, the last `n` their monomials (through the equivalence `finSumFinEquiv`). -/
def frameMonomialTuple {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ))) :
    PacketTuple source.context.core (T.equationCount + T.equationCount) where
  core e := frameTupleCore source δ Mon (finSumFinEquiv.symm e)
  data e := frameTupleData source δ Mon (finSumFinEquiv.symm e)
  path_supply e := frameTuplePath source δ Mon (finSumFinEquiv.symm e)
  backgroundAtlas e := frameTupleCore_backgroundAtlas source δ Mon _
  background e := frameTupleCore_background source δ Mon _
  logarithm e := frameTupleCore_logarithm source δ Mon _
  lift e := frameTupleCore_lift source δ Mon _
  free_domain e := frameTupleCore_freeDomain source δ Mon _

theorem frameMonomialTuple_core_inl {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (j : Fin T.equationCount) :
    (frameMonomialTuple source δ Mon).core (finSumFinEquiv (Sum.inl j)) =
      (source.raw j).core := by
  show frameTupleCore source δ Mon (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem frameMonomialTuple_core_inr {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (j : Fin T.equationCount) :
    (frameMonomialTuple source δ Mon).core (finSumFinEquiv (Sum.inr j)) =
      (Mon j).core := by
  show frameTupleCore source δ Mon (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The product of the raw packet and its monomial, as a real polynomial in the `2 n` packets. -/
def frameMonomialPoly (N : ℕ) (j : Fin N) : PacketPolynomial (N + N) :=
  PacketPolynomial.mul (PacketPolynomial.input (finSumFinEquiv (Sum.inl j)))
    (PacketPolynomial.input (finSumFinEquiv (Sum.inr j)))

/-- Index of the `2 n` tuple in the library over `Sum.elim W Y`. -/
def frameMonomialIndex {ι : Type} {N : ℕ} (index : Fin N → ι) (e : Fin (N + N)) :
    ι ⊕ Fin N :=
  Sum.elim (fun j => Sum.inl (index j)) (fun j => Sum.inr j) (finSumFinEquiv.symm e)

/-- The product polynomial series is the product of its two input series. -/
theorem frameMonomialPoly_series {m n : ℕ} {b : Space n} (N : ℕ) (j : Fin N)
    (g : Fin (N + N) → Retest.CoefficientArray m (ComplexOrdinaryGerm b)) :
    (frameMonomialPoly N j).series g =
      (g (finSumFinEquiv (Sum.inl j))).toHahnSeries *
        (g (finSumFinEquiv (Sum.inr j))).toHahnSeries := rfl

theorem frameMonomialTuple_data_inl {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (j : Fin T.equationCount) :
    HEq ((frameMonomialTuple source δ Mon).data (finSumFinEquiv (Sum.inl j)))
      (source.raw j).data := by
  show HEq (frameTupleData source δ Mon
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j)))) (source.raw j).data
  generalize hidx : finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j)) = idx
  have hsum : idx = Sum.inl j := by
    rw [← hidx]
    exact Equiv.symm_apply_apply _ _
  cases hsum
  rfl

theorem frameMonomialTuple_data_inr {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (δ : Retest.FlagExponent source.scaleCount)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (j : Fin T.equationCount) :
    HEq ((frameMonomialTuple source δ Mon).data (finSumFinEquiv (Sum.inr j)))
      (Mon j).data := by
  show HEq (frameTupleData source δ Mon
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)))) (Mon j).data
  generalize hidx : finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)) = idx
  have hsum : idx = Sum.inr j := by
    rw [← hidx]
    exact Equiv.symm_apply_apply _ _
  cases hsum
  rfl

end Hilbert16.TerminalModels.TerminalRecipe

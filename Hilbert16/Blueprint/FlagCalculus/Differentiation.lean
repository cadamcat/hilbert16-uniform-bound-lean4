import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.CapturedDerivativeWords
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.Data
import Hilbert16.IndependentDerivatives.RetainedTailHeld
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTailProduction
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.OwningSymbols.Step
import Hilbert16.OwningSymbols.SymbolConversion
import Hilbert16.OwningSymbols.Tails
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedOwningWordBounds
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-!
# Owning-band symbols and differentiated packet trees

A logarithmic derivative symbol starts at its own band. Its later raw
coefficients retain their local functions, finite differentiated transitions
and supported defects. The full derivative of an expression is a separate
packet with an actual central function.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter Hilbert16.OwningSymbols Hilbert16.RetestCompatibility.DerivativePassive
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Packages

/-- Construct own-band tail trees by induction on total derivative order and
descending band index. The highest background derivatives are solved using
the positive-order inverse of I-E; no derivative closure is assumed there.
Source: 04-calculus.tex:356–390. -/
theorem packet_owning_derivative_symbols (C : PacketCore Tag F n b) (D : PacketData C) :
    PacketPathSupply C D → Nonempty (OwningDerivativeSymbols C) :=
  fun _ => ⟨fun i slot => (Hilbert16.OwningSymbols.symbolTail_all C D i slot).some.toSymbol⟩

/-- Independent differentiation of the actual transitions gives the full
formal monomial rule. Extra finite depth pays the differentiated shifts;
zero ordinary germs and positivity are preserved.
Source: 04-calculus.tex:356–402. The differentiated symbols retain the source bounds
at this slot and the same finite formulas on a longer backward interval,
03-separation.tex:1380–1392 and 04-calculus.tex:46–77,356–402,407–429. -/
theorem packet_independent_differentiation (C : PacketCore Tag F n b) (D : PacketData C)
    (V : PacketPathSupply C D) (S : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n + k))
    (hsource : ∀ q, ∃ theta : PacketRequest m n k b → ℝ, (∀ R, 0 < theta R) ∧
      Hilbert16.IndependentDerivatives.OwningSymbolFactorTransport (S q slot) theta ∧
      Hilbert16.IndependentDerivatives.SymbolBackstepStable (S q slot))
    (hwords : ∀ (q : Fin m) {R Q : PacketRequest m n k b}
        (hR : TailRequest q R) (hQ : TailRequest q Q),
      R.derivatives ⊆ Q.derivatives →
        ((S q slot).demand R hR).derivatives ⊆ ((S q slot).demand Q hQ).derivatives)
    (hheld : Hilbert16.IndependentDerivatives.DerivativeTailHeld D S slot) :
    Nonempty (IndependentDerivativePacket C S slot) := by
  obtain ⟨K, hK⟩ :=
    Hilbert16.IndependentDerivatives.derivativeConstruction_exists_with_sources C D S slot hsource hheld
  obtain ⟨data⟩ := Hilbert16.IndependentDerivatives.derivativeData_exists C D S slot K
    (hK.prepare_words_mono hwords) hK.evaluation.coverage (K.cutoffJets_of_lifts hK.evaluation.cutoff)
  exact ⟨{
    core := K.core
    data := data
    path_supply := data.pathSupply
    restriction := K.restriction
    free_domain := K.free_domain
    room := K.room
    actual := K.actual
    formal := K.formal
    positive := K.positive
    strict_positive := K.strict_positive
    evaluationMap := K.evaluationMap }⟩

end Packages

/-- The symbol constructor supplies the exact additional input of raw
independent differentiation. -/
theorem packet_derivative_calculus (C : PacketCore Tag F n b) (D : PacketData C)
    (V : PacketPathSupply C D) (slot : ComplexDerivativeSlot (n + k)) :
    ∃ S : OwningDerivativeSymbols C, Nonempty (IndependentDerivativePacket C S slot) := by
  exact ⟨retainedSymbols C D, Packages.packet_independent_differentiation C D V (retainedSymbols C D) slot
    (fun q => retainedSymbols_sources C D q slot) (fun q => retainedSymbols_words_mono C D q slot)
    (Hilbert16.IndependentDerivatives.retainedSymbols_derivativeTailHeld C D slot)⟩

#print axioms coefficientSlotDerivative_zero
#print axioms Packages.packet_owning_derivative_symbols
#print axioms Packages.packet_independent_differentiation
#print axioms packet_derivative_calculus

end Hilbert16.Blueprint

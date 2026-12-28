import Hilbert16.Blueprint.FlagCalculus.Differentiation
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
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
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-!
# Independent differentiation of packets

Source: 04-calculus.tex:356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The derivative packet retains the concrete core and loose evaluation of
the construction used to form its datum.
Source: `04-calculus.tex:95–127,356–402`. -/
def DerivativePacketCaptured {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
    {slot : ComplexDerivativeSlot (n + k)} (D : PacketData C)
    (I : IndependentDerivativePacket C S slot) : Prop :=
  ∃ K : DerivativeConstruction C S slot,
    DerivativeCoreCaptured D slot K.core ∧ I.core = K.core ∧
    HEq I.evaluationMap K.evaluationMap

end Hilbert16.IndependentDerivatives

namespace Hilbert16.Blueprint.Packages

open Hilbert16.IndependentDerivatives Hilbert16.OwningSymbols Hilbert16.RetestCompatibility.DerivativePassive

/-- Assemble the derivative packet with the source certificates of its
actual core and loose evaluation. Source: 04-calculus.tex:95–127,356–402. The differentiated symbols retain the source bounds
at this slot and the same finite formulas on a longer backward interval,
03-separation.tex:1380–1392 and 04-calculus.tex:46–77,356–402,407–429. -/
theorem packet_independent_differentiation_with_sources
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (D : PacketData C)
    (S : OwningDerivativeSymbols C) (slot : ComplexDerivativeSlot (n + k))
    (hsource : ∀ q, ∃ theta : PacketRequest m n k b → ℝ, (∀ R, 0 < theta R) ∧
      Hilbert16.IndependentDerivatives.OwningSymbolFactorTransport (S q slot) theta ∧
      Hilbert16.IndependentDerivatives.SymbolBackstepStable (S q slot))
    (hwords : ∀ (q : Fin m) {R Q : PacketRequest m n k b}
        (hR : TailRequest q R) (hQ : TailRequest q Q),
      R.derivatives ⊆ Q.derivatives →
        ((S q slot).demand R hR).derivatives ⊆ ((S q slot).demand Q hQ).derivatives)
    (hheld : DerivativeTailHeld D S slot) :
    ∃ I : IndependentDerivativePacket C S slot, ∃ K : DerivativeConstruction C S slot,
      DerivativeSourceCaptured D K ∧ I.core = K.core ∧ HEq I.evaluationMap K.evaluationMap := by
  obtain ⟨K, hK⟩ := derivativeConstruction_exists_with_sources C D S slot hsource hheld
  obtain ⟨data⟩ := derivativeData_exists C D S slot K (hK.prepare_words_mono hwords)
    hK.evaluation.coverage (K.cutoffJets_of_lifts hK.evaluation.cutoff)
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
    evaluationMap := K.evaluationMap }, K, hK, rfl, HEq.rfl⟩

/-- Independent differentiation of the actual transitions gives the full formal
monomial rule. Source: 04-calculus.tex:356–402. The differentiated symbols retain the source bounds
at this slot and the same finite formulas on a longer backward interval,
03-separation.tex:1380–1392 and 04-calculus.tex:46–77,356–402,407–429. -/
theorem packet_independent_differentiation_captured
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (D : PacketData C)
    (S : OwningDerivativeSymbols C) (slot : ComplexDerivativeSlot (n + k))
    (hsource : ∀ q, ∃ theta : PacketRequest m n k b → ℝ, (∀ R, 0 < theta R) ∧
      Hilbert16.IndependentDerivatives.OwningSymbolFactorTransport (S q slot) theta ∧
      Hilbert16.IndependentDerivatives.SymbolBackstepStable (S q slot))
    (hwords : ∀ (q : Fin m) {R Q : PacketRequest m n k b}
        (hR : TailRequest q R) (hQ : TailRequest q Q),
      R.derivatives ⊆ Q.derivatives →
        ((S q slot).demand R hR).derivatives ⊆ ((S q slot).demand Q hQ).derivatives)
    (hheld : DerivativeTailHeld D S slot) :
    ∃ I : IndependentDerivativePacket C S slot, DerivativePacketCaptured D I := by
  obtain ⟨I, K, hK, hcore, hmap⟩ := packet_independent_differentiation_with_sources C D S slot hsource hwords hheld
  exact ⟨I, K, hK.coreCaptured, hcore, hmap⟩

/-- Independent differentiation of the actual transitions gives the full formal
monomial rule. Source: `04-calculus.tex:356–402`. The differentiated symbols retain the source bounds
at this slot and the same finite formulas on a longer backward interval,
03-separation.tex:1380–1392 and 04-calculus.tex:46–77,356–402,407–429. -/
theorem packet_independent_differentiation_proof
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (D : PacketData C)
    (_V : PacketPathSupply C D) (S : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n + k))
    (hsource : ∀ q, ∃ theta : PacketRequest m n k b → ℝ, (∀ R, 0 < theta R) ∧
      Hilbert16.IndependentDerivatives.OwningSymbolFactorTransport (S q slot) theta ∧
      Hilbert16.IndependentDerivatives.SymbolBackstepStable (S q slot))
    (hwords : ∀ (q : Fin m) {R Q : PacketRequest m n k b}
        (hR : TailRequest q R) (hQ : TailRequest q Q),
      R.derivatives ⊆ Q.derivatives →
        ((S q slot).demand R hR).derivatives ⊆ ((S q slot).demand Q hQ).derivatives)
    (hheld : DerivativeTailHeld D S slot) :
    Nonempty (IndependentDerivativePacket C S slot) := by
  obtain ⟨I, _⟩ := packet_independent_differentiation_captured C D S slot hsource hwords hheld
  exact ⟨I⟩

/-- The retained owning symbols pay the source bounds and the prepared
word condition at their actual derivative slot. -/
theorem packet_independent_differentiation_retained
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (D : PacketData C) (slot : ComplexDerivativeSlot (n + k)) :
    ∃ I : IndependentDerivativePacket C (retainedSymbols C D) slot,
      ∃ K : DerivativeConstruction C (retainedSymbols C D) slot,
        DerivativeSourceCaptured D K ∧ I.core = K.core ∧ HEq I.evaluationMap K.evaluationMap :=
  packet_independent_differentiation_with_sources C D (retainedSymbols C D) slot
    (fun q => retainedSymbols_sources C D q slot) (fun q => retainedSymbols_words_mono C D q slot)
    (Hilbert16.IndependentDerivatives.retainedSymbols_derivativeTailHeld C D slot)

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.Blueprint.Packages.packet_independent_differentiation_proof

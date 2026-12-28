import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

/-- Two start-restricted evaluations agreeing with the same old evaluation
have the same data on the same new test: domains, lifts, terminal lift and every
atom's lift and jets. Each keeps its own comparisons for the times it covers.
Source: 03-separation.tex:91–112; 04-calculus.tex:93–127. -/
theorem passiveProfile_startEvaluation_eq
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T U : PacketTest F n b R}
    (E : PacketEvaluation C T) (E₁ E₂ : PacketEvaluation C U)
    (first : PacketStartEvaluationAgreement E E₁)
    (second : PacketStartEvaluationAgreement E E₂) :
    E₁.domain = E₂.domain ∧ E₁.backgroundRawDomain = E₂.backgroundRawDomain ∧
      E₁.cutoffDomain = E₂.cutoffDomain ∧ E₁.lift = E₂.lift ∧
      E₁.terminalLift = E₂.terminalLift ∧
      ∀ atom : PacketAtom C, (atom.evaluation E₁).lift = (atom.evaluation E₂).lift ∧
        (atom.evaluation E₁).jet = (atom.evaluation E₂).jet :=
  ⟨first.domains.trans second.domains.symm,
    first.backgroundRawDomains.trans second.backgroundRawDomains.symm,
    first.cutoffDomains.trans second.cutoffDomains.symm,
    first.lifts.trans second.lifts.symm,
    funext fun sign =>
      (E₁.raw_terminal_lift sign 0).symm.trans
        ((first.atom_lifts (PacketAtom.raw sign (PacketLabel.leaf m 0))).trans
        ((second.atom_lifts (PacketAtom.raw sign (PacketLabel.leaf m 0))).symm.trans
        (E₂.raw_terminal_lift sign 0))),
    fun atom => ⟨(first.atom_lifts atom).trans (second.atom_lifts atom).symm,
      (first.atom_jets atom).trans (second.atom_jets atom).symm⟩⟩

end Hilbert16.OrdinaryPacketPackages

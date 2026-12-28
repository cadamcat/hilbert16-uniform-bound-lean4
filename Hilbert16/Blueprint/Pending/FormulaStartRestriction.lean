import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Later angular starts for packet data -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Formula jets survive restriction of their evaluation domain.
Copy V.jet. The atom-domain premise supplies coverage. In local_formula use
hsub, rewrite the input by hinput, and use the identical atom lifts; ambient
representatives, regularity and all independent jet identities then copy.
Source: 04-calculus.tex:101–109,108–122. -/
theorem formulaEvaluation_startRestriction_exists {T U : PacketTest F n b R}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C U}
    (hinput : U.input = T.input) (agree : PacketStartEvaluationAgreement E E')
    (f : PacketFormula C) {D D' : Set ℂ} (hsub : D' ⊆ D)
    (hdomains : ∀ atom ∈ f.atoms, D' ⊆ atom.domain E') (V : FormulaEvaluation E f D) :
    ∃ V' : FormulaEvaluation E' f D', V'.jet = V.jet := by
  refine ⟨{ atom_domains := hdomains, jet := V.jet, local_formula := ?_ }, rfl⟩
  intro z hz
  obtain ⟨W, v, hW, hzW, hatoms, hreg, hjet⟩ := V.local_formula z (hsub hz)
  refine ⟨W, v, hW, ?_, ?_, hreg, ?_⟩
  · rw [hinput]
    exact hzW
  · intro a ha
    obtain ⟨r, htag, hdom, heq⟩ := hatoms a ha
    exact ⟨r, htag.trans (agree.atom_lifts a).symm, hdom, heq⟩
  · intro word
    rw [hinput]
    exact hjet word

end Hilbert16.Blueprint

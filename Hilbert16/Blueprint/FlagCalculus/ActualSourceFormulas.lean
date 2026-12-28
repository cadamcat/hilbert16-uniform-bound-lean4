import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Formula evaluations from original ambient source identities -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Original source formulas construct all ambient formula jets on a common
local neighborhood. Only finitely many original representatives are needed
at each point. No formula evaluation is a premise.
Source: 04-calculus.tex:95–127,245–313. -/
def formulaEvaluationOfActualSources (E : PacketEvaluation C T) (f : PacketFormula C)
    (D : Set ℂ) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (domains : ∀ a ∈ f.atoms, D ⊆ a.domain E)
    (actual : ∀ a ∈ f.atoms, ∀ r x, x ∈ a.function.domain r → a.function.value r x = v a x)
    (regular : ∀ x, f.RegularAt v x) : FormulaEvaluation E f D where
  atom_domains := domains
  jet := fun word z => complexIndependentJet word (f.eval v) (T.input z)
  local_formula := by
    classical
    intro z hz
    let entries := f.atoms.toFinset
    let r : ∀ a : entries, RepresentativeAt a.val.function ((a.val.evaluation E).lift) (T.input z) :=
      fun a => Classical.choose ((a.val.evaluation E).sample_representative
        (domains a.val (by simpa only [entries, List.mem_toFinset] using a.property) hz))
    let W := ⋂ a : entries, a.val.function.domain (r a).representative
    have hW : IsOpen W := isOpen_iInter_of_finite fun a =>
      a.val.function.domain_open (r a).representative
    have hzW : T.input z ∈ W := mem_iInter.mpr fun a => (r a).contains
    refine ⟨W, v, hW, hzW, ?_, fun x _ => regular x, fun _ => rfl⟩
    intro a ha
    let a' : entries := ⟨a, by simpa only [entries, List.mem_toFinset] using ha⟩
    refine ⟨(r a').representative, (r a').same_lift, ?_, ?_⟩
    · intro x hx
      exact mem_iInter.mp hx a'
    · intro x hx
      exact (actual a ha (r a').representative x (mem_iInter.mp hx a')).symm

/-- Every independent derivative of an identically zero ambient source
vanishes, including the original undifferentiated value. -/
theorem complexIndependentJet_zero {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (0 : ComplexSpace d → ℂ) = 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
    funext x
    change fderiv ℝ (complexIndependentJet rest (0 : ComplexSpace d → ℂ)) x _ = 0
    rw [ih]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

/-- Exact cancellation of the original ambient formula proves all its
independently differentiated remainder estimates with zero error.
Source: 04-calculus.tex:101–127,245–313. -/
theorem formulaEvaluationOfActualSources_zero (E : PacketEvaluation C T) (f : PacketFormula C)
    (D : Set ℂ) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (domains : ∀ a ∈ f.atoms, D ⊆ a.domain E)
    (actual : ∀ a ∈ f.atoms, ∀ r x, x ∈ a.function.domain r → a.function.value r x = v a x)
    (regular : ∀ x, f.RegularAt v x) (zero : f.eval v = 0)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (formulaEvaluationOfActualSources E f D v domains actual regular).jet word z = 0 := by
  change complexIndependentJet word (f.eval v) (T.input z) = 0
  rw [zero, complexIndependentJet_zero]
  rfl

#print axioms formulaEvaluationOfActualSources
#print axioms complexIndependentJet_zero
#print axioms formulaEvaluationOfActualSources_zero

end Hilbert16.Blueprint

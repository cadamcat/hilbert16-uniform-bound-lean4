import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceCopies
import Hilbert16.Blueprint.Systems
/-! # Atom domains in reselected finite formulas -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Reselection preserves the atom list of a finite formula, index by index.
Source: 04-calculus.tex:95–109,141–158. -/
private theorem packetFormula_reselectRealLift_atoms (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (f : PacketFormula C) :
    (f.reselectRealLift C L hL).atoms =
      f.atoms.map (PacketAtom.reselectRealLift C L hL) := by
  induction f with
  | constant _ =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms, List.map_nil]
  | coordinate _ =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms, List.map_nil]
  | atom _ =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms,
      List.map_cons, List.map_nil]
  | add _ _ ihf ihg =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms, ihf, ihg,
      List.map_append]
  | mul _ _ ihf ihg =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms, ihf, ihg,
      List.map_append]
  | inv _ ih =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms, ih]
  | exp _ ih =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms, ih]
  | differentiate _ _ ih =>
    simp only [PacketFormula.reselectRealLift, PacketFormula.atoms, ih]

/-- An atom and its reselected index use the same complex domain.
Source: 04-calculus.tex:95–109,141–158. -/
private theorem packetAtom_domain_reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (a : PacketAtom C) :
    (a.reselectRealLift C L hL).domain (E.reselectRealLift C L hL) =
      a.domain E := by
  cases a <;> rfl

/-- Every mapped atom uses its original actual domain. Induct on the finite
formula to identify its atom list, then inspect the atom constructor.
No real-lift equality outside the actual domain is used.
Source: 04-calculus.tex:95–109,141–158. -/
theorem formulaEvaluation_reselect_atom_domains (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (f : PacketFormula C) {D : Set ℂ}
    (V : FormulaEvaluation E f D) :
    ∀ a ∈ (f.reselectRealLift C L hL).atoms,
      D ⊆ a.domain (E.reselectRealLift C L hL) := by
  intro a ha
  rw [packetFormula_reselectRealLift_atoms] at ha
  obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
  rw [packetAtom_domain_reselectRealLift C L hL E a0]
  exact V.atom_domains a0 ha0

end Hilbert16.Blueprint

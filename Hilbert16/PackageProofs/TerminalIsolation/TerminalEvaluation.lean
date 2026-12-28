import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
import Hilbert16.PackageProofs.TerminalIsolation.PieceEvaluation
/-!
# Actual evaluations of the final finite transition

The requested prefix, selected child and last logarithm have representatives
on the same collar. Their finite local intersection gives the exact formula
and its independent jets before substituting the path.
Source: 03-separation.tex:1065–1116,1226–1238; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Hilbert16.Blueprint

theorem terminalFormula_atom_cases {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (atom : PacketAtom C) (ha : atom ∈ (childIsolationFormula C sign p ell a).atoms) :
    atom = PacketAtom.logarithm sign p p ∨
      atom = PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∨
      atom = PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a) := by
  simpa [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms,
    List.mem_append, List.mem_cons, List.mem_singleton] using ha

theorem terminalFormula_regular {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (childIsolationFormula C sign p ell a).RegularAt v x := by
  simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.RegularAt]


variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Covered atoms supply one actual evaluation of the terminal isolation formula. -/
theorem exists_terminal_formula_evaluation (E : PacketEvaluation C T) (sign : Bool)
    (p : Fin m) (ell : Space m) (exponent : ℝ) (Ω : Set ℂ)
    (hlog : Ω ⊆ (T.geometry.room sign p).domain)
    (hprefix : Ω ⊆ E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩)
    (hchild : Ω ⊆ E.domain sign (PacketLabel.child p (prefixCoefficients ell p) exponent)) :
    Nonempty (FormulaEvaluation E (childIsolationFormula C sign p ell exponent) Ω) := by
  classical
  have hD : ∀ atom ∈ (childIsolationFormula C sign p ell exponent).atoms, Ω ⊆ atom.domain E := by
    intro atom ha
    rcases terminalFormula_atom_cases sign p ell exponent atom ha with rfl | rfl | rfl
    · simpa [PacketAtom.domain] using hlog
    · simpa [PacketAtom.domain] using hprefix
    · simpa [PacketAtom.domain] using hchild
  have hex : ∀ z : ℂ,
      ∃ (W : Set (ComplexSpace (n + k))) (v : PacketAtom C → ComplexSpace (n + k) → ℂ),
        z ∈ Ω →
          IsOpen W ∧ T.input z ∈ W ∧
          (∀ a ∈ (childIsolationFormula C sign p ell exponent).atoms, ∃ r : a.function.Representative,
            a.function.tag r = (a.evaluation E).lift ∧ W ⊆ a.function.domain r ∧
              Set.EqOn (v a) (a.function.value r) W) ∧
          (∀ x ∈ W, (childIsolationFormula C sign p ell exponent).RegularAt v x) := by
    intro z
    by_cases hz : z ∈ Ω
    · let entries : Finset (PacketAtom C) :=
        (childIsolationFormula C sign p ell exponent).atoms.toFinset
      have hmem : ∀ a : {x : PacketAtom C // x ∈ entries},
          a.val ∈ (childIsolationFormula C sign p ell exponent).atoms := fun a =>
        by simpa only [entries, List.mem_toFinset] using a.property
      let r : ∀ a : {x : PacketAtom C // x ∈ entries},
          RepresentativeAt a.val.function ((a.val.evaluation E).lift) (T.input z) :=
        fun a => Classical.choose (locallyRepresentativeAt (a.val.evaluation E)
          (hD a.val (hmem a) hz))
      refine ⟨⋂ a : {x : PacketAtom C // x ∈ entries},
          a.val.function.domain (r a).representative,
        fun a => if h : a ∈ entries then a.function.value (r ⟨a, h⟩).representative
          else fun _ => 0, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · exact isOpen_iInter_of_finite fun a =>
          a.val.function.domain_open (r a).representative
      · exact Set.mem_iInter.mpr fun a => (r a).contains
      · intro a ha
        have hae : a ∈ entries := by simpa only [entries, List.mem_toFinset] using ha
        refine ⟨(r ⟨a, hae⟩).representative, (r ⟨a, hae⟩).same_lift,
          fun x hx => Set.mem_iInter.mp hx ⟨a, hae⟩, ?_⟩
        intro x _hx
        show (if h : a ∈ entries then a.function.value (r ⟨a, h⟩).representative
          else fun _ => 0) x = _
        rw [dif_pos hae]
      · intro x _hx
        exact terminalFormula_regular sign p ell exponent _ x
    · exact ⟨∅, fun _ _ => 0, fun h => absurd h hz⟩
  choose Wz vz hWz using hex
  exact ⟨{
    atom_domains := hD,
    jet := fun word z =>
      complexIndependentJet word ((childIsolationFormula C sign p ell exponent).eval (vz z)) (T.input z),
    local_formula := fun z hz => ⟨Wz z, vz z, (hWz z hz).1, (hWz z hz).2.1,
      (hWz z hz).2.2.1, (hWz z hz).2.2.2, fun _ => rfl⟩ }⟩

end Hilbert16.PackageProofs.TerminalIsolation

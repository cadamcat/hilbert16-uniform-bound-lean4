import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChildIsolation.FiniteBudget
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceFormula
/-
Finite child isolation: an ambient evaluation of the selected-child formula.

The formula multiplies the level-`p` prefix by the exponential of the selected
exponent times the level-`p` logarithm, then subtracts the selected child.
It has no inversion, so regularity is immediate. On any set contained in the
three atom domains, one local representative of each atom supplies every
independent jet.
Source: 03-separation.tex:132–147; 04-calculus.tex:101–109.
-/
noncomputable section

namespace Hilbert16.ChildIsolation

open Classical
open Set
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The isolation formula uses the level-`p` logarithm, the selected prefix,
and the selected child, and no other atom. -/
theorem childIsolation_atom_cases (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (atom : PacketAtom C) (ha : atom ∈ (childIsolationFormula C sign p ell a).atoms) :
    atom = PacketAtom.logarithm sign p p ∨
      atom = PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∨
      atom = PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a) := by
  simpa [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms,
    List.mem_append, List.mem_cons, List.mem_singleton] using ha

/-- The isolation formula never divides, so it is regular at every reading. -/
theorem childIsolationFormula_regular (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (childIsolationFormula C sign p ell a).RegularAt v x := by
  simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.RegularAt]

/-- Local representatives of the three isolation atoms determine an evaluation
of the formula. The empty jet is the scaled prefix minus the selected child.
Source: 03-separation.tex:132–147; 04-calculus.tex:101–109. -/
noncomputable def childIsolationFormulaEvaluation {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ) {D : Set ℂ}
    (hDlog : D ⊆ (T.geometry.room sign p).domain)
    (hDprefix : D ⊆ E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩)
    (hDchild : D ⊆ E.domain sign (PacketLabel.child p (prefixCoefficients ell p) a)) :
    FormulaEvaluation E (childIsolationFormula C sign p ell a) D := by
  have logSpec : ∀ z, z ∈ D → ∃ r : (C.logarithm sign p p).Representative,
      (C.logarithm sign p p).tag r = (E.logarithm sign p p).lift ∧
        T.input z ∈ (C.logarithm sign p p).domain r := by
    intro z hz
    obtain ⟨_W, r, _, hzW, htag, hlocal⟩ :=
      (E.logarithm sign p p).locally_represented z (hDlog hz)
    exact ⟨r, htag, (hlocal z ⟨hzW, hDlog hz⟩).1⟩
  have prefixSpec : ∀ z, z ∈ D →
      ∃ r : (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).Representative,
      (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).tag r =
          (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).lift ∧
        T.input z ∈ (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).domain r := by
    intro z hz
    obtain ⟨_W, r, _, hzW, htag, hlocal⟩ :=
      (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).locally_represented z
        (hDprefix hz)
    exact ⟨r, htag, (hlocal z ⟨hzW, hDprefix hz⟩).1⟩
  have childSpec : ∀ z, z ∈ D →
      ∃ r : (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).Representative,
      (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).tag r =
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).lift ∧
        T.input z ∈
          (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).domain r := by
    intro z hz
    obtain ⟨_W, r, _, hzW, htag, hlocal⟩ :=
      (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).locally_represented z
        (hDchild hz)
    exact ⟨r, htag, (hlocal z ⟨hzW, hDchild hz⟩).1⟩
  let rLog : ∀ z, z ∈ D → (C.logarithm sign p p).Representative :=
    fun z hz => Classical.choose (logSpec z hz)
  let rPrefix : ∀ z, z ∈ D →
      (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).Representative :=
    fun z hz => Classical.choose (prefixSpec z hz)
  let rChild : ∀ z, z ∈ D →
      (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).Representative :=
    fun z hz => Classical.choose (childSpec z hz)
  have htagLog : ∀ z (hz : z ∈ D),
      (C.logarithm sign p p).tag (rLog z hz) = (E.logarithm sign p p).lift :=
    fun z hz => (Classical.choose_spec (logSpec z hz)).1
  have hmemLog : ∀ z (hz : z ∈ D),
      T.input z ∈ (C.logarithm sign p p).domain (rLog z hz) :=
    fun z hz => (Classical.choose_spec (logSpec z hz)).2
  have htagPrefix : ∀ z (hz : z ∈ D),
      (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).tag (rPrefix z hz) =
        (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).lift :=
    fun z hz => (Classical.choose_spec (prefixSpec z hz)).1
  have hmemPrefix : ∀ z (hz : z ∈ D),
      T.input z ∈ (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).domain
        (rPrefix z hz) :=
    fun z hz => (Classical.choose_spec (prefixSpec z hz)).2
  have htagChild : ∀ z (hz : z ∈ D),
      (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).tag (rChild z hz) =
        (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).lift :=
    fun z hz => (Classical.choose_spec (childSpec z hz)).1
  have hmemChild : ∀ z (hz : z ∈ D),
      T.input z ∈ (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).domain
        (rChild z hz) :=
    fun z hz => (Classical.choose_spec (childSpec z hz)).2
  let v : ∀ z, z ∈ D → PacketAtom C → ComplexSpace (n + k) → ℂ := fun z hz atom =>
    match atom with
    | .logarithm s j l =>
        if s = sign ∧ j = p ∧ l = p then (C.logarithm sign p p).value (rLog z hz) else 0
    | .raw s label =>
        if s = sign ∧ label = ⟨p.castSucc, prefixCoefficients ell p⟩ then
          (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).value (rPrefix z hz)
        else if s = sign ∧ label = PacketLabel.child p (prefixCoefficients ell p) a then
          (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).value
            (rChild z hz)
        else 0
    | _ => 0
  refine {
    atom_domains := ?_
    jet := fun word z => if hz : z ∈ D then
      complexIndependentJet word
        ((childIsolationFormula C sign p ell a).eval (v z hz)) (T.input z) else 0
    local_formula := ?_ }
  · intro atom ha
    rcases childIsolation_atom_cases sign p ell a atom ha with rfl | rfl | rfl
    · simpa [PacketAtom.domain] using hDlog
    · simpa [PacketAtom.domain] using hDprefix
    · simpa [PacketAtom.domain] using hDchild
  · intro z hz
    let rL := rLog z hz
    let rP := rPrefix z hz
    let rC := rChild z hz
    let W : Set (ComplexSpace (n + k)) :=
      (C.logarithm sign p p).domain rL ∩
        (C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).domain rP ∩
          (C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).domain rC
    refine ⟨W, v z hz, ?_, ?_, ?_, ?_, ?_⟩
    · exact IsOpen.inter (IsOpen.inter ((C.logarithm sign p p).domain_open rL)
        ((C.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).domain_open rP))
        ((C.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).domain_open rC)
    · exact ⟨⟨hmemLog z hz, hmemPrefix z hz⟩, hmemChild z hz⟩
    · intro atom ha
      rcases childIsolation_atom_cases sign p ell a atom ha with rfl | rfl | rfl
      · refine ⟨rL, ?_, ?_, ?_⟩
        · simpa [PacketAtom.function, PacketAtom.evaluation] using htagLog z hz
        · intro _ hy
          exact hy.1.1
        · intro y _
          simp only [v, PacketAtom.function]
          rfl
      · refine ⟨rP, ?_, ?_, ?_⟩
        · simpa [PacketAtom.function, PacketAtom.evaluation] using htagPrefix z hz
        · intro _ hy
          exact hy.1.2
        · intro y _
          simp only [v, PacketAtom.function]
          rfl
      · refine ⟨rC, ?_, ?_, ?_⟩
        · simpa [PacketAtom.function, PacketAtom.evaluation] using htagChild z hz
        · intro _ hy
          exact hy.2
        · intro y _
          have hne : PacketLabel.child p (prefixCoefficients ell p) a ≠
              ⟨p.castSucc, prefixCoefficients ell p⟩ := by
            intro h
            have hval := congrArg (fun lab : PacketLabel m => lab.1.val) h
            simp [PacketLabel.child, Fin.val_castSucc] at hval
          simp only [v, PacketAtom.function, true_and, ite_true]
          rw [ite_eq_right hne]
    · intro x _
      exact childIsolationFormula_regular sign p ell a (v z hz) x
    · intro word
      rw [dite_eq_left hz]

/-- The empty jet of that evaluation is the scaled prefix minus the selected child. -/
theorem childIsolationFormulaEvaluation_empty {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ) {D : Set ℂ}
    (hDlog : D ⊆ (T.geometry.room sign p).domain)
    (hDprefix : D ⊆ E.domain sign ⟨p.castSucc, prefixCoefficients ell p⟩)
    (hDchild : D ⊆ E.domain sign (PacketLabel.child p (prefixCoefficients ell p) a))
    {z : ℂ} (hz : z ∈ D) :
    (childIsolationFormulaEvaluation E sign p ell a hDlog hDprefix hDchild).jet [] z =
      Complex.exp ((a : ℂ) * Complex.exp ((E.logarithm sign p p).jet [] z)) *
        (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
      (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z :=
  childIsolation_empty_scalar sign p ell a
    (childIsolationFormulaEvaluation E sign p ell a hDlog hDprefix hDchild) hz

end Hilbert16.ChildIsolation

#print axioms Hilbert16.ChildIsolation.childIsolation_atom_cases
#print axioms Hilbert16.ChildIsolation.childIsolationFormula_regular
#print axioms Hilbert16.ChildIsolation.childIsolationFormulaEvaluation
#print axioms Hilbert16.ChildIsolation.childIsolationFormulaEvaluation_empty

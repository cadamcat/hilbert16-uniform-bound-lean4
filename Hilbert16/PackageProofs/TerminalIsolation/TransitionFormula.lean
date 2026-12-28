import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.TerminalIsolation.TerminalEvaluation
/-!
# Atoms and values of finite transition formulas

Source: 03-separation.tex:132–147,1065–1116; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem terminalFormula_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ) (x : ComplexSpace (n + k)) :
    (childIsolationFormula C sign p ell a).eval v x =
      Complex.exp ((a : ℂ) * Complex.exp (v (.logarithm sign p p) x)) *
        v (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x -
        v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x := by
  simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.eval]
  ring

private theorem terminalEval_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
      simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
        List.map_cons, List.sum_cons]
      rw [← PacketFormula.sum, ih]

private def terminalTransitionTerm {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (p : Fin m)
    (α : Space p.val) (t : ℝ) : PacketFormula C :=
  .mul (.exp (.mul (.constant (-(t : ℂ)))
      (.exp (.atom (.logarithm sign p p)))))
    (.atom (.raw sign (PacketLabel.child p α t)))

private theorem terminalTransition_eq_term_sum {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (p : Fin m) (α : Space p.val) (terms : List ℝ) :
    PacketFormula.transition sign p α terms =
      (PacketFormula.sub (PacketFormula.atom (PacketAtom.raw (C := C) sign
        ⟨p.castSucc, α⟩))
        (PacketFormula.sum (terms.map (terminalTransitionTerm (C := C) sign p α))) :
          PacketFormula C) := by
  unfold PacketFormula.transition terminalTransitionTerm
  rfl

private theorem terminalFormulaSum_atom_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {fs : List (PacketFormula C)} {f : PacketFormula C} {atom : PacketAtom C}
    (hf : f ∈ fs) (ha : atom ∈ f.atoms) :
    atom ∈ (PacketFormula.sum fs).atoms := by
  induction fs with
  | nil => cases hf
  | cons g fs ih =>
      rcases List.mem_cons.mp hf with hfg | hgs
      · subst f
        simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
        exact List.mem_append_left _ ha
      · simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
        exact List.mem_append_right _ (ih hgs)

theorem terminalTransition_child_atom_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (p : Fin m) (α : Space p.val) (terms : List ℝ)
    {t : ℝ} (ht : t ∈ terms) :
    PacketAtom.raw (C := C) sign (PacketLabel.child p α t) ∈
      (PacketFormula.transition (C := C) sign p α terms).atoms := by
  have hterm : terminalTransitionTerm (C := C) sign p α t ∈
      terms.map (terminalTransitionTerm (C := C) sign p α) :=
    List.mem_map.mpr ⟨t, ht, rfl⟩
  have hchild : PacketAtom.raw (C := C) sign (PacketLabel.child p α t) ∈
      (terminalTransitionTerm (C := C) sign p α t).atoms := by
    simp [terminalTransitionTerm, PacketFormula.atoms]
  have hsum := terminalFormulaSum_atom_mem hterm hchild
  rw [terminalTransition_eq_term_sum]
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  simp only [List.nil_append]
  exact List.mem_append_right _ hsum

theorem terminalTransition_log_atom_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (p : Fin m) (α : Space p.val) (terms : List ℝ)
    {t : ℝ} (ht : t ∈ terms) :
    PacketAtom.logarithm (C := C) sign p p ∈
      (PacketFormula.transition (C := C) sign p α terms).atoms := by
  have hterm : terminalTransitionTerm (C := C) sign p α t ∈
      terms.map (terminalTransitionTerm (C := C) sign p α) :=
    List.mem_map.mpr ⟨t, ht, rfl⟩
  have hlog : PacketAtom.logarithm (C := C) sign p p ∈
      (terminalTransitionTerm (C := C) sign p α t).atoms := by
    simp [terminalTransitionTerm, PacketFormula.atoms]
  have hsum := terminalFormulaSum_atom_mem hterm hlog
  rw [terminalTransition_eq_term_sum]
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  simp only [List.nil_append]
  exact List.mem_append_right _ hsum

theorem terminalReadListSum {α : Type} (xs : List α) (f g : α → ℂ)
    (hfg : ∀ x ∈ xs, f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hfg x List.mem_cons_self, ih (fun y hy => hfg y (List.mem_cons_of_mem x hy))]

theorem terminalTransition_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (α : Space p.val) (terms : List ℝ) (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign p α terms).eval v x =
      v (.raw sign ⟨p.castSucc, α⟩) x -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * Complex.exp (v (.logarithm sign p p) x)) *
            v (.raw sign (PacketLabel.child p α t)) x).sum := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, terminalEval_sum, List.map_map, Function.comp_def]
  ring

end Hilbert16.PackageProofs.TerminalIsolation

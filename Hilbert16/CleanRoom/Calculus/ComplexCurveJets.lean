import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Calculus.CompositeJets
/-! # Jets of a smooth map along curves of complex inputs

Two curves of complex inputs with the same real jets in every coordinate up to an order have the same jets after a
map which is smooth in the real sense. Source: `04-calculus.tex:95–127,825–855,940–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff Topology

/-- Two curves with the same iterated derivatives at a point have the same jets after a smooth map. -/
theorem realJet_comp_eq_of_iteratedFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}
    {g : E → ℂ} {a : ℝ} {r : ℕ} (smooth : ContDiffAt ℝ r f a) (smooth' : ContDiffAt ℝ r f' a)
    (outer : ContDiffAt ℝ r g (f a)) (jets : ∀ j ≤ r, iteratedFDeriv ℝ j f a = iteratedFDeriv ℝ j f' a) :
    ∀ j ≤ r, realJet j (fun x => g (f x)) a = realJet j (fun x => g (f' x)) a := by
  have at_anchor : f a = f' a := by
    simpa only [iteratedFDeriv_zero_apply] using
      congrArg (fun D => D (fun _ : Fin 0 => 0)) (jets 0 (Nat.zero_le r))
  have outer' : ContDiffAt ℝ r g (f' a) := by
    simpa only [← at_anchor] using outer
  intro j hj
  have hj' : (j : ℕ∞ω) ≤ r := by exact_mod_cast hj
  change realJet j (g ∘ f) a = realJet j (g ∘ f') a
  simp only [realJet, ← iteratedDeriv_eq_iterate, iteratedDeriv_eq_iteratedFDeriv]
  rw [iteratedFDeriv_comp outer smooth hj', iteratedFDeriv_comp outer' smooth' hj', ← at_anchor]
  congr 1
  unfold FormalMultilinearSeries.taylorComp
  apply Finset.sum_congr rfl
  intro c _
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  congr 1
  funext i
  exact jets (c.partSize i) ((c.partSize_le i).trans hj)

/-- Curves of complex inputs with the same real jets in every coordinate have the same iterated derivatives. -/
theorem complexCurve_iteratedFDeriv_eq {p : ℕ} {f f' : ℝ → ComplexSpace p} {t : ℝ} {r : ℕ}
    (smooth : ContDiffAt ℝ r f t) (smooth' : ContDiffAt ℝ r f' t)
    (jets : ∀ a ≤ r, ∀ j, realJet a (fun x => f x j) t = realJet a (fun x => f' x j) t) :
    ∀ a ≤ r, iteratedFDeriv ℝ a f t = iteratedFDeriv ℝ a f' t := by
  intro a ha
  have ord : (a : ℕ∞ω) ≤ r := by exact_mod_cast ha
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  congr 1
  funext j
  let L : ComplexSpace p →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℂ) j
  have observe : iteratedDeriv a (L ∘ f) t = iteratedDeriv a (L ∘ f') t := by
    change iteratedDeriv a (fun x => f x j) t = iteratedDeriv a (fun x => f' x j) t
    simpa only [iteratedDeriv_eq_iterate, realJet] using jets a ha j
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left smooth ord, L.iteratedFDeriv_comp_left smooth' ord] at observe
  exact observe

/-- Two curves of complex inputs with the same real jets in every coordinate have the same jets after a map which is
smooth in the real sense. Source: `04-calculus.tex:95–127,825–855,940–1004`. -/
theorem realJet_comp_eq_of_complexJets {p : ℕ} {f f' : ℝ → ComplexSpace p} {g : ComplexSpace p → ℂ} {t : ℝ}
    {r : ℕ} (smooth : ContDiffAt ℝ r f t) (smooth' : ContDiffAt ℝ r f' t) (outer : ContDiffAt ℝ r g (f t))
    (jets : ∀ a ≤ r, ∀ j, realJet a (fun x => f x j) t = realJet a (fun x => f' x j) t) :
    ∀ a ≤ r, realJet a (fun x => g (f x)) t = realJet a (fun x => g (f' x)) t :=
  realJet_comp_eq_of_iteratedFDeriv smooth smooth' outer (complexCurve_iteratedFDeriv_eq smooth smooth' jets)

#print axioms realJet_comp_eq_of_iteratedFDeriv
#print axioms complexCurve_iteratedFDeriv_eq
#print axioms realJet_comp_eq_of_complexJets

end Hilbert16.CleanRoom

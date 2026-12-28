import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.Retest.JetProduct
/-!
# Positional product rules for smooth independent jets

The actual ambient derivatives of smooth functions obey the same ordered
positional partitions as formal derivatives. Repeated slots retain their
multiplicity, and no path is differentiated.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.Retest Set Filter
open scoped Topology

variable {d : ℕ} {ι : Type}

theorem smooth_listSum (L : List ι) (f : ι → ComplexSpace d → ℂ)
    (U : Set (ComplexSpace d)) (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (L.map (fun i => f i x)).sum) U := by
  induction L with
  | nil => simpa only [List.map_nil, List.sum_nil] using (contDiffOn_const (c := (0 : ℂ)))
  | cons i L ih =>
    have ht := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
    simpa only [List.map_cons, List.sum_cons] using (hf i List.mem_cons_self).add ht

/-- Differentiation of a finite list sum on the original open room. -/
theorem fderiv_listSum_apply (L : List ι) (f : ι → ComplexSpace d → ℂ)
    {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) {x : ComplexSpace d} (hx : x ∈ U)
    (v : ComplexSpace d) :
    fderiv ℝ (fun y => (L.map (fun i => f i y)).sum) x v =
      (L.map (fun i => fderiv ℝ (f i) x v)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have ht : ∀ j ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f j) U :=
      fun j hj => hf j (List.mem_cons_of_mem i hj)
    have hdi := ((hf i List.mem_cons_self).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
    have hdt := ((smooth_listSum L f U ht).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
    change fderiv ℝ (fun y => f i y + (L.map (fun j => f j y)).sum) x v = _
    rw [fderiv_fun_add hdi hdt, add_apply, ih ht]
    rfl

/-- Each positional factor word is an actual subword of the original
independent derivative word. -/
theorem derivativePartitions_sublist {α : Type} (word : List α)
    {p : List α × List α} (hp : p ∈ derivativePartitions word) :
    p.1.Sublist word ∧ p.2.Sublist word := by
  induction word generalizing p with
  | nil =>
    have hp' : p = ([], []) := by simpa only [derivativePartitions, List.mem_singleton] using hp
    subst p
    exact ⟨List.Sublist.refl [], List.Sublist.refl []⟩
  | cons a word ih =>
    simp only [derivativePartitions, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ⟨(ih hq).1.cons_cons a, (ih hq).2.cons a⟩
    · exact ⟨(ih hq).1.cons a, (ih hq).2.cons_cons a⟩

/-- The full ambient Leibniz formula for actual smooth functions on an
open independent-coordinate room. Source: 04-calculus.tex:295–313. -/
theorem independentJet_mul {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => f y * g y) x =
      ((derivativePartitions word).map
        (fun p => complexIndependentJet p.1 f x * complexIndependentJet p.2 g x)).sum := by
  induction word generalizing x with
  | nil => simp [complexIndependentJet, derivativePartitions]
  | cons slot word ih =>
    have hlocal : complexIndependentJet word (fun y => f y * g y) =ᶠ[𝓝 x]
        (fun y => ((derivativePartitions word).map
          (fun p => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y)).sum) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    have hsmooth (p : List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d)) :
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y) U :=
      (independentJet_smooth hU hf p.1).mul (independentJet_smooth hU hg p.2)
    change fderiv ℝ (complexIndependentJet word (fun y => f y * g y)) x
      (Pi.single slot.1 (if slot.2 then Complex.I else 1)) = _
    rw [hlocal.fderiv_eq]
    rw [fderiv_listSum_apply (derivativePartitions word) _ hU (fun p _ => hsmooth p) hx]
    simp only [derivativePartitions, List.map_append, List.sum_append, List.map_map]
    rw [← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    have hdf := ((independentJet_smooth hU hf p.1).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdg := ((independentJet_smooth hU hg p.2).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [fderiv_fun_mul hdf hdg]
    simp only [Function.comp_def, complexIndependentJet, add_apply, smul_apply, smul_eq_mul]
    ring

theorem independentJet_add {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => f y + g y) x =
      complexIndependentJet word f x + complexIndependentJet word g x := by
  induction word generalizing x with
  | nil => rfl
  | cons slot word ih =>
    have he : complexIndependentJet word (fun y => f y + g y) =ᶠ[𝓝 x]
        (fun y => complexIndependentJet word f y + complexIndependentJet word g y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    have hdf := ((independentJet_smooth hU hf word).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdg := ((independentJet_smooth hU hg word).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (complexIndependentJet word (fun y => f y + g y)) x _ = _
    rw [he.fderiv_eq, fderiv_fun_add hdf hdg, add_apply]
    rfl

theorem independentJet_sub {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => f y - g y) x =
      complexIndependentJet word f x - complexIndependentJet word g x := by
  induction word generalizing x with
  | nil => rfl
  | cons slot word ih =>
    have he : complexIndependentJet word (fun y => f y - g y) =ᶠ[𝓝 x]
        (fun y => complexIndependentJet word f y - complexIndependentJet word g y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    have hdf := ((independentJet_smooth hU hf word).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    have hdg := ((independentJet_smooth hU hg word).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (complexIndependentJet word (fun y => f y - g y)) x _ = _
    rw [he.fderiv_eq, fderiv_fun_sub hdf hdg, sub_apply]
    rfl

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.fderiv_listSum_apply
#print axioms Hilbert16.PacketCalculus.derivativePartitions_sublist
#print axioms Hilbert16.PacketCalculus.independentJet_mul
#print axioms Hilbert16.PacketCalculus.independentJet_add
#print axioms Hilbert16.PacketCalculus.independentJet_sub

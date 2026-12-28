import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.UnusedFree
import Hilbert16.FlagSequences.ExponentTransport
/-! # Raised monomials use only retained scales

An old exponent is extended by zero at every inserted level.
Consequently evaluation, including differentiation on independent
inputs, is unchanged by varying an inserted free coordinate when
the base slots and the retained scales are unchanged.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:138–155,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {m M k K n N d D : ℕ}

def retainedNodes (e : Fin m ↪o Fin M) : Set ℕ := range fun i => (e i).val

namespace PacketFormula

def supportedBy (S : Set ℕ) (f : PacketFormula d n m k) : Prop :=
  ∀ c ∈ f.Monomials, ∀ i : Fin m, i.val ∉ S → c i = 0

theorem extended_support (e : Fin m ↪o Fin M) (slot : Fin d → Fin D)
    (ord : Fin n → Fin N) (free : Fin k → Fin K) (f : PacketFormula d n m k) :
    (f.map slot ord free (extendScaleCoefficient e)).supportedBy (retainedNodes e) := by
  induction f with
  | base | ordinary | const => simp [map, supportedBy, Monomials]
  | monomial c =>
    intro a ha i hi
    have eq : a = extendScaleCoefficient e c := ha
    rw [eq]
    apply extendScaleCoefficient_new
    rintro ⟨u, rfl⟩
    exact hi ⟨u, rfl⟩
  | add f g hf hg | mul f g hf hg =>
    intro a ha
    exact Or.elim ha (hf a) (hg a)
  | deriv _ _ ih | freeDeriv _ _ ih => exact ih
  | analytic s G U args ih =>
    intro a ha
    simp only [map, Monomials, mem_iUnion] at ha
    obtain ⟨i, hi⟩ := ha
    exact ih i a hi

theorem supportedBy.unused {S : Set ℕ} {f : PacketFormula d n m k}
    (h : f.supportedBy S) {kept : Set (Fin k)} {U : Set (Space (n + k))} (op : IsOpen U)
    {base : Fin d → Space (n + k) → ℝ} {scale : Space (n + k) → Space m}
    (slots : ∀ i, UnusedFree kept U (base i))
    (rows : ∀ i : Fin m, i.val ∈ S → UnusedFree kept U (fun x => scale x i)) :
    UnusedFree kept U (f.eval base scale) := by
  induction f with
  | base i => exact slots i
  | ordinary i => exact fun _ _ _ _ pair => pair.ordinary i
  | const _ => exact fun _ _ _ _ _ => rfl
  | monomial c =>
    intro x hx y hy pair
    simp only [eval]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases keep : i.val ∈ S
    · exact congrArg (c i * ·) (rows i keep x hx y hy pair)
    rw [h c (by simp [Monomials]) _ keep, zero_mul, zero_mul]
  | add f g hf hg =>
    intro x hx y hy pair
    exact congrArg₂ (· + ·) (hf (fun c hc => h c (Or.inl hc)) x hx y hy pair)
      (hg (fun c hc => h c (Or.inr hc)) x hx y hy pair)
  | mul f g hf hg =>
    intro x hx y hy pair
    exact congrArg₂ (· * ·) (hf (fun c hc => h c (Or.inl hc)) x hx y hy pair)
      (hg (fun c hc => h c (Or.inr hc)) x hx y hy pair)
  | deriv i _ ih => exact (ih h).derivative op (Pi.single (Fin.castAdd k i) 1)
  | freeDeriv i _ ih => exact (ih h).derivative op (Pi.single (Fin.natAdd n i) 1)
  | analytic s G V args ih =>
    intro x hx y hy pair
    simp only [eval]
    refine congrArg Complex.re (congrArg G (funext fun i => ?_))
    exact congrArg Complex.ofReal (ih i (fun c hc => h c (by
      simp only [Monomials, mem_iUnion]
      exact ⟨i, hc⟩)) x hx y hy pair)

/-- Independence requires only the scalar names the expression reads,
not unrelated extra stores. -/
theorem supportedBy.unused_on {S : Set ℕ} {f : PacketFormula d n m k}
    (h : f.supportedBy S) {kept : Set (Fin k)} {U : Set (Space (n + k))} (op : IsOpen U)
    {base : Fin d → Space (n + k) → ℝ} {scale : Space (n + k) → Space m}
    (slots : ∀ i, f.readsSlot i.val → UnusedFree kept U (base i))
    (rows : ∀ i : Fin m, i.val ∈ S → UnusedFree kept U (fun x => scale x i)) :
    UnusedFree kept U (f.eval base scale) := by
  induction f with
  | base i => exact slots i rfl
  | ordinary i => exact fun _ _ _ _ pair => pair.ordinary i
  | const _ => exact fun _ _ _ _ _ => rfl
  | monomial c =>
    intro x hx y hy pair
    simp only [eval]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases keep : i.val ∈ S
    · exact congrArg (c i * ·) (rows i keep x hx y hy pair)
    rw [h c (by simp [Monomials]) _ keep,zero_mul,zero_mul]
  | add f g hf hg =>
    intro x hx y hy pair
    exact congrArg₂ (·+·) (hf (fun c hc => h c (Or.inl hc)) (fun i hi => slots i (Or.inl hi)) x hx y hy pair)
      (hg (fun c hc => h c (Or.inr hc)) (fun i hi => slots i (Or.inr hi)) x hx y hy pair)
  | mul f g hf hg =>
    intro x hx y hy pair
    exact congrArg₂ (·*·) (hf (fun c hc => h c (Or.inl hc)) (fun i hi => slots i (Or.inl hi)) x hx y hy pair)
      (hg (fun c hc => h c (Or.inr hc)) (fun i hi => slots i (Or.inr hi)) x hx y hy pair)
  | deriv i _ ih => exact (ih h slots).derivative op (Pi.single (Fin.castAdd k i) 1)
  | freeDeriv i _ ih => exact (ih h slots).derivative op (Pi.single (Fin.natAdd n i) 1)
  | analytic s G V args ih =>
    intro x hx y hy pair
    simp only [eval]
    refine congrArg Complex.re (congrArg G (funext fun i => ?_))
    exact congrArg Complex.ofReal (ih i (fun c hc => h c (by
      simp only [Monomials,mem_iUnion]
      exact ⟨i,hc⟩)) (fun j hj => slots j ⟨i,hj⟩) x hx y hy pair)

#print axioms supportedBy.unused_on

#print axioms extended_support
#print axioms supportedBy.unused

end PacketFormula
end Hilbert16.CleanRoom

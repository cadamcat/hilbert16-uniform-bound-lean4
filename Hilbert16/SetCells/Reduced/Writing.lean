import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.MetricSpace.ProperSpace
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.Defs
/-!
# Prepared writings

The algebraic closure properties of a class of functions on `Space n` that
the induction maintains, and the basic operations on prepared writings:
restriction, writings of functions of the first coordinates, and the
pullback of a writing along a substitution of the last coordinate whose
distance to the old center factors as a coefficient, a power of the
distance to a new center, and a positive analytic unit of new bounded
monomial arguments. Recentering is the case of the identity substitution.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

/-- Closure properties of the class of reduced functions in one dimension. -/
structure ReducedAlgebra {n : ℕ} (P : (Space n → ℝ) → Prop) : Prop where
  const : ∀ a : ℝ, P (fun _ => a)
  coord : ∀ i, P (fun x => x i)
  add : ∀ f g, P f → P g → P (fun x => f x + g x)
  mul : ∀ f g, P f → P g → P (fun x => f x * g x)
  inv : ∀ f, P f → (∀ x, f x ≠ 0) → P (fun x => (f x)⁻¹)
  rpow : ∀ f, P f → (∀ x, 0 < f x) → ∀ q : ℚ, P (fun x => f x ^ (q : ℝ))
  glue : ∀ (k : ℕ) (S : Fin k → Set (Space n)) (g : Fin k → Space n → ℝ),
    (∀ i, RSet P (S i)) → (∀ i, P (g i)) → (∀ x, ∃ i, x ∈ S i) →
      ∀ f, (∀ i, ∀ x ∈ S i, f x = g i x) → P f

namespace ReducedAlgebra

variable {n : ℕ} {P : (Space n → ℝ) → Prop}

theorem neg (hP : ReducedAlgebra P) {f : Space n → ℝ} (hf : P f) : P (fun x => -f x) := by
  have := hP.mul _ _ (hP.const (-1)) hf
  simpa only [neg_one_mul] using this

theorem sub (hP : ReducedAlgebra P) {f g : Space n → ℝ} (hf : P f) (hg : P g) :
    P (fun x => f x - g x) := by
  have := hP.add _ _ hf (hP.neg hg)
  simpa only [sub_eq_add_neg] using this

theorem congr (hP : ReducedAlgebra P) {f g : Space n → ℝ} (hf : P f) (h : ∀ x, f x = g x) :
    P g := by
  have : f = g := funext h
  rwa [← this]

end ReducedAlgebra

/-- A writing restricts to a subset. -/
def Writing.restrict {n : ℕ} {P : (Space n → ℝ) → Prop} {C D : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : Writing P C f) (hDC : D ⊆ C) : Writing P D f where
  θ := W.θ
  A := W.A
  r := W.r
  M := W.M
  c := W.c
  q := W.q
  V := W.V
  O := W.O
  hθ := W.hθ
  hA := W.hA
  hc := W.hc
  hO := W.hO
  hV := W.hV
  hVpos := W.hVpos
  hbdd := W.hbdd.subset (image_mono hDC)
  hclosure := (closure_mono (image_mono hDC)).trans W.hclosure
  hcenter := W.hcenter.imp (fun h z hz => h z (hDC hz)) id
  heq := fun z hz => W.heq z (hDC hz)

/-- A writing transfers to a function agreeing on the set. -/
def Writing.congr {n : ℕ} {P : (Space n → ℝ) → Prop} {C : Set (Space (n + 1))}
    {f g : Space (n + 1) → ℝ} (W : Writing P C f) (h : ∀ z ∈ C, f z = g z) : Writing P C g :=
  { W with heq := fun z hz => (h z hz).symm.trans (W.heq z hz) }

/-- A function of the first coordinates has a writing with no arguments. -/
def Writing.ofBase {n : ℕ} {P : (Space n → ℝ) → Prop} (hP : ReducedAlgebra P)
    (C : Set (Space (n + 1))) {g : Space n → ℝ} (hg : P g) :
    Writing P C (fun z => g (Fin.init z)) where
  θ := fun _ => 0
  A := g
  r := 0
  M := 0
  c := Fin.elim0
  q := Fin.elim0
  V := fun _ => 1
  O := univ
  hθ := hP.const 0
  hA := hg
  hc := fun j => Fin.elim0 j
  hO := isOpen_univ
  hV := fun _ _ => analyticAt_const
  hVpos := fun _ _ => one_pos
  hbdd := (Set.toFinite _).isBounded
  hclosure := subset_univ _
  hcenter := Or.inr ⟨rfl, fun j => Fin.elim0 j⟩
  heq := fun z _ => by simp

/-- A factorization of the distance to a center on a set, through new monomial
arguments and a positive analytic unit. -/
structure DistFactor {n : ℕ} (P : (Space n → ℝ) → Prop) (D : Set (Space (n + 1)))
    (d : Space (n + 1) → ℝ) (θ' : Space n → ℝ) where
  lam : Space n → ℝ
  s : ℚ
  M : ℕ
  c : Fin M → Space n → ℝ
  q : Fin M → ℚ
  E : Space M → ℝ
  O : Set (Space M)
  hlam : P lam
  hlampos : ∀ x, 0 < lam x
  hc : ∀ j, P (c j)
  hO : IsOpen O
  hE : AnalyticOnNhd ℝ E O
  hEpos : ∀ v ∈ O, 0 < E v
  hbdd : Bornology.IsBounded (monoArgs θ' c q '' D)
  hclosure : closure (monoArgs θ' c q '' D) ⊆ O
  heq : ∀ z ∈ D, d z = lam (Fin.init z) * dist₁ θ' z ^ (s : ℝ) * E (monoArgs θ' c q z)

end Hilbert16.SetCells.Reduced

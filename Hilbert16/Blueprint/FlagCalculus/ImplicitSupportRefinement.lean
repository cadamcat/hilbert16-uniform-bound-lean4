import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.ImplicitFiber
import Hilbert16.Retest.PrefixSupport
/-!
# Implicit coefficient fibers under deeper support truncations

Positive seed sums below a fixed exponent use only seeds below that
exponent. Enlarging a finite old truncation therefore preserves every
nonlinear coefficient fiber in the retained range.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {m : ℕ} {S S' : PositiveImplicitSeeds m}
  {bound g : Retest.FlagExponent m}

/-- Every seed in a nonnegative seed sum lies below that sum. Thus a
support inclusion restricted to the retained range suffices for all
semigroup elements in that range.
Source: 04-calculus.tex:1038–1048,1089–1105. -/
theorem implicitClosure_mono_below
    (seeds : ∀ a ≤ bound, a ∈ S.support → a ∈ S'.support)
    (hg : g ≤ bound) (h : g ∈ AddSubmonoid.closure S.support) :
    g ∈ AddSubmonoid.closure S'.support := by
  change g ∈ (AddSubmonoid.closure S.support : Set _) at h
  change g ∈ (AddSubmonoid.closure S'.support : Set _)
  rw [AddSubmonoid.closure_eq_image_sum] at h ⊢
  rcases h with ⟨word, hw, hsum⟩
  refine ⟨word, ?_, hsum⟩
  intro a ha
  apply seeds a _ (hw a ha)
  have hle : a ≤ word.sum :=
    List.single_le_sum (fun v hv => (S.positive v (hw v hv)).le) a ha
  exact (hsum ▸ hle).trans hg

/-- The strictly positive seed semigroup has the same restricted
inclusion, with its zero exclusion retained exactly. -/
theorem implicitPositiveClosure_mono_below
    (seeds : ∀ a ≤ bound, a ∈ S.support → a ∈ S'.support)
    (hg : g ≤ bound) (h : g ∈ implicitPositiveClosure S) :
    g ∈ implicitPositiveClosure S' :=
  ⟨implicitClosure_mono_below seeds hg h.1, h.2⟩

/-- Agreement of the actual seeds in the retained range determines all
possible correction exponents in that range. -/
theorem implicitPositiveClosure_congr_below
    (seeds : ∀ a ≤ bound, a ∈ S.support ↔ a ∈ S'.support) (hg : g ≤ bound) :
    g ∈ implicitPositiveClosure S ↔ g ∈ implicitPositiveClosure S' :=
  ⟨implicitPositiveClosure_mono_below (fun a h => (seeds a h).mp) hg,
    implicitPositiveClosure_mono_below (fun a h => (seeds a h).mpr) hg⟩

/-- A nonlinear implicit fiber in the retained range uses no seed or
correction letter beyond that range. No global support inclusion is
required, and neither zero-seed exception is changed. -/
theorem positiveImplicitFiber_mono_below
    (seeds : ∀ a ≤ bound, a ∈ S.support → a ∈ S'.support) (hg : g ≤ bound) :
    positiveImplicitFiber S g ⊆ positiveImplicitFiber S' g := by
  intro p hp
  have hsum : 0 ≤ p.2.sum := List.sum_nonneg
    (fun a ha => ((implicitSeedGeometry S).positive a (hp.1.2.1 a ha)).le)
  have hseed : p.1 ≤ bound := by
    calc
      p.1 ≤ p.1 + p.2.sum := le_add_of_nonneg_right hsum
      _ = g := hp.1.2.2
      _ ≤ bound := hg
  refine ⟨⟨?_, ?_, hp.1.2.2⟩, hp.2⟩
  · rcases hp.1.1 with hz | hs
    · exact Or.inl hz
    · exact Or.inr (seeds p.1 hseed hs)
  · intro a ha
    have hlt := Retest.implicitCoefficientFiber_letter_lt S.positive hp ha
    exact implicitPositiveClosure_mono_below seeds (hlt.le.trans hg) (hp.1.2.1 a ha)

/-- Complete nonlinear coefficient fibers agree even when the two raw
truncations have different supports above the retained bound.
Source: 04-calculus.tex:1038–1048,1089–1105. -/
theorem positiveImplicitFiber_congr_below
    (seeds : ∀ a ≤ bound, a ∈ S.support ↔ a ∈ S'.support) (hg : g ≤ bound) :
    positiveImplicitFiber S g = positiveImplicitFiber S' g :=
  Set.Subset.antisymm
    (positiveImplicitFiber_mono_below (fun a h => (seeds a h).mp) hg)
    (positiveImplicitFiber_mono_below (fun a h => (seeds a h).mpr) hg)

/-- Every retained coefficient reads the same finite dependency set
after a deeper seed truncation. -/
theorem implicitPredecessors_congr_below
    (seeds : ∀ a ≤ bound, a ∈ S.support ↔ a ∈ S'.support) (hg : g ≤ bound) :
    Retest.implicitPredecessors S.support g = Retest.implicitPredecessors S'.support g := by
  have hf := positiveImplicitFiber_congr_below seeds hg
  change Retest.implicitCoefficientFiber S.support g =
    Retest.implicitCoefficientFiber S'.support g at hf
  simp only [Retest.implicitPredecessors, hf]

#print axioms implicitClosure_mono_below
#print axioms implicitPositiveClosure_mono_below
#print axioms implicitPositiveClosure_congr_below
#print axioms positiveImplicitFiber_mono_below
#print axioms positiveImplicitFiber_congr_below
#print axioms implicitPredecessors_congr_below

end Hilbert16.Blueprint

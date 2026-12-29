import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
/-!
# Finite owning Taylor fibers for original raw supports

An original raw child may have negative exponent. Each output coefficient
still uses finitely many original children and ordered positive implicit
increments, with a finite common depth chosen from those actual uses.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set
open scoped Pointwise

universe u

variable {m n : ℕ} {b : Space n} (T : PacketTree m n b)
  (S : PositiveImplicitSeeds 1) (sign : Bool) (band : Fin m) (oldPrefix : Space band.val)

/-- The entire original raw child support, including negative exponents. -/
def rawOwningSupport : Set (Retest.FlagExponent 1) :=
  owningExponent '' T.children sign band oldPrefix

theorem rawOwningSupport_left_finite :
    Retest.PrefixLeftFinite (rawOwningSupport T sign band oldPrefix) := by
  refine ⟨?_, fun _ => True.intro⟩
  intro M
  apply (T.children_left_finite sign band oldPrefix M).subset
  rintro a ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, hM⟩
  exact ⟨hv, hM⟩

theorem rawOwningSupport_mem (g : Retest.FlagExponent 1) :
    g ∈ rawOwningSupport T sign band oldPrefix ↔ (ofLex g).1 ∈ T.children sign band oldPrefix := by
  constructor
  · rintro ⟨a, ha, he⟩
    have h : a = (ofLex g).1 := congrArg (fun z : Retest.FlagExponent 1 => (ofLex z).1) he
    exact h ▸ ha
  · intro ha
    exact ⟨_, ha, owningExponent_head g⟩

/-- All actual exponent collisions for one owning-prefix coefficient.
Source: 04-calculus.tex:245–277,1068–1073. -/
def rawOwningTaylorFiber (g : ℝ) : Finset (Retest.FlagExponent 1 × List (Retest.FlagExponent 1)) :=
  (Retest.finite_taylorCoefficientFiber (rawOwningSupport_left_finite T sign band oldPrefix)
    (implicitSeedGeometry S).prefixLeftFinite (implicitSeedGeometry S).positive
    (owningExponent g)).toFinset

theorem mem_rawOwningTaylorFiber (g : ℝ) (p : Retest.FlagExponent 1 × List (Retest.FlagExponent 1)) :
    p ∈ rawOwningTaylorFiber T S sign band oldPrefix g ↔
      (ofLex p.1).1 ∈ T.children sign band oldPrefix ∧
        (∀ a ∈ p.2, a ∈ implicitPositiveClosure S) ∧ p.1 + p.2.sum = owningExponent g := by
  simp only [rawOwningTaylorFiber, Set.Finite.mem_toFinset, Retest.taylorCoefficientFiber,
    Set.mem_ofPred_eq, rawOwningSupport_mem]

end Hilbert16.Blueprint

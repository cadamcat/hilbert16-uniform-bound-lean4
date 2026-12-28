import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.PrefixSupport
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

/-- The fiber itself selects the finite old raw and increment depths;
negative raw exponents impose no unjustified output-budget bound. -/
def rawOwningTaylorUses (g : ℝ) : Finset ℝ :=
  (rawOwningTaylorFiber T S sign band oldPrefix g).biUnion
    (fun p => insert (ofLex p.1).1 (p.2.toFinset.image (fun a => (ofLex a).1)))

theorem rawOwningTaylorUses_raw (g : ℝ) {p : Retest.FlagExponent 1 × List (Retest.FlagExponent 1)}
    (hp : p ∈ rawOwningTaylorFiber T S sign band oldPrefix g) :
    (ofLex p.1).1 ∈ rawOwningTaylorUses T S sign band oldPrefix g := by
  classical
  exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_insert_self _ _⟩

theorem rawOwningTaylorUses_increment (g : ℝ)
    {p : Retest.FlagExponent 1 × List (Retest.FlagExponent 1)}
    (hp : p ∈ rawOwningTaylorFiber T S sign band oldPrefix g)
    {a : Retest.FlagExponent 1} (ha : a ∈ p.2) :
    (ofLex a).1 ∈ rawOwningTaylorUses T S sign band oldPrefix g := by
  classical
  exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr ha, rfl⟩)⟩

/-- A genuine finite coefficient calculation chooses enough old depth
and derivative order before its numerical representatives are selected.
Source: 04-calculus.tex:1068–1073,1089–1105. -/
theorem rawOwningTaylorFiniteDepth (g : ℝ) :
    ∃ (depth : ℝ) (order : ℕ), 0 < depth ∧ ∀ p ∈ rawOwningTaylorFiber T S sign band oldPrefix g,
      (ofLex p.1).1 < depth ∧ (∀ a ∈ p.2, (ofLex a).1 < depth) ∧ p.2.length ≤ order := by
  classical
  obtain ⟨M, hM⟩ := (rawOwningTaylorUses T S sign band oldPrefix g).finite_toSet.bddAbove
  refine ⟨max M 0 + 1, (rawOwningTaylorFiber T S sign band oldPrefix g).sup (fun p => p.2.length),
    by positivity, ?_⟩
  intro p hp
  refine ⟨?_, ?_, Finset.le_sup (f := fun p => p.2.length) hp⟩
  · exact lt_of_le_of_lt (hM (rawOwningTaylorUses_raw T S sign band oldPrefix g hp))
      (by linarith [le_max_left M 0])
  · intro a ha
    exact lt_of_le_of_lt (hM (rawOwningTaylorUses_increment T S sign band oldPrefix g hp ha))
      (by linarith [le_max_left M 0])

/-- A numerical weight on the actual finite raw Taylor fiber. -/
def rawOwningTaylorCoefficient {R : Type u} [AddCommMonoid R]
    (weight : Retest.FlagExponent 1 × List (Retest.FlagExponent 1) → R) (g : ℝ) : R :=
  Retest.extractTaylorCoefficient (rawOwningSupport_left_finite T sign band oldPrefix)
    (implicitSeedGeometry S).prefixLeftFinite (implicitSeedGeometry S).positive weight (owningExponent g)

theorem rawOwningTaylorCoefficient_sum {R : Type u} [AddCommMonoid R]
    (weight : Retest.FlagExponent 1 × List (Retest.FlagExponent 1) → R) (g : ℝ) :
    rawOwningTaylorCoefficient T S sign band oldPrefix weight g =
      ∑ p ∈ rawOwningTaylorFiber T S sign band oldPrefix g, weight p := rfl

/-- The extracted coefficients retain full successive-prefix support
control even though the original raw support may contain negative terms. -/
theorem rawOwningTaylorCoefficient_left_finite {R : Type u} [AddCommMonoid R]
    (weight : Retest.FlagExponent 1 × List (Retest.FlagExponent 1) → R) :
    Retest.PrefixLeftFinite
      (Function.support (fun g : Retest.FlagExponent 1 =>
        rawOwningTaylorCoefficient T S sign band oldPrefix weight (ofLex g).1)) := by
  simpa only [rawOwningTaylorCoefficient, owningExponent_head] using
    Retest.prefixLeftFinite_extractTaylorCoefficient (rawOwningSupport_left_finite T sign band oldPrefix)
      (implicitSeedGeometry S).prefixLeftFinite (implicitSeedGeometry S).positive weight

/-- Original left-finite child supports and the full implicit seed
support discharge the finite Taylor input directly. -/
theorem rawOwningTaylorCoefficient_support {R : Type u} [AddCommMonoid R]
    (weight : Retest.FlagExponent 1 × List (Retest.FlagExponent 1) → R) :
    Function.support (fun g : Retest.FlagExponent 1 =>
      rawOwningTaylorCoefficient T S sign band oldPrefix weight (ofLex g).1) ⊆
        rawOwningSupport T sign band oldPrefix +
          (AddSubmonoid.closure (implicitPositiveClosure S) : Set (Retest.FlagExponent 1)) := by
  simpa only [rawOwningTaylorCoefficient, owningExponent_head] using
    Retest.support_extractTaylorCoefficient_subset (rawOwningSupport_left_finite T sign band oldPrefix)
      (implicitSeedGeometry S).prefixLeftFinite (implicitSeedGeometry S).positive weight

#print axioms rawOwningSupport_left_finite
#print axioms rawOwningSupport_mem
#print axioms rawOwningTaylorFiber
#print axioms mem_rawOwningTaylorFiber
#print axioms rawOwningTaylorUses_raw
#print axioms rawOwningTaylorUses_increment
#print axioms rawOwningTaylorFiniteDepth
#print axioms rawOwningTaylorCoefficient
#print axioms rawOwningTaylorCoefficient_left_finite
#print axioms rawOwningTaylorCoefficient_support

end Hilbert16.Blueprint

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.ArrayTransportAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.OrdinaryGerm
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Normalized multivariable Taylor extraction

Strict-positive coordinate increments supply their actual finite union of
supports. For each increment word, the Taylor jet sums over all coordinate
assignments, with the real reciprocal factorial and the corresponding
increment coefficient product. The empty word evaluates the ordinary
pullback once. Local finiteness packages the result as a coefficient array.
-/

noncomputable section

open scoped BigOperators Topology Pointwise

namespace Hilbert16.Retest

universe u

variable {Context : Type u} {c d : OrdinaryChart Context} {n : ℕ}

namespace ChartGerm

/-- Actual analytic constant germs, with their scalar ring operations. -/
def constantHom (c : OrdinaryChart Context) : ℝ →+* ChartGerm c where
  toFun r := ofFun (fun _ => r) analyticAt_const
  map_zero' := by apply germHom_injective c; rfl
  map_one' := by apply germHom_injective c; rfl
  map_add' _ _ := by apply germHom_injective c; rfl
  map_mul' _ _ := by apply germHom_injective c; rfl

/-- The reciprocal factorial is taken in the real field before forming
the constant germ. -/
def taylorNormalization (c : OrdinaryChart Context) (k : ℕ) : ChartGerm c :=
  constantHom c ((k.factorial : ℝ)⁻¹)

@[simp]
theorem taylorNormalization_zero : taylorNormalization c 0 = 1 := by
  simp [taylorNormalization]

end ChartGerm

/-- One strict-positive increment array for each old independent ordinary
coordinate, with coefficient germs in the new chart. -/
structure PositiveChartIncrements (n : ℕ) (c d : OrdinaryChart Context) where
  value : Fin d.dimension → CoefficientArray n (ChartGerm c)
  positive : ∀ i g, (value i).coeff g ≠ 0 → 0 < g

namespace PositiveChartIncrements

/-- The increment alphabet is the actual finite union of slot supports. -/
def support (Δ : PositiveChartIncrements n c d) : Set (FlagExponent n) :=
  ⋃ i, Function.support (Δ.value i).coeff

/-- The combined increment support satisfies every prefix condition. -/
theorem prefixLeftFinite (Δ : PositiveChartIncrements n c d) : PrefixLeftFinite Δ.support := by
  simpa [support] using
    (PrefixLeftFinite.biUnion (Set.finite_univ : (Set.univ : Set (Fin d.dimension)).Finite)
      (fun i _ => (Δ.value i).prefixLeftFinite))

/-- No zero or negative exponent is admitted to the increment alphabet. -/
theorem support_positive (Δ : PositiveChartIncrements n c d) : ∀ g ∈ Δ.support, 0 < g := by
  intro g hg
  rcases Set.mem_iUnion.mp hg with ⟨i, hi⟩
  exact Δ.positive i g hi

instance : Zero (PositiveChartIncrements n c d) where
  zero :=
    { value := fun _ => 0
      positive := by intro i g hg; exact False.elim (hg rfl) }

@[simp]
theorem support_zero : (0 : PositiveChartIncrements n c d).support = ∅ := by
  ext g
  constructor
  · intro hg
    rcases Set.mem_iUnion.mp hg with ⟨i, hi⟩
    exact hi rfl
  · exact False.elim

/-- A coordinate-assigned Taylor weight includes its factorial exactly
once and one increment coefficient at every word position. -/
def slotWeight (Δ : PositiveChartIncrements n c d) (word : List (FlagExponent n))
    (assignment : Fin word.length → Fin d.dimension) : ChartGerm c :=
  ChartGerm.taylorNormalization c word.length *
    ∏ i, (Δ.value (assignment i)).coeff (word.get i)

@[simp]
theorem slotWeight_nil (Δ : PositiveChartIncrements n c d)
    (assignment : Fin 0 → Fin d.dimension) : Δ.slotWeight [] assignment = 1 := by
  simp [slotWeight]

end PositiveChartIncrements

namespace OrdinaryChartMap

/-- The normalized Taylor jet for an exponent word is the finite sum of
the actual weighted ambient derivatives over all coordinate assignments. -/
def taylorJet (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements n c d)
    (word : List (FlagExponent n)) : ChartGerm d →+ ChartGerm c where
  toFun f := ∑ assignment : Fin word.length → Fin d.dimension,
    φ.weightedJet (List.ofFn assignment) (Δ.slotWeight word assignment) f
  map_zero' := by simp
  map_add' f g := by simp only [map_add, Finset.sum_add_distrib]

/-- There is one empty assignment, so the constant Taylor contribution is
the ordinary chart pullback, without repetitions of a zero increment. -/
@[simp]
theorem taylorJet_nil (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements n c d) :
    φ.taylorJet Δ [] = φ.pullback.toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro f
  simp [taylorJet, weightedJet, ChartGerm.iteratedJet]

/-- Normalized Taylor extraction with actual increment supports. The
support proof and additivity come from the finite collision construction. -/
def taylorTransportHom (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements n c d) :
    CoefficientArray n (ChartGerm d) →+ CoefficientArray n (ChartGerm c) :=
  CoefficientArray.transportHom Δ.prefixLeftFinite Δ.support_positive
    (fun p => φ.taylorJet Δ p.2)

/-- Every coefficient is the actual finite exponent-collision sum of the
normalized finite slot-assignment sum. -/
theorem taylorTransportHom_coeff (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (a : CoefficientArray n (ChartGerm d))
    (g : FlagExponent n) :
    (φ.taylorTransportHom Δ a).coeff g =
      extractTaylorCoefficient a.prefixLeftFinite Δ.prefixLeftFinite Δ.support_positive
        (fun p => ∑ assignment : Fin p.2.length → Fin d.dimension,
          Δ.slotWeight p.2 assignment *
            φ.pullback (ChartGerm.iteratedJet (List.ofFn assignment) (a.coeff p.1))) g := rfl

/-- The normalized extraction retains the full successive-prefix support
bound, even for a raw array with negative exponents. -/
theorem support_taylorTransportHom_subset (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (a : CoefficientArray n (ChartGerm d)) :
    Function.support (φ.taylorTransportHom Δ a).coeff ⊆
      Function.support a.coeff + (AddSubmonoid.closure Δ.support : Set (FlagExponent n)) :=
  a.support_transport_subset Δ.prefixLeftFinite Δ.support_positive (fun p => φ.taylorJet Δ p.2)

/-- An already zero source array remains zero under this normalized
coefficient extraction. -/
@[simp]
theorem taylorTransportHom_zero (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements n c d) :
    φ.taylorTransportHom Δ 0 = 0 := map_zero _

/-- With zero increments, the only possible coefficient fiber element is
the raw output exponent and the empty word. -/
private theorem zero_increment_fiber {A : Set (FlagExponent n)} {g : FlagExponent n}
    {p : FlagExponent n × List (FlagExponent n)}
    (hp : p ∈ taylorCoefficientFiber A (0 : PositiveChartIncrements n c d).support g) :
    p = (g, []) := by
  rcases p with ⟨raw, word⟩
  have hword : word = [] := by
    cases word with
    | nil => rfl
    | cons b tail =>
      have hb := hp.2.1 b List.mem_cons_self
      rw [PositiveChartIncrements.support_zero] at hb
      exact False.elim hb
  subst word
  have hraw : raw = g := by simpa using hp.2.2
  subst raw
  rfl

/-- Zero increments reduce the full extraction to the ordinary pullback
of each source coefficient, including omitted zero coefficients. -/
theorem taylorTransportHom_zero_increments_coeff (φ : OrdinaryChartMap c d)
    (a : CoefficientArray n (ChartGerm d)) (g : FlagExponent n) :
    (φ.taylorTransportHom 0 a).coeff g = φ.pullback (a.coeff g) := by
  classical
  let Δ : PositiveChartIncrements n c d := 0
  change extractTaylorCoefficient a.prefixLeftFinite Δ.prefixLeftFinite Δ.support_positive
    (fun p => φ.taylorJet Δ p.2 (a.coeff p.1)) g = _
  unfold extractTaylorCoefficient
  calc
    _ = φ.taylorJet Δ [] (a.coeff g) := by
      apply Finset.sum_eq_single (g, [])
      · intro p hp hne
        have hfiber : p ∈ taylorCoefficientFiber (Function.support a.coeff) Δ.support g := by
          simpa using hp
        exact False.elim (hne (zero_increment_fiber hfiber))
      · intro hnot
        have hzero : a.coeff g = 0 := by
          by_contra hne
          apply hnot
          have hfiber : (g, []) ∈
              taylorCoefficientFiber (Function.support a.coeff) Δ.support g :=
            ⟨hne, by simp, by simp⟩
          simpa using hfiber
        simp only [hzero, map_zero]
    _ = φ.pullback (a.coeff g) := by rw [taylorJet_nil]; rfl

end OrdinaryChartMap

#print axioms ChartGerm.constantHom
#print axioms ChartGerm.taylorNormalization
#print axioms PositiveChartIncrements.prefixLeftFinite
#print axioms PositiveChartIncrements.support_positive
#print axioms OrdinaryChartMap.taylorJet
#print axioms OrdinaryChartMap.taylorJet_nil
#print axioms OrdinaryChartMap.taylorTransportHom
#print axioms OrdinaryChartMap.taylorTransportHom_coeff
#print axioms OrdinaryChartMap.support_taylorTransportHom_subset
#print axioms OrdinaryChartMap.taylorTransportHom_zero
#print axioms OrdinaryChartMap.taylorTransportHom_zero_increments_coeff

end Hilbert16.Retest

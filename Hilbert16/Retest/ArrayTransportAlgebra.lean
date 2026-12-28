import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Compatible support bounds and additive array extraction

Enlarging the raw support adds only zero contributions when the source
coefficients vanish outside the old bound. Comparing with a common bound
therefore proves additivity even when extraction uses the actual support
of each individual source array. The resulting additive map specializes to
weighted ambient germ jets with the chart labels retained.
-/

noncomputable section

namespace Hilbert16.Retest

universe u v w

variable {n : ℕ} {R : Type u} {S : Type v}

section AdditiveCoefficients

variable [AddCommMonoid R] [AddCommMonoid S]

/-- Enlarging a raw support bound leaves extraction unchanged if the
source coefficients vanish outside the old bound. -/
theorem coefficientTransport_enlarge_raw {A A' B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hA' : PrefixLeftFinite A')
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent n × List (FlagExponent n) → R →+ S)
    (a : FlagExponent n → R) (hAA' : A ⊆ A') (ha : Function.support a ⊆ A) :
    coefficientTransport hA hB hpos jet a = coefficientTransport hA' hB hpos jet a := by
  classical
  funext g
  change extractTaylorCoefficient hA hB hpos (fun p => jet p (a p.1)) g =
    extractTaylorCoefficient hA' hB hpos (fun p => jet p (a p.1)) g
  unfold extractTaylorCoefficient
  apply Finset.sum_subset
  · intro p hp
    have hfiber : p ∈ taylorCoefficientFiber A B g := by simpa using hp
    have hfiber' : p ∈ taylorCoefficientFiber A' B g := ⟨hAA' hfiber.1, hfiber.2⟩
    simpa using hfiber'
  · intro p hp hnot
    have hfiber' : p ∈ taylorCoefficientFiber A' B g := by simpa using hp
    have hout : p.1 ∉ A := by
      intro hraw
      have hfiber : p ∈ taylorCoefficientFiber A B g := ⟨hraw, hfiber'.2⟩
      exact hnot (by simpa using hfiber)
    have hzero : a p.1 = 0 := by
      by_contra hne
      exact hout (ha hne)
    simp only [hzero, map_zero]

/-- Any two prefix-left-finite raw bounds enclosing the same source
support give the same coefficients, with the increment data held fixed. -/
theorem coefficientTransport_raw_independent {A A' B : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hA' : PrefixLeftFinite A')
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent n × List (FlagExponent n) → R →+ S)
    (a : FlagExponent n → R) (ha : Function.support a ⊆ A)
    (ha' : Function.support a ⊆ A') :
    coefficientTransport hA hB hpos jet a = coefficientTransport hA' hB hpos jet a :=
  (coefficientTransport_enlarge_raw hA (hA.union hA') hB hpos jet a
    Set.subset_union_left ha).trans
    (coefficientTransport_enlarge_raw hA' (hA.union hA') hB hpos jet a
      Set.subset_union_right ha').symm

namespace CoefficientArray

/-- The array-valued extraction can be computed using any enclosing raw
support, even though its definition uses the actual nonzero support. -/
theorem transport_coeff_of_support_subset (a : CoefficientArray n R)
    {A B : Set (FlagExponent n)} (hA : PrefixLeftFinite A)
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent n × List (FlagExponent n) → R →+ S)
    (ha : Function.support a.coeff ⊆ A) :
    (a.transport hB hpos jet).coeff = coefficientTransport hA hB hpos jet a.coeff :=
  coefficientTransport_raw_independent a.prefixLeftFinite hA hB hpos jet a.coeff
    Set.Subset.rfl ha

end CoefficientArray

end AdditiveCoefficients

namespace CoefficientArray

variable [Ring R] [Ring S]

/-- Extraction of the zero array is the zero array. -/
@[simp]
theorem transport_zero {B : Set (FlagExponent n)}
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent n × List (FlagExponent n) → R →+ S) :
    (0 : CoefficientArray n R).transport hB hpos jet = 0 := by
  apply ext
  simpa only [coeff_zero] using
    transport_coeff_eq_zero (0 : CoefficientArray n R) hB hpos jet coeff_zero

/-- Source arrays with different actual supports satisfy the additive
extraction law, by comparison at their common raw support union. -/
theorem transport_add (a b : CoefficientArray n R)
    {B : Set (FlagExponent n)} (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent n × List (FlagExponent n) → R →+ S) :
    (a + b).transport hB hpos jet = a.transport hB hpos jet + b.transport hB hpos jet := by
  let A := Function.support a.coeff ∪ Function.support b.coeff
  have hA : PrefixLeftFinite A := a.prefixLeftFinite.union b.prefixLeftFinite
  have ha : Function.support a.coeff ⊆ A := Set.subset_union_left
  have hb : Function.support b.coeff ⊆ A := Set.subset_union_right
  have hab : Function.support (a + b).coeff ⊆ A := by
    rw [coeff_add]
    exact Function.support_add a.coeff b.coeff
  apply ext
  rw [coeff_add]
  calc
    ((a + b).transport hB hpos jet).coeff =
        coefficientTransport hA hB hpos jet (a + b).coeff :=
      transport_coeff_of_support_subset (a + b) hA hB hpos jet hab
    _ = coefficientTransport hA hB hpos jet a.coeff +
        coefficientTransport hA hB hpos jet b.coeff := by rw [coeff_add, map_add]
    _ = (a.transport hB hpos jet).coeff + (b.transport hB hpos jet).coeff := by
      rw [transport_coeff_of_support_subset a hA hB hpos jet ha,
        transport_coeff_of_support_subset b hA hB hpos jet hb]

/-- The actual support-based array extraction is an additive map. -/
def transportHom {B : Set (FlagExponent n)}
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (jet : FlagExponent n × List (FlagExponent n) → R →+ S) :
    CoefficientArray n R →+ CoefficientArray n S where
  toFun a := a.transport hB hpos jet
  map_zero' := transport_zero hB hpos jet
  map_add' a b := transport_add a b hB hpos jet

end CoefficientArray

namespace CoefficientArray

variable {Context : Type w} {c d : OrdinaryChart Context}

/-- The same additive array map specialized to actual weighted ambient
germ jets, followed by analytic chart pullback. -/
def jetTransportHom {B : Set (FlagExponent n)}
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (φ : OrdinaryChartMap c d)
    (word : FlagExponent n × List (FlagExponent n) → List (Fin d.dimension))
    (weight : FlagExponent n × List (FlagExponent n) → ChartGerm c) :
    CoefficientArray n (ChartGerm d) →+ CoefficientArray n (ChartGerm c) :=
  transportHom hB hpos (fun p => φ.weightedJet (word p) (weight p))

/-- Bundling preserves the previously constructed extraction function. -/
@[simp]
theorem jetTransportHom_apply {B : Set (FlagExponent n)}
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (φ : OrdinaryChartMap c d)
    (word : FlagExponent n × List (FlagExponent n) → List (Fin d.dimension))
    (weight : FlagExponent n × List (FlagExponent n) → ChartGerm c)
    (a : CoefficientArray n (ChartGerm d)) :
    jetTransportHom hB hpos φ word weight a = a.jetTransport hB hpos φ word weight := rfl

/-- Zero coefficient germs remain the zero array under actual germ-jet
extraction, with the full support invariant retained. -/
@[simp]
theorem jetTransport_zero {B : Set (FlagExponent n)}
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (φ : OrdinaryChartMap c d)
    (word : FlagExponent n × List (FlagExponent n) → List (Fin d.dimension))
    (weight : FlagExponent n × List (FlagExponent n) → ChartGerm c) :
    (0 : CoefficientArray n (ChartGerm d)).jetTransport hB hpos φ word weight = 0 :=
  (jetTransportHom hB hpos φ word weight).map_zero

end CoefficientArray

#print axioms coefficientTransport_enlarge_raw
#print axioms coefficientTransport_raw_independent
#print axioms CoefficientArray.transport_coeff_of_support_subset
#print axioms CoefficientArray.transport_zero
#print axioms CoefficientArray.transport_add
#print axioms CoefficientArray.transportHom
#print axioms CoefficientArray.jetTransportHom
#print axioms CoefficientArray.jetTransport_zero

end Hilbert16.Retest

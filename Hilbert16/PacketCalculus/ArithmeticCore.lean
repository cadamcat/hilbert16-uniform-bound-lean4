import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagCalculus.AmbientSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RequirementFlatten
import Hilbert16.Blueprint.RequirementMaps
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.PacketCalculus.Pending.SourceCoverageDomain
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductCoefficients
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Finite polynomial calculus for actual packets

Mathematical content: finite raw arithmetic on actual packet functions
(see `04-calculus.tex:245–313`). Formal Hahn convolution follows the
coefficient ring homomorphisms; actual packets reuse their input geometry
with cofinal restrictions.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint
open Hilbert16.Retest
open Set Filter
open scoped Topology BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

-- Constant formal array: single germ at exponent zero, finite support.
-- Coefficients reuse `HahnSeries.single` directly (no `if` instance issues).
def constFormalArray (z : ℂ) :
    CoefficientArray m (ComplexOrdinaryGerm b) where
  coeff := (HahnSeries.single 0
    (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const : ComplexOrdinaryGerm b)).coeff
  prefixLeftFinite := by
    have hsub : Function.support ((HahnSeries.single 0
        (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const :
          ComplexOrdinaryGerm b)).coeff) ⊆
        ({0} : Set (FlagExponent m)) :=
      HahnSeries.support_single_subset
    exact PrefixLeftFinite.of_finite
      (Set.Finite.subset (Set.finite_singleton 0) hsub)

-- Formal array of a raw polynomial by recursion (ring operations handle all
-- support finiteness internally; no manual prefix arguments).
def polyFormalArray {s : ℕ}
    (As : Fin s → CoefficientArray m (ComplexOrdinaryGerm b))
    : PacketPolynomial s → CoefficientArray m (ComplexOrdinaryGerm b)
  | .constant z => constFormalArray z
  | .input i => As i
  | .add f g => polyFormalArray As f + polyFormalArray As g
  | .mul f g => polyFormalArray As f * polyFormalArray As g

-- The constructed array realizes exactly the stated formal series.
theorem polyFormalArray_series {s : ℕ}
    (As : Fin s → CoefficientArray m (ComplexOrdinaryGerm b))
    (p : PacketPolynomial s) :
    (polyFormalArray As p).toHahnSeries = PacketPolynomial.series As p := by
  induction p with
  | constant z =>
    simp only [polyFormalArray, PacketPolynomial.series]
    apply HahnSeries.coeff_injective
    funext e
    rfl
  | input i => rfl
  | add f g ihf ihg =>
    simp only [polyFormalArray, PacketPolynomial.series,
      CoefficientArray.toHahnSeries_add, ihf, ihg]
  | mul f g ihf ihg =>
    simp only [polyFormalArray, PacketPolynomial.series,
      CoefficientArray.toHahnSeries_mul, ihf, ihg]

-- Constant children: singletons at zero cover single-germ supports.
def constTreeChildren : Bool → (j : Fin m) → Space j.val → Set ℝ :=
  fun _ _ _ => ({0} : Set ℝ)

theorem constTreeChildren_finite (sign : Bool) (j : Fin m) (α : Space j.val)
    (M : ℝ) : ((constTreeChildren (m := m) sign j α) ∩ Set.Iic M).Finite :=
  Set.Finite.subset (Set.finite_singleton 0) Set.inter_subset_left

-- Nonzero coordinates give nonzero exponents (injectivity plus zero mapping).
theorem exponentOfCoordinates_ne_zero {ν : Space m} (j : Fin m)
    (hj : ν j ≠ 0) : exponentOfCoordinates m ν ≠ 0 := by
  have hν0 : ν ≠ 0 := by
    intro hcon
    exact hj (by rw [hcon]; rfl)
  have hinj : Function.Injective (exponentOfCoordinates m) :=
    Function.LeftInverse.injective (exponentCoordinates_ofCoordinates m)
  have hzero : exponentOfCoordinates m (0 : Space m) = 0 :=
    exponentOfCoordinates_zero m
  exact fun hcon => hν0 (hinj (by rw [hcon, hzero]))

-- Constant arrays vanish outside zero-singleton children.
theorem constAbsentLeaf (z : ℂ) (sign : Bool) (ν : Space m) (j : Fin m) :
    ν j ∉ constTreeChildren (m := m) sign j (PacketLabel.takePrefix ν j) →
    (constFormalArray (m := m) (b := b) z).coeff
      (exponentOfCoordinates m ν) = 0 := by
  intro hout
  have hj : ν j ≠ 0 := by
    simpa [constTreeChildren, Set.mem_singleton_iff] using hout
  have hexp : exponentOfCoordinates m ν ≠ 0 :=
    exponentOfCoordinates_ne_zero j hj
  have hsub : Function.support ((constFormalArray (m := m) (b := b) z).coeff) ⊆
      ({0} : Set (FlagExponent m)) := by
    have hs : Function.support ((HahnSeries.single 0
        (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const :
          ComplexOrdinaryGerm b)).coeff) ⊆ ({0} : Set (FlagExponent m)) :=
      HahnSeries.support_single_subset
    exact hs
  by_contra hne
  exact hexp (Set.mem_singleton_iff.mp
    (hsub (Function.mem_support.mpr hne)))

-- Union children cover sums: finite unions preserve left finiteness, and a
-- sum vanishes wherever both summands vanish.
def unionTreeChildren (c1 c2 : Bool → (j : Fin m) → Space j.val → Set ℝ) :
    Bool → (j : Fin m) → Space j.val → Set ℝ :=
  fun sign j α => c1 sign j α ∪ c2 sign j α

theorem unionTreeChildren_finite (c1 c2 : Bool → (j : Fin m) → Space j.val → Set ℝ)
    (h1 : ∀ sign j (α : Space j.val) (M : ℝ),
      ((c1 sign j α) ∩ Set.Iic M).Finite)
    (h2 : ∀ sign j (α : Space j.val) (M : ℝ),
      ((c2 sign j α) ∩ Set.Iic M).Finite)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    (((unionTreeChildren (m := m) c1 c2) sign j α) ∩ Set.Iic M).Finite := by
  simp only [unionTreeChildren, Set.union_inter_distrib_right]
  exact Set.Finite.union (h1 sign j α M) (h2 sign j α M)

-- Sums vanish outside unions (both summands vanish there).
theorem addAbsentLeaf
    (A B : CoefficientArray m (ComplexOrdinaryGerm b))
    (c1 c2 : Bool → (j : Fin m) → Space j.val → Set ℝ)
    (sign : Bool)
    (h1 : ∀ (ν : Space m) (j : Fin m),
      ν j ∉ c1 sign j (PacketLabel.takePrefix ν j) →
      A.coeff (exponentOfCoordinates m ν) = 0)
    (h2 : ∀ (ν : Space m) (j : Fin m),
      ν j ∉ c2 sign j (PacketLabel.takePrefix ν j) →
      B.coeff (exponentOfCoordinates m ν) = 0)
    (ν : Space m) (j : Fin m)
    (hout : ν j ∉ (unionTreeChildren (m := m) c1 c2) sign j
      (PacketLabel.takePrefix ν j)) :
    (A + B).coeff (exponentOfCoordinates m ν) = 0 := by
  simp only [unionTreeChildren, Set.mem_union] at hout
  push_neg at hout
  obtain ⟨hout1, hout2⟩ := hout
  simp only [CoefficientArray.coeff_add, Pi.add_apply, h1 ν j hout1,
    h2 ν j hout2, add_zero]

-- Constant packet tree (zero-singleton children cover the single germ).
def constPacketTree (z : ℂ) : PacketTree m n b where
  children := constTreeChildren
  children_left_finite := fun sign j α M =>
    constTreeChildren_finite sign j α M
  array := fun _ => constFormalArray z
  absent_leaf := fun sign ν j hout =>
    constAbsentLeaf z sign ν j hout

-- Sum of packet trees (union children cover sums).
def addPacketTrees (T1 T2 : PacketTree m n b) : PacketTree m n b where
  children := unionTreeChildren T1.children T2.children
  children_left_finite := fun sign j α M =>
    unionTreeChildren_finite _ _ T1.children_left_finite
      T2.children_left_finite sign j α M
  array := fun sign => (T1.array sign) + (T2.array sign)
  absent_leaf := fun sign ν j hout =>
    addAbsentLeaf _ _ _ _ sign (T1.absent_leaf sign) (T2.absent_leaf sign)
      ν j hout

-- Polynomial packet trees by recursion on the formal polynomial.
-- Constants use zero-singleton children, inputs reuse their given trees,
-- sums use union children, and products use the reachable raw-fiber tree
-- (which retains complete raw prefixes and handles prefix alignment).
def polyPacketTree {s : ℕ}
    (As : Fin s → PacketTree m n b) : PacketPolynomial s → PacketTree m n b
  | .constant z => constPacketTree z
  | .input i => As i
  | .add f g => addPacketTrees (polyPacketTree As f) (polyPacketTree As g)
  | .mul f g => rawProductTree (polyPacketTree As f) (polyPacketTree As g)

-- The tree arrays realize exactly the formal polynomial arrays.
theorem polyPacketTree_array {s : ℕ}
    (As : Fin s → PacketTree m n b)
    (AAs : Fin s → CoefficientArray m (ComplexOrdinaryGerm b))
    (hAs : ∀ i sign, (As i).array sign = AAs i)
    (p : PacketPolynomial s) (sign : Bool) :
    (polyPacketTree As p).array sign = polyFormalArray AAs p := by
  induction p with
  | constant z => rfl
  | input i => exact hAs i sign
  | add f g ihf ihg =>
    have h1 : (polyPacketTree As (PacketPolynomial.add f g)).array sign =
        (polyPacketTree As f).array sign + (polyPacketTree As g).array sign := rfl
    have h2 : polyFormalArray AAs (PacketPolynomial.add f g) =
        polyFormalArray AAs f + polyFormalArray AAs g := rfl
    rw [h1, h2, ihf, ihg]
  | mul f g ihf ihg =>
    have h1 : (polyPacketTree As (PacketPolynomial.mul f g)).array sign =
        (polyPacketTree As f).array sign * (polyPacketTree As g).array sign := rfl
    have h2 : polyFormalArray AAs (PacketPolynomial.mul f g) =
        polyFormalArray AAs f * polyFormalArray AAs g := rfl
    rw [h1, h2, ihf, ihg]

-- The tree series is exactly the stated formal Hahn convolution.
theorem polyPacketTree_series {s : ℕ}
    (As : Fin s → PacketTree m n b)
    (AAs : Fin s → CoefficientArray m (ComplexOrdinaryGerm b))
    (hAs : ∀ i sign, (As i).array sign = AAs i)
    (p : PacketPolynomial s) (sign : Bool) :
    ((polyPacketTree As p).array sign).toHahnSeries =
      PacketPolynomial.series AAs p := by
  rw [polyPacketTree_array As AAs hAs p sign, polyFormalArray_series]

-- Constant ordinary coefficients: value z at the zero prefix, zero
-- elsewhere. The uniform if-value matches the const raw functions
-- definitionally, so the terminal identity is direct.
def constOrdinaryCoefficient (z : ℂ) (ν : Space m) :
    OrdinaryCoefficient n b
      ((constFormalArray (m := m) (b := b) z).coeff
        (exponentOfCoordinates m ν)) where
  domain := Set.univ
  domain_open := isOpen_univ
  contains_germ := Set.mem_univ _
  value := fun _ => if ν = 0 then z else 0
  analytic := by
    by_cases hν : ν = 0
    · have : (fun _ : ComplexSpace n => if ν = 0 then z else 0) = fun _ => z := by
        funext _
        rw [if_pos hν]
      rw [this]
      exact analyticOnNhd_const
    · have : (fun _ : ComplexSpace n => if ν = 0 then z else 0) = fun _ => (0 : ℂ) := by
        funext _
        rw [if_neg hν]
      rw [this]
      exact analyticOnNhd_const
  coefficient_germ := by
    have hexp : exponentOfCoordinates m ν = 0 ↔ ν = 0 := by
      constructor
      · intro h
        have hinj : Function.Injective (exponentOfCoordinates m) :=
          Function.LeftInverse.injective (exponentCoordinates_ofCoordinates m)
        have hzero : exponentOfCoordinates m (0 : Space m) = 0 :=
          exponentOfCoordinates_zero m
        exact hinj (by rw [h, hzero])
      · intro h
        rw [h]
        exact exponentOfCoordinates_zero m
    by_cases hν : ν = 0
    · have hcoeff : (constFormalArray (m := m) (b := b) z).coeff
          (exponentOfCoordinates m ν) =
          ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const := by
        show ((HahnSeries.single 0
          (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const :
            ComplexOrdinaryGerm b)).coeff _ = _)
        rw [hexp.mpr hν]
        exact HahnSeries.coeff_single_same _ _
      rw [hcoeff]
      have hval : (fun t : Space n =>
          (fun _ : ComplexSpace n => if ν = 0 then z else 0)
            (fun j => (t j : ℂ))) = (fun _ : Space n => z) := by
        funext _
        rw [if_pos hν]
      show ((fun t : Space n => (fun _ : ComplexSpace n => if ν = 0 then z else 0)
        (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = _
      rw [hval]
      rfl
    · have hne : exponentOfCoordinates m ν ≠ 0 := fun h => hν (hexp.mp h)
      have hcoeff : (constFormalArray (m := m) (b := b) z).coeff
          (exponentOfCoordinates m ν) = 0 := by
        show ((HahnSeries.single 0
          (ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const :
            ComplexOrdinaryGerm b)).coeff _ = _)
        exact HahnSeries.coeff_single_of_ne hne
      rw [hcoeff]
      have hval : (fun t : Space n =>
          (fun _ : ComplexSpace n => if ν = 0 then z else 0)
            (fun j => (t j : ℂ))) = (fun _ : Space n => (0 : ℂ)) := by
        funext _
        rw [if_neg hν]
      show ((fun t : Space n => (fun _ : ComplexSpace n => if ν = 0 then z else 0)
        (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = _
      rw [hval]
      rfl

-- Binary sums of ordinary coefficients (domain intersection).
def ordinaryCoefficientAdd {c d : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b c) (B : OrdinaryCoefficient n b d) :
    OrdinaryCoefficient n b (c + d) where
  domain := A.domain ∩ B.domain
  domain_open := A.domain_open.inter B.domain_open
  contains_germ := ⟨A.contains_germ, B.contains_germ⟩
  value := fun x => A.value x + B.value x
  analytic := (A.analytic.mono Set.inter_subset_left).add
    (B.analytic.mono Set.inter_subset_right)
  coefficient_germ := by
    change ((fun t : Space n => A.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) +
      ((fun t : Space n => B.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = _
    rw [A.coefficient_germ, B.coefficient_germ]
    rfl

variable {Tag : Type} {C : PacketCore Tag F n b} {s : ℕ}

-- Polynomial evaluation is pointwise congruent in its input functions.
theorem polyEval_congr {s : ℕ} (p : PacketPolynomial s)
    {f g : (Fin s → ℂ)} (h : ∀ i, f i = g i) :
    p.eval f = p.eval g := by
  induction p with
  | constant _ => rfl
  | input i => exact h i
  | add _ _ ihf ihg => simp only [PacketPolynomial.eval, ihf, ihg]
  | mul _ _ ihf ihg => simp only [PacketPolynomial.eval, ihf, ihg]

-- Representatives for the output central function: one common lift with a
-- coherent input representative for every tuple member.
structure PolyCentralRep (A : PacketTuple C s) where
  lift : Tag
  rep : ∀ i, (A.core i).central.Representative
  coherent : ∀ i, (A.core i).central.tag (rep i) = lift

-- The output central domain is the finite intersection of the selected
-- input domains (univ when there are no inputs).
def polyCentralDomain (A : PacketTuple C s) (R : PolyCentralRep A) :
    Set (ComplexSpace (n + k)) :=
  ⋂ i, (A.core i).central.domain (R.rep i)

-- The output central value is the polynomial in the selected input values.
def polyCentralValue (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PolyCentralRep A) : ComplexSpace (n + k) → ℂ :=
  fun y => p.eval (fun i => (A.core i).central.value (R.rep i) y)

-- The polynomial central value is holomorphic on the intersection domain.
theorem polyCentralValue_holomorphic (A : PacketTuple C s)
    (p : PacketPolynomial s) (R : PolyCentralRep A) :
    AnalyticOnNhd ℂ (polyCentralValue A p R) (polyCentralDomain A R) := by
  induction p with
  | constant z =>
    show AnalyticOnNhd ℂ (fun _ => z) _
    exact analyticOnNhd_const
  | input i =>
    have h := (A.core i).central_holomorphic (R.rep i)
    apply h.mono
    intro y hy
    simp only [polyCentralDomain, Set.mem_iInter] at hy
    exact hy i
  | add f g ihf ihg =>
    have h : polyCentralValue A (PacketPolynomial.add f g) R =
        polyCentralValue A f R + polyCentralValue A g R := rfl
    rw [h]
    exact AnalyticOnNhd.add ihf ihg
  | mul f g ihf ihg =>
    have h : polyCentralValue A (PacketPolynomial.mul f g) R =
        polyCentralValue A f R * polyCentralValue A g R := rfl
    rw [h]
    exact AnalyticOnNhd.mul ihf ihg

-- Same-lift representatives agree on their common domain.
theorem polyCentralValue_overlap (A : PacketTuple C s)
    (p : PacketPolynomial s) (R S : PolyCentralRep A)
    (htag : R.lift = S.lift) :
    Set.EqOn (polyCentralValue A p R) (polyCentralValue A p S)
      (polyCentralDomain A R ∩ polyCentralDomain A S) := by
  intro y hy
  obtain ⟨hyR, hyS⟩ := hy
  simp only [polyCentralDomain, Set.mem_iInter] at hyR hyS
  have hagree : ∀ i, (A.core i).central.value (R.rep i) y =
      (A.core i).central.value (S.rep i) y := by
    intro i
    have hiR : y ∈ (A.core i).central.domain (R.rep i) := hyR i
    have hiS : y ∈ (A.core i).central.domain (S.rep i) := hyS i
    have htag : (A.core i).central.tag (R.rep i) =
        (A.core i).central.tag (S.rep i) := by
      rw [R.coherent i, S.coherent i, htag]
    exact (A.core i).central.overlap _ _ htag ⟨hiR, hiS⟩
  show p.eval (fun i => (A.core i).central.value (R.rep i) y) =
    p.eval (fun i => (A.core i).central.value (S.rep i) y)
  exact polyEval_congr p hagree

-- The polynomial central value is smooth over the reals on the
-- intersection domain (for the lifted-function smoothness field).
theorem polyCentralValue_smooth (A : PacketTuple C s)
    (p : PacketPolynomial s) (R : PolyCentralRep A) :
    ContDiffOn ℝ (⊤ : ℕ∞) (polyCentralValue A p R) (polyCentralDomain A R) := by
  induction p with
  | constant z =>
    show ContDiffOn ℝ (⊤ : ℕ∞) (fun _ => z) _
    exact contDiffOn_const
  | input i =>
    have h := (A.core i).central.smooth (R.rep i)
    apply h.mono
    intro y hy
    simp only [polyCentralDomain, Set.mem_iInter] at hy
    exact hy i
  | add f g ihf ihg =>
    have h : polyCentralValue A (PacketPolynomial.add f g) R =
        polyCentralValue A f R + polyCentralValue A g R := rfl
    rw [h]
    exact ihf.add ihg
  | mul f g ihf ihg =>
    have h : polyCentralValue A (PacketPolynomial.mul f g) R =
        polyCentralValue A f R * polyCentralValue A g R := rfl
    rw [h]
    exact ihf.mul ihg

-- The assembled output central lifted function.
def polyCentral (A : PacketTuple C s) (p : PacketPolynomial s) :
    LiftedFunction Tag (n + k) where
  Representative := PolyCentralRep A
  tag := fun R => R.lift
  domain := polyCentralDomain A
  domain_open := fun R =>
    isOpen_iInter_of_finite fun i => (A.core i).central.domain_open (R.rep i)
  value := polyCentralValue A p
  smooth := fun R => polyCentralValue_smooth A p R
  overlap := fun R S htag => polyCentralValue_overlap A p R S htag

-- Representatives for output raw functions: one common lift with a
-- coherent input raw representative (at the same label) per member.
structure PolyRawRep (A : PacketTuple C s) (sign : Bool) (α : PacketLabel m) where
  lift : Tag
  rep : ∀ i, ((A.core i).raw sign α).Representative
  coherent : ∀ i, ((A.core i).raw sign α).tag (rep i) = lift

-- Output raw domain: finite intersection of selected input raw domains.
def polyRawDomain (A : PacketTuple C s) (sign : Bool) (α : PacketLabel m)
    (R : PolyRawRep A sign α) : Set (ComplexSpace (n + k)) :=
  ⋂ i, ((A.core i).raw sign α).domain (R.rep i)

-- Constant raw functions: the constant value at the zero prefix, zero
-- elsewhere (matching the zero-singleton children and single germ).
def polyRawConst (A : PacketTuple C s) (z : ℂ) (sign : Bool)
    (α : PacketLabel m) : LiftedFunction Tag (n + k) where
  Representative := PolyRawRep A sign α
  tag := fun R => R.lift
  domain := polyRawDomain A sign α
  domain_open := fun R =>
    isOpen_iInter_of_finite fun i =>
      ((A.core i).raw sign α).domain_open (R.rep i)
  value := fun _ _ => if α.2 = 0 then z else 0
  smooth := by
    intro R
    by_cases h : α.2 = 0 <;> simp only [h, if_true, if_false]
    · exact contDiffOn_const
    · exact contDiffOn_const
  overlap := by
    intro R S htag y hy
    rfl

-- Uniform evaluation raw values: the polynomial in the selected input
-- raw values at the same label. Correct for inputs and sums; products
-- need fiber sums at leaves for the convolution identity (deferred).
def polyRawEvalValue (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) (α : PacketLabel m) (R : PolyRawRep A sign α) :
    ComplexSpace (n + k) → ℂ :=
  fun y => p.eval (fun i => ((A.core i).raw sign α).value (R.rep i) y)

-- Uniform raw values are smooth on the intersection domain.
theorem polyRawEvalValue_smooth (A : PacketTuple C s)
    (p : PacketPolynomial s) (sign : Bool) (α : PacketLabel m)
    (R : PolyRawRep A sign α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (polyRawEvalValue A p sign α R)
      (polyRawDomain A sign α R) := by
  induction p with
  | constant z =>
    show ContDiffOn ℝ (⊤ : ℕ∞) (fun _ => z) _
    exact contDiffOn_const
  | input i =>
    have h := ((A.core i).raw sign α).smooth (R.rep i)
    apply h.mono
    intro y hy
    simp only [polyRawDomain, Set.mem_iInter] at hy
    exact hy i
  | add f g ihf ihg =>
    have h : polyRawEvalValue A (PacketPolynomial.add f g) sign α R =
        polyRawEvalValue A f sign α R + polyRawEvalValue A g sign α R := rfl
    rw [h]
    exact ihf.add ihg
  | mul f g ihf ihg =>
    have h : polyRawEvalValue A (PacketPolynomial.mul f g) sign α R =
        polyRawEvalValue A f sign α R * polyRawEvalValue A g sign α R := rfl
    rw [h]
    exact ihf.mul ihg

-- Same-lift raw representatives agree on their common domain.
theorem polyRawEvalValue_overlap (A : PacketTuple C s)
    (p : PacketPolynomial s) (sign : Bool) (α : PacketLabel m)
    (R S : PolyRawRep A sign α) (htag : R.lift = S.lift) :
    Set.EqOn (polyRawEvalValue A p sign α R)
      (polyRawEvalValue A p sign α S)
      (polyRawDomain A sign α R ∩ polyRawDomain A sign α S) := by
  intro y hy
  obtain ⟨hyR, hyS⟩ := hy
  simp only [polyRawDomain, Set.mem_iInter] at hyR hyS
  have hagree : ∀ i, ((A.core i).raw sign α).value (R.rep i) y =
      ((A.core i).raw sign α).value (S.rep i) y := by
    intro i
    have htag : ((A.core i).raw sign α).tag (R.rep i) =
        ((A.core i).raw sign α).tag (S.rep i) := by
      rw [R.coherent i, S.coherent i, htag]
    exact ((A.core i).raw sign α).overlap _ _ htag ⟨hyR i, hyS i⟩
  show p.eval (fun i => ((A.core i).raw sign α).value (R.rep i) y) =
    p.eval (fun i => ((A.core i).raw sign α).value (S.rep i) y)
  exact polyEval_congr p hagree

-- The assembled uniform evaluation raw lifted function.
def polyRawEval (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) (α : PacketLabel m) : LiftedFunction Tag (n + k) where
  Representative := PolyRawRep A sign α
  tag := fun R => R.lift
  domain := polyRawDomain A sign α
  domain_open := fun R =>
    isOpen_iInter_of_finite fun i =>
      (((A.core i).raw sign α).domain_open (R.rep i))
  value := polyRawEvalValue A p sign α
  smooth := fun R => polyRawEvalValue_smooth A p sign α R
  overlap := fun R S htag => polyRawEvalValue_overlap A p sign α R S htag

-- Uniform evaluation raws inherit independence from the input raws.
theorem polyRawEval_independent (A : PacketTuple C s)
    (p : PacketPolynomial s) (sign : Bool) (α : PacketLabel m) :
    (polyRawEval A p sign α).IndependentBefore
      (fun l => (F.freeNode l).val) α.1.val := by
  intro R x y hx hy hord hfree
  have hx' : x ∈ polyRawDomain A sign α R := hx
  have hy' : y ∈ polyRawDomain A sign α R := hy
  simp only [polyRawDomain, Set.mem_iInter] at hx' hy'
  have hagree : ∀ i, ((A.core i).raw sign α).value (R.rep i) x =
      ((A.core i).raw sign α).value (R.rep i) y :=
    fun i => (A.core i).raw_independent sign α (R.rep i) x y
      (hx' i) (hy' i) hord hfree
  show p.eval (fun i => ((A.core i).raw sign α).value (R.rep i) x) =
    p.eval (fun i => ((A.core i).raw sign α).value (R.rep i) y)
  exact polyEval_congr p hagree

-- Sum of two lifted functions with a common lift (for additive raws).
structure AddRep {Tag : Type} {d : ℕ} (F G : LiftedFunction Tag d) where
  lift : Tag
  repF : F.Representative
  repG : G.Representative
  coherentF : F.tag repF = lift
  coherentG : G.tag repG = lift

def liftedAdd {Tag : Type} {d : ℕ} (F G : LiftedFunction Tag d) :
    LiftedFunction Tag d where
  Representative := AddRep F G
  tag := fun R => R.lift
  domain := fun R => F.domain R.repF ∩ G.domain R.repG
  domain_open := fun R =>
    (F.domain_open R.repF).inter (G.domain_open R.repG)
  value := fun R y => F.value R.repF y + G.value R.repG y
  smooth := fun R => (F.smooth R.repF).mono Set.inter_subset_left |>.add
    ((G.smooth R.repG).mono Set.inter_subset_right)
  overlap := by
    intro R S htag y hy
    obtain ⟨hyR, hyS⟩ := hy
    have hF : F.tag R.repF = F.tag S.repF := by
      rw [R.coherentF, S.coherentF, htag]
    have hG : G.tag R.repG = G.tag S.repG := by
      rw [R.coherentG, S.coherentG, htag]
    have hyFR : y ∈ F.domain R.repF ∩ F.domain S.repF :=
      ⟨hyR.1, hyS.1⟩
    have hyGR : y ∈ G.domain R.repG ∩ G.domain S.repG :=
      ⟨hyR.2, hyS.2⟩
    show F.value R.repF y + G.value R.repG y =
      F.value S.repF y + G.value S.repG y
    rw [F.overlap _ _ hF hyFR, G.overlap _ _ hG hyGR]

-- Sums preserve independence from discarded coordinates.
theorem liftedAdd_independent {Tag : Type}
    {F G : LiftedFunction Tag (n + k)}
    {node : Fin k → ℕ} {depth : ℕ}
    (hF : F.IndependentBefore node depth)
    (hG : G.IndependentBefore node depth) :
    (liftedAdd F G).IndependentBefore node depth := by
  intro R x y hx hy hord hfree
  have hxmem : x ∈ F.domain R.repF ∧ x ∈ G.domain R.repG := hx
  have hymem : y ∈ F.domain R.repF ∧ y ∈ G.domain R.repG := hy
  show F.value R.repF x + G.value R.repG x =
    F.value R.repF y + G.value R.repG y
  rw [hF R.repF x y hxmem.1 hymem.1 hord hfree,
    hG R.repG x y hxmem.2 hymem.2 hord hfree]

-- Raw coefficient families by recursion: constants via zero-prefix
-- functions, inputs via uniform evaluation tuples (for uniform coverage),
-- sums via common-lift sums, products via the reachable raw-fiber product
-- (matching the convolution coefficients).
def polyRawFamily (A : PacketTuple C s) :
    (p : PacketPolynomial s) → RawCoefficientFamily Tag m n k b
  | .constant z => ⟨constPacketTree z, polyRawConst A z⟩
  | .input i => ⟨(A.core i).tree, polyRawEval A (.input i)⟩
  | .add f g =>
    ⟨addPacketTrees (polyRawFamily A f).tree (polyRawFamily A g).tree,
     fun sign α => liftedAdd ((polyRawFamily A f).raw sign α)
       ((polyRawFamily A g).raw sign α)⟩
  | .mul f g =>
    ⟨rawProductTree (polyRawFamily A f).tree (polyRawFamily A g).tree,
     fun sign α => liftedRawProduct (polyRawFamily A f)
       (polyRawFamily A g) sign α.1 α.2⟩

-- The family trees coincide with the polynomial packet trees.
theorem polyRawFamily_tree (A : PacketTuple C s) (p : PacketPolynomial s) :
    (polyRawFamily A p).tree = polyPacketTree (fun i => (A.core i).tree) p := by
  induction p with
  | constant z => rfl
  | input i => rfl
  | add f g ihf ihg => simp only [polyRawFamily, polyPacketTree, ihf, ihg]
  | mul f g ihf ihg => simp only [polyRawFamily, polyPacketTree, ihf, ihg]

-- Ordinary coefficients for every polynomial tree array entry, by recursion.
-- Inputs reuse packet coefficients; sums use domain intersections; products
-- use reachable-fiber sums (same functions as the fiber raw leaves, so the
-- terminal identity holds definitionally on fibers).
def polyOrdinaryCoefficient (A : PacketTuple C s) :
    (p : PacketPolynomial s) → (sign : Bool) → (ν : Space m) →
    OrdinaryCoefficient n b
      (((polyRawFamily A p).tree.array sign).coeff
        (exponentOfCoordinates m ν))
  | .constant z, _, ν => constOrdinaryCoefficient z ν
  | .input i, sign, ν =>
    ordinaryCoefficientRewrite (by simp only [polyRawFamily])
      ((A.core i).coefficient sign ν)
  | .add f g, sign, ν =>
    ordinaryCoefficientAdd (polyOrdinaryCoefficient A f sign ν)
      (polyOrdinaryCoefficient A g sign ν)
  | .mul f g, sign, ν => by
    classical
    let F := polyRawFamily A f
    let G := polyRawFamily A g
    have hterm : ∀ q : RawProductIndex F G sign (Fin.last m) ν,
        OrdinaryCoefficient n b
          ((F.tree.array sign).coeff (exponentOfCoordinates m q.val.1) *
            (G.tree.array sign).coeff (exponentOfCoordinates m q.val.2)) :=
      fun q => ordinaryCoefficientMul
        (polyOrdinaryCoefficient A f sign q.val.1)
        (polyOrdinaryCoefficient A g sign q.val.2)
    have hsum := ordinaryCoefficientSum (fun q : RawProductIndex F G sign (Fin.last m) ν => hterm q)
    have hconv : (∑ q : RawProductIndex F G sign (Fin.last m) ν,
        ((F.tree.array sign).coeff (exponentOfCoordinates m q.val.1) *
          (G.tree.array sign).coeff (exponentOfCoordinates m q.val.2))) =
        (((polyRawFamily A (PacketPolynomial.mul f g)).tree.array sign).coeff
          (exponentOfCoordinates m ν)) := by
      have hleaf := rawProduct_leaf_coefficient F G sign ν
      have htree : ((polyRawFamily A (PacketPolynomial.mul f g)).tree.array sign) =
          ((F.tree.array sign) * (G.tree.array sign)) := rfl
      rw [htree]
      exact hleaf.symm
    exact ordinaryCoefficientRewrite hconv hsum

-- Constant raws are independent (constant in the point).
theorem polyRawConst_independent (A : PacketTuple C s) (z : ℂ)
    (sign : Bool) (α : PacketLabel m) :
    (polyRawConst A z sign α).IndependentBefore
      (fun l => (F.freeNode l).val) α.1.val := by
  intro R x y hx hy hord hfree
  rfl

-- Family raws inherit independence at every label, by induction with
-- the label generalized (products need fiber labels at all depths).
theorem polyRawFamily_independent (A : PacketTuple C s)
    (p : PacketPolynomial s) (sign : Bool) (α : PacketLabel m) :
    ((polyRawFamily A p).raw sign α).IndependentBefore
      (fun l => (F.freeNode l).val) α.1.val := by
  induction p generalizing sign α with
  | constant z => exact polyRawConst_independent A z sign α
  | input i => exact polyRawEval_independent A (.input i) sign α
  | add f g ihf ihg =>
    show (liftedAdd ((polyRawFamily A f).raw sign α)
      ((polyRawFamily A g).raw sign α)).IndependentBefore _ _
    exact liftedAdd_independent (ihf sign α) (ihg sign α)
  | mul f g ihf ihg =>
    show (liftedRawProduct (polyRawFamily A f) (polyRawFamily A g)
      sign α.1 α.2).IndependentBefore _ _
    apply liftedRawProduct_independent
    · intro p
      exact ihf sign ⟨α.1, p.val.1⟩
    · intro p
      exact ihg sign ⟨α.1, p.val.2⟩

-- Root coverage: points in the family raw root domain admit coherent
-- input central representatives (by induction; products use the singleton
-- empty-prefix fiber at the root).
theorem polyRawFamily_root_cover (A : PacketTuple C s)
    (p : PacketPolynomial s) (sign : Bool) :
    ∀ (R : ((polyRawFamily A p).raw sign (PacketLabel.root m)).Representative)
      (x : ComplexSpace (n + k))
      (hx : x ∈ ((polyRawFamily A p).raw sign (PacketLabel.root m)).domain R)
      (j : Fin s),
      ∃ rc : (A.core j).central.Representative,
        x ∈ (A.core j).central.domain rc ∧
          (A.core j).central.tag rc =
            ((polyRawFamily A p).raw sign (PacketLabel.root m)).tag R := by
  induction p with
  | constant z =>
    intro R x hx j
    have hx' : x ∈ polyRawDomain A sign (PacketLabel.root m) R := hx
    simp only [polyRawDomain, Set.mem_iInter] at hx'
    obtain ⟨rc, hmem, htag⟩ :=
      ((A.core j).root_coverage sign (R.rep j) x (hx' j)).some
    exact ⟨rc, hmem, htag.trans (R.coherent j)⟩
  | input i =>
    intro R x hx j
    have hx' : x ∈ polyRawDomain A sign (PacketLabel.root m) R := hx
    simp only [polyRawDomain, Set.mem_iInter] at hx'
    obtain ⟨rc, hmem, htag⟩ :=
      ((A.core j).root_coverage sign (R.rep j) x (hx' j)).some
    exact ⟨rc, hmem, htag.trans (R.coherent j)⟩
  | add f g ihf ihg =>
    intro R x hx j
    have hxmem : x ∈ ((polyRawFamily A f).raw sign (PacketLabel.root m)).domain R.repF ∧
        x ∈ ((polyRawFamily A g).raw sign (PacketLabel.root m)).domain R.repG := hx
    obtain ⟨rc, hmem, htag⟩ := ihf R.repF x hxmem.1 j
    have htag' : (A.core j).central.tag rc = R.lift := htag.trans R.coherentF
    have hgoal : ((polyRawFamily A (PacketPolynomial.add f g)).raw sign
        (PacketLabel.root m)).tag R = R.lift := rfl
    rw [hgoal]
    exact ⟨rc, hmem, htag'⟩
  | mul f g ihf ihg =>
    intro R x hx j
    -- The empty-prefix pair lies in the root fiber (reachability vacuous,
    -- sums trivial on the empty prefix).
    have hfib : ((PacketLabel.root m).2, (PacketLabel.root m).2) ∈
        rawPrefixProductFiber (polyRawFamily A f).tree
          (polyRawFamily A g).tree sign _ (PacketLabel.root m).2 :=
      ⟨reachableRawPrefix_zero _ _ _,
        reachableRawPrefix_zero _ _ _,
        by funext i; exact Fin.elim0 i⟩
    -- As a fiber index, it selects sub-root representatives covering x.
    let p₀ : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign
        (PacketLabel.root m).1 (PacketLabel.root m).2 :=
      ⟨((PacketLabel.root m).2, (PacketLabel.root m).2),
        (finite_rawPrefixProductFiber _ _ _ _ _).mem_toFinset.mpr hfib⟩
    have hxmem := (R.mem_domain x).mp hx p₀
    obtain ⟨rc, hmem, htag⟩ := ihf (R.left p₀) x hxmem.1 j
    have htag' : (A.core j).central.tag rc = R.lift :=
      htag.trans (R.left_lift p₀)
    have hgoal : ((polyRawFamily A (PacketPolynomial.mul f g)).raw sign
        (PacketLabel.root m)).tag R = R.lift := rfl
    rw [hgoal]
    exact ⟨rc, hmem, htag'⟩

-- Root identity: family raw root values equal output central values
-- at the same lift (by induction; products use the singleton fiber).
-- Stated with representatives-at to match the atlas field directly.
theorem polyRawFamily_root_identity (A : PacketTuple C s)
    (p : PacketPolynomial s) (sign : Bool) (lift : Tag)
    (x : ComplexSpace (n + k)) :
    ∀ (r : RepresentativeAt ((polyRawFamily A p).raw sign (PacketLabel.root m)) lift x)
      (s : RepresentativeAt (polyCentral A p) lift x),
      r.value = s.value := by
  induction p with
  | constant z =>
    intro r s
    simp only [polyRawFamily, polyCentral] at r s
    -- Now `r.representative : PolyRawRep _ _ _`, `s.representative : PolyCentralRep _`.
    have hroot : (PacketLabel.root m).2 = 0 := by
      funext i
      exact Fin.elim0 i
    have hraw : r.value = z := by
      show (if (PacketLabel.root m).2 = 0 then z else 0) = z
      simp [hroot]
    have hcentral : s.value = z := rfl
    exact hraw.trans hcentral
  | input i =>
    intro r s
    simp only [polyRawFamily, polyCentral, polyRawEval] at r s
    -- Per-input memberships from the intersection domains.
    have hx' : x ∈ polyRawDomain A sign (PacketLabel.root m)
        r.representative := r.contains
    simp only [polyRawDomain, Set.mem_iInter] at hx'
    have hs' : x ∈ polyCentralDomain A s.representative := s.contains
    simp only [polyCentralDomain, Set.mem_iInter] at hs'
    -- Input tags both equal the common lift.
    have hr : ((A.core i).raw sign (PacketLabel.root m)).tag
        (r.representative.rep i) = lift :=
      (r.representative.coherent i).trans r.same_lift
    have hsc : (A.core i).central.tag (s.representative.rep i) = lift :=
      (s.representative.coherent i).trans s.same_lift
    have hval := (A.core i).root_identity sign lift x
      ⟨r.representative.rep i, hx' i, hr⟩
      ⟨s.representative.rep i, hs' i, hsc⟩
    -- Goal values are exactly these input values.
    show ((A.core i).raw sign (PacketLabel.root m)).value
        (r.representative.rep i) x =
      (A.core i).central.value (s.representative.rep i) x
    exact hval
  | add f g ihf ihg =>
    intro r s
    simp only [polyRawFamily, polyCentral] at r s
    -- Sub-root memberships from the pair domain.
    have hxmem : x ∈ ((polyRawFamily A f).raw sign (PacketLabel.root m)).domain
        r.representative.repF ∧
        x ∈ ((polyRawFamily A g).raw sign (PacketLabel.root m)).domain
        r.representative.repG := r.contains
    have hs' : x ∈ polyCentralDomain A s.representative := s.contains
    -- Shared central tuple rep serves both sub-identities (same lift/domain).
    have hFtag : (((polyRawFamily A f).raw sign (PacketLabel.root m)).tag
        r.representative.repF) = lift :=
      r.representative.coherentF.trans r.same_lift
    have hGtag : (((polyRawFamily A g).raw sign (PacketLabel.root m)).tag
        r.representative.repG) = lift :=
      r.representative.coherentG.trans r.same_lift
    have h1 := ihf
      ⟨r.representative.repF, hxmem.1, hFtag⟩
      ⟨s.representative, hs', s.same_lift⟩
    have h2 := ihg
      ⟨r.representative.repG, hxmem.2, hGtag⟩
      ⟨s.representative, hs', s.same_lift⟩
    show (((polyRawFamily A f).raw sign (PacketLabel.root m)).value
        r.representative.repF x +
        ((polyRawFamily A g).raw sign (PacketLabel.root m)).value
        r.representative.repG x) =
      (polyCentralValue A f s.representative x +
        polyCentralValue A g s.representative x)
    exact congrArg₂ (· + ·) h1 h2
  | mul f g ihf ihg =>
    intro r s
    simp only [polyRawFamily, polyCentral] at r s
    -- Canonical empty-prefix fiber element at the root.
    have hfib : ((PacketLabel.root m).2, (PacketLabel.root m).2) ∈
        rawPrefixProductFiber (polyRawFamily A f).tree
          (polyRawFamily A g).tree sign _ (PacketLabel.root m).2 :=
      ⟨reachableRawPrefix_zero _ _ _,
        reachableRawPrefix_zero _ _ _,
        by funext i; exact Fin.elim0 i⟩
    let p₀ : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign
        (PacketLabel.root m).1 (PacketLabel.root m).2 :=
      ⟨((PacketLabel.root m).2, (PacketLabel.root m).2),
        (finite_rawPrefixProductFiber _ _ _ _ _).mem_toFinset.mpr hfib⟩
    -- The root fiber index is unique (empty prefixes unique).
    have hsub : Subsingleton (RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign (PacketLabel.root m).1
        (PacketLabel.root m).2) :=
      ⟨fun a b => Subtype.ext
        (Prod.ext (by funext i; exact Fin.elim0 i)
          (by funext i; exact Fin.elim0 i))⟩
    haveI := hsub
    have hU : Unique (RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
        sign (PacketLabel.root m).1 (PacketLabel.root m).2) :=
      uniqueOfSubsingleton p₀
    -- Sub-root memberships at the canonical index.
    have hxmem := (r.representative.mem_domain x).mp r.contains p₀
    have hs' : x ∈ polyCentralDomain A s.representative := s.contains
    -- Sub-raw tags equal the common lift.
    have hFtag : ((polyRawFamily A f).raw sign (PacketLabel.root m)).tag
        (r.representative.left p₀) = lift :=
      (r.representative.left_lift p₀).trans r.same_lift
    have hGtag : ((polyRawFamily A g).raw sign (PacketLabel.root m)).tag
        (r.representative.right p₀) = lift :=
      (r.representative.right_lift p₀).trans r.same_lift
    -- Sub-identities with the shared central tuple rep.
    have h1 := ihf
      ⟨r.representative.left p₀, hxmem.1, hFtag⟩
      ⟨s.representative, hs', s.same_lift⟩
    have h2 := ihg
      ⟨r.representative.right p₀, hxmem.2, hGtag⟩
      ⟨s.representative, hs', s.same_lift⟩
    -- Fiber sum collapses to the single canonical term.
    have hval : r.value =
        ((polyRawFamily A f).raw sign (PacketLabel.root m)).value
          (r.representative.left p₀) x *
        ((polyRawFamily A g).raw sign (PacketLabel.root m)).value
          (r.representative.right p₀) x := by
      haveI := hU
      dsimp only [RepresentativeAt.value, liftedRawProduct,
        RawProductRepresentative.value]
      rw [Fintype.sum_unique]
      have hdef : (default : RawProductIndex (polyRawFamily A f)
          (polyRawFamily A g) sign (PacketLabel.root m).1
          (PacketLabel.root m).2) = p₀ := (Unique.eq_default p₀).symm
      rw [hdef]
    have hcentral : s.value = polyCentralValue A f s.representative x *
        polyCentralValue A g s.representative x := rfl
    exact hval.trans ((congrArg₂ (· * ·) h1 h2).trans hcentral.symm)

-- Absent children have vanishing raw functions (by induction;
-- products use the empty-fiber argument).
theorem polyRawFamily_absent (A : PacketTuple C s)
    (p : PacketPolynomial s) (sign : Bool) (j : Fin m) (α : Space j.val)
    (a : ℝ) :
    ∀ (hout : a ∉ (polyRawFamily A p).tree.children sign j α)
      (R : ((polyRawFamily A p).raw sign (PacketLabel.child j α a)).Representative)
      (x : ComplexSpace (n + k))
      (hx : x ∈ ((polyRawFamily A p).raw sign (PacketLabel.child j α a)).domain R),
    ((polyRawFamily A p).raw sign (PacketLabel.child j α a)).value R x = 0 := by
  induction p with
  | constant z =>
    intro hout R x hx
    -- Absent means nonzero; the prefix is nonzero so the const raw is 0.
    simp only [polyRawFamily, constPacketTree, constTreeChildren] at hout
    have ha : a ≠ 0 := by
      simpa [Set.mem_singleton_iff] using hout
    have hne : (PacketLabel.child j α a).2 ≠ 0 := by
      intro hcon
      apply ha
      have h1 : (PacketLabel.child j α a).2 (Fin.last j.val) = a := by
        simp [PacketLabel.child]
      rw [hcon] at h1
      exact h1.symm
    simp only [polyRawFamily, polyRawConst] at R hx ⊢
    show (if (PacketLabel.child j α a).2 = 0 then z else 0) = 0
    rw [if_neg hne]
  | input i =>
    intro hout R x hx
    simp only [polyRawFamily, polyRawEval] at R hx ⊢
    -- Same absent child in the input tree; input raw vanishes.
    have hx' : x ∈ polyRawDomain A sign (PacketLabel.child j α a) R := hx
    simp only [polyRawDomain, Set.mem_iInter] at hx'
    have habsent : a ∉ (A.core i).tree.children sign j α := hout
    show ((A.core i).raw sign (PacketLabel.child j α a)).value (R.rep i) x = 0
    exact (A.core i).absent_raw sign j α a habsent (R.rep i) x (hx' i)
  | add f g ihf ihg =>
    intro hout R x hx
    simp only [polyRawFamily, addPacketTrees, unionTreeChildren,
      Set.mem_union] at hout
    push_neg at hout
    obtain ⟨houtF, houtG⟩ := hout
    simp only [polyRawFamily] at R hx ⊢
    have hxmem : x ∈ ((polyRawFamily A f).raw sign _).domain R.repF ∧
        x ∈ ((polyRawFamily A g).raw sign _).domain R.repG := hx
    have h1 := ihf houtF R.repF x hxmem.1
    have h2 := ihg houtG R.repG x hxmem.2
    show (((polyRawFamily A f).raw sign _).value _ x +
      ((polyRawFamily A g).raw sign _).value _ x) = 0
    rw [h1, h2, add_zero]
  | mul f g ihf ihg =>
    intro hout R x hx
    simp only [polyRawFamily, rawProductTree] at hout R hx ⊢
    -- Main empty-fiber argument at the absent child.
    exact liftedRawProduct_absent (polyRawFamily A f) (polyRawFamily A g)
      sign j α a hout R x

-- Terminal identity: family raw leaf values equal coefficient values at
-- the ordinary part (by induction with the leaf generalized; products
-- match fiber sums term-wise via the sub-leaf identities).
theorem polyRawFamily_terminal (A : PacketTuple C s)
    (p : PacketPolynomial s) (sign : Bool) :
    ∀ (ν : Space m)
      (R : ((polyRawFamily A p).raw sign (PacketLabel.leaf m ν)).Representative)
      (x : ComplexSpace (n + k))
      (hx : x ∈ ((polyRawFamily A p).raw sign (PacketLabel.leaf m ν)).domain R)
      (ho : (fun j => x (Fin.castAdd k j)) ∈
        (polyOrdinaryCoefficient A p sign ν).domain),
    (((polyRawFamily A p).raw sign (PacketLabel.leaf m ν)).value R x =
      (polyOrdinaryCoefficient A p sign ν).value
        (fun j => x (Fin.castAdd k j))) := by
  induction p with
  | constant z =>
    intro ν R x hx ho
    simp only [polyRawFamily, polyRawConst] at R hx ⊢
    -- Both values are `if ν = 0 then z else 0` (leaf prefix is ν).
    rfl
  | input i =>
    intro ν R x hx ho
    simp only [polyRawFamily, polyRawEval] at R hx ⊢
    have hx' : x ∈ polyRawDomain A sign (PacketLabel.leaf m ν) R := hx
    simp only [polyRawDomain, Set.mem_iInter] at hx'
    show ((A.core i).raw sign (PacketLabel.leaf m ν)).value (R.rep i) x =
      ((A.core i).coefficient sign ν).value (fun j => x (Fin.castAdd k j))
    exact (A.core i).terminal_identity sign ν (R.rep i) x (hx' i) ho
  | add f g ihf ihg =>
    intro ν R x hx ho
    simp only [polyRawFamily] at R hx ⊢
    have hxmem : x ∈ ((polyRawFamily A f).raw sign (PacketLabel.leaf m ν)).domain
        R.repF ∧
        x ∈ ((polyRawFamily A g).raw sign (PacketLabel.leaf m ν)).domain
        R.repG := hx
    have hoF : (fun j => x (Fin.castAdd k j)) ∈
        (polyOrdinaryCoefficient A f sign ν).domain := ho.1
    have hoG : (fun j => x (Fin.castAdd k j)) ∈
        (polyOrdinaryCoefficient A g sign ν).domain := ho.2
    have h1 := ihf ν R.repF x hxmem.1 hoF
    have h2 := ihg ν R.repG x hxmem.2 hoG
    show (((polyRawFamily A f).raw sign (PacketLabel.leaf m ν)).value
        R.repF x +
        ((polyRawFamily A g).raw sign (PacketLabel.leaf m ν)).value
        R.repG x) =
      ((polyOrdinaryCoefficient A f sign ν).value
        (fun j => x (Fin.castAdd k j)) +
        (polyOrdinaryCoefficient A g sign ν).value
        (fun j => x (Fin.castAdd k j)))
    exact congrArg₂ (· + ·) h1 h2
  | mul f g ihf ihg =>
    intro ν R x hx ho
    simp only [polyRawFamily] at R hx ⊢
    -- Both sides sum over the same leaf fiber; match term-wise.
    have hxmem : ∀ q : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign (Fin.last m) ν,
        x ∈ ((polyRawFamily A f).raw sign ⟨Fin.last m, q.val.1⟩).domain
          (R.left q) ∧
        x ∈ ((polyRawFamily A g).raw sign ⟨Fin.last m, q.val.2⟩).domain
          (R.right q) := fun q => (R.mem_domain x).mp hx q
    -- Leaf labels coincide with the fiber labels (last = full prefix).
    have hleaf : ∀ q : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign (Fin.last m) ν,
        (⟨Fin.last m, q.val.1⟩ : PacketLabel m) = PacketLabel.leaf m q.val.1 ∧
        (⟨Fin.last m, q.val.2⟩ : PacketLabel m) = PacketLabel.leaf m q.val.2 := by
      intro q
      constructor <;> rfl
    -- Coefficient domain splits over the fiber.
    have homem : ∀ q : RawProductIndex (polyRawFamily A f)
        (polyRawFamily A g) sign (Fin.last m) ν,
        (fun j => x (Fin.castAdd k j)) ∈
          (polyOrdinaryCoefficient A f sign q.val.1).domain ∧
        (fun j => x (Fin.castAdd k j)) ∈
          (polyOrdinaryCoefficient A g sign q.val.2).domain := by
      intro q
      have ho' : (fun j => x (Fin.castAdd k j)) ∈ ⋂ q :
          RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign
            (Fin.last m) ν,
          ((polyOrdinaryCoefficient A f sign q.val.1).domain ∩
            (polyOrdinaryCoefficient A g sign q.val.2).domain) := ho
      have hq := Set.mem_iInter.mp ho' q
      exact hq
    -- Term-wise leaf identities, then sums agree.
    refine Finset.sum_congr rfl fun q _ => ?_
    have h1 := ihf q.val.1 (R.left q) x (hxmem q).1 (homem q).1
    have h2 := ihg q.val.2 (R.right q) x (hxmem q).2 (homem q).2
    exact congrArg₂ (· * ·) h1 h2

-- The assembled output packet atlas.
def polyPacketAtlas (A : PacketTuple C s) (p : PacketPolynomial s) :
    PacketAtlas Tag F n b where
  tree := (polyRawFamily A p).tree
  raw := (polyRawFamily A p).raw
  raw_independent := fun sign α => polyRawFamily_independent A p sign α
  central := polyCentral A p
  central_holomorphic := fun r => polyCentralValue_holomorphic A p r
  root_coverage := by
    intro sign r x hx
    have hcover := polyRawFamily_root_cover A p sign r x hx
    let rc : ∀ j, (A.core j).central.Representative :=
      fun j => Classical.choose (hcover j)
    have hmem : ∀ j, x ∈ (A.core j).central.domain (rc j) :=
      fun j => (Classical.choose_spec (hcover j)).1
    have htag : ∀ j, (A.core j).central.tag (rc j) =
        ((polyRawFamily A p).raw sign (PacketLabel.root m)).tag r :=
      fun j => (Classical.choose_spec (hcover j)).2
    refine ⟨⟨⟨_, rc, htag⟩, ?_, rfl⟩⟩
    show x ∈ polyCentralDomain A ⟨_, rc, htag⟩
    simp only [polyCentralDomain, Set.mem_iInter]
    exact hmem
  root_identity := fun sign lift x r s => polyRawFamily_root_identity A p sign lift x r s
  coefficient := fun sign ν => polyOrdinaryCoefficient A p sign ν
  terminal_identity := by
    intro sign ν r x hx ho
    exact polyRawFamily_terminal A p sign ν r x hx ho
  absent_raw := by
    intro sign j α a hout r x hx
    exact polyRawFamily_absent A p sign j α a hout r x hx

-- Shrunk ordinary domain: finite intersection of all inputs' rooms.
def polyOrdinaryDomain (A : PacketTuple C s) : Set (Space n) :=
  C.ordinaryDomain ∩ ⋂ i, (A.core i).ordinaryDomain

-- Shrunk real domain: finite intersection of all inputs' rooms.
def polyRealDomain (A : PacketTuple C s) : Set (Space (n + k)) :=
  C.realDomain ∩ ⋂ i, (A.core i).realDomain

theorem polyOrdinaryDomain_open (A : PacketTuple C s) :
    IsOpen (polyOrdinaryDomain A) :=
  C.ordinaryDomain_open.inter
    (isOpen_iInter_of_finite fun i => (A.core i).ordinaryDomain_open)

theorem polyOrdinaryDomain_contains (A : PacketTuple C s) :
    b ∈ polyOrdinaryDomain A :=
  ⟨C.ordinary_contains, Set.mem_iInter.mpr fun i => (A.core i).ordinary_contains⟩

theorem polyRealDomain_open (A : PacketTuple C s) :
    IsOpen (polyRealDomain A) :=
  C.realDomain_open.inter
    (isOpen_iInter_of_finite fun i => (A.core i).realDomain_open)

theorem polyRealDomain_subset (A : PacketTuple C s) :
    polyRealDomain A ⊆ C.realDomain := Set.inter_subset_left

theorem polyRealDomain_input (A : PacketTuple C s) (i : Fin s) :
    polyRealDomain A ⊆ (A.core i).realDomain := by
  intro x hx
  have hx' : x ∈ ⋂ j, (A.core j).realDomain := hx.2
  exact Set.mem_iInter.mp hx' i

-- Shrunk real domains retain the product structure (all share one free domain).
theorem polyRealDomain_product (A : PacketTuple C s) (x : Space (n + k)) :
    x ∈ polyRealDomain A ↔
      (fun j => x (Fin.castAdd k j)) ∈ polyOrdinaryDomain A ∧
        (fun j => x (Fin.natAdd n j)) ∈ C.freeDomain := by
  have hC := C.real_domain_product x
  have hA : ∀ i, (x ∈ (A.core i).realDomain ↔
      (fun j => x (Fin.castAdd k j)) ∈ (A.core i).ordinaryDomain ∧
        (fun j => x (Fin.natAdd n j)) ∈ (A.core i).freeDomain) :=
    fun i => (A.core i).real_domain_product x
  have hfree : ∀ i, (A.core i).freeDomain = C.freeDomain :=
    fun i => A.free_domain i
  simp only [polyRealDomain, polyOrdinaryDomain, Set.mem_inter_iff,
    Set.mem_iInter]
  constructor
  · rintro ⟨hxC, hxA⟩
    refine ⟨⟨(hC.mp hxC).1, fun i => ((hA i).mp (hxA i)).1⟩, (hC.mp hxC).2⟩
  · rintro ⟨⟨hxC, hxA⟩, hfreeC⟩
    refine ⟨hC.mpr ⟨hxC, hfreeC⟩, fun i => ?_⟩
    apply (hA i).mpr
    refine ⟨hxA i, ?_⟩
    rw [hfree i]
    exact hfreeC

-- Real central representatives on the shrunk domain (input tuple).
-- The representative type is independent of the polynomial.
def polyRealCentralRep (A : PacketTuple C s)
    (x : Space (n + k)) (hx : x ∈ polyRealDomain A) : PolyCentralRep A where
  lift := C.realLift x
  rep := fun i => ((A.core i).realCentral x (polyRealDomain_input A i hx)).representative
  coherent := by
    intro i
    have h1 : ((A.core i).central.tag
        (((A.core i).realCentral x (polyRealDomain_input A i hx)).representative)) =
        (A.core i).realLift x :=
      ((A.core i).realCentral x (polyRealDomain_input A i hx)).same_lift
    have h2 : (A.core i).realLift x = C.realLift x :=
      congrFun (A.lift i) x
    rw [h1, h2]

theorem polyRealCentralRep_mem (A : PacketTuple C s)
    (x : Space (n + k)) (hx : x ∈ polyRealDomain A) :
    (fun j => (x j : ℂ)) ∈ polyCentralDomain A (polyRealCentralRep A x hx) := by
  simp only [polyCentralDomain, Set.mem_iInter]
  intro i
  exact ((A.core i).realCentral x (polyRealDomain_input A i hx)).contains

-- The real polynomial function: polynomial in the input real functions.
def polyRealFunction (A : PacketTuple C s) (p : PacketPolynomial s) :
    Space (n + k) → ℂ :=
  fun x => p.eval (fun i => (A.core i).realFunction x)

-- Real analyticity by induction (restricting input analytics to the
-- shrunk domain; const/add/mul preserve it).
theorem polyRealFunction_analytic (A : PacketTuple C s)
    (p : PacketPolynomial s) :
    AnalyticOnNhd ℝ (polyRealFunction A p) (polyRealDomain A) := by
  induction p with
  | constant z =>
    show AnalyticOnNhd ℝ (fun _ => z) _
    exact analyticOnNhd_const
  | input i =>
    have h := (A.core i).realFunction_analytic.mono
      (polyRealDomain_input A i)
    -- Unfold eval projection to the input function.
    have heq : polyRealFunction A (PacketPolynomial.input i) =
        (A.core i).realFunction := rfl
    rw [heq]
    exact h
  | add f g ihf ihg =>
    have heq : polyRealFunction A (PacketPolynomial.add f g) =
        polyRealFunction A f + polyRealFunction A g := rfl
    rw [heq]
    exact AnalyticOnNhd.add ihf ihg
  | mul f g ihf ihg =>
    have heq : polyRealFunction A (PacketPolynomial.mul f g) =
        polyRealFunction A f * polyRealFunction A g := rfl
    rw [heq]
    exact AnalyticOnNhd.mul ihf ihg

-- Real values match input real values under the polynomial.
theorem polyRealFunction_central (A : PacketTuple C s)
    (p : PacketPolynomial s) (x : Space (n + k))
    (hx : x ∈ polyRealDomain A) :
    (polyCentral A p).value (polyRealCentralRep A x hx)
      (fun j => (x j : ℂ)) = polyRealFunction A p x := by
  show p.eval (fun i => ((A.core i).central.value
      (((A.core i).realCentral x (polyRealDomain_input A i hx)).representative)
      (fun j => (x j : ℂ)))) = _
  simp only [polyRealFunction]
  apply polyEval_congr
  intro i
  exact (A.core i).realFunction_identity x (polyRealDomain_input A i hx)

-- Real raw-root representatives with real embeddings (by induction;
-- products reuse one sub-root pair across the root fiber).
theorem polyRealRawRoot_exists (A : PacketTuple C s)
    (p : PacketPolynomial s) (sign : Bool) (x : Space (n + k))
    (hx : x ∈ polyRealDomain A) :
    ∃ R : ((polyRawFamily A p).raw sign (PacketLabel.root m)).Representative,
      (fun j => (x j : ℂ)) ∈
        ((polyRawFamily A p).raw sign (PacketLabel.root m)).domain R ∧
      ((polyRawFamily A p).raw sign (PacketLabel.root m)).tag R =
        C.realLift x := by
  induction p with
  | constant z =>
    have hrep : ∀ i, ∃ ri : ((A.core i).raw sign (PacketLabel.root m)).Representative,
        (fun j => (x j : ℂ)) ∈ ((A.core i).raw sign (PacketLabel.root m)).domain ri ∧
          ((A.core i).raw sign (PacketLabel.root m)).tag ri = C.realLift x := by
      intro i
      obtain ⟨rr⟩ := (A.core i).realRawRoot sign x
        (polyRealDomain_input A i hx)
      refine ⟨rr.representative, rr.contains, ?_⟩
      have h2 : (A.core i).realLift x = C.realLift x :=
        congrFun (A.lift i) x
      rw [rr.same_lift, h2]
    let R : PolyRawRep A sign (PacketLabel.root m) :=
      { lift := C.realLift x
        rep := fun i => Classical.choose (hrep i)
        coherent := fun i => (Classical.choose_spec (hrep i)).2 }
    refine ⟨R, ?_, rfl⟩
    show (fun j => (x j : ℂ)) ∈ polyRawDomain A sign (PacketLabel.root m) R
    simp only [polyRawDomain, Set.mem_iInter]
    intro i
    exact (Classical.choose_spec (hrep i)).1
  | input i =>
    have hrep : ∀ j, ∃ rj : ((A.core j).raw sign (PacketLabel.root m)).Representative,
        (fun j => (x j : ℂ)) ∈ ((A.core j).raw sign (PacketLabel.root m)).domain rj ∧
          ((A.core j).raw sign (PacketLabel.root m)).tag rj = C.realLift x := by
      intro j
      obtain ⟨rr⟩ := (A.core j).realRawRoot sign x
        (polyRealDomain_input A j hx)
      refine ⟨rr.representative, rr.contains, ?_⟩
      have h2 : (A.core j).realLift x = C.realLift x :=
        congrFun (A.lift j) x
      rw [rr.same_lift, h2]
    let R : PolyRawRep A sign (PacketLabel.root m) :=
      { lift := C.realLift x
        rep := fun j => Classical.choose (hrep j)
        coherent := fun j => (Classical.choose_spec (hrep j)).2 }
    refine ⟨R, ?_, rfl⟩
    show (fun j => (x j : ℂ)) ∈ polyRawDomain A sign (PacketLabel.root m) R
    simp only [polyRawDomain, Set.mem_iInter]
    intro j
    exact (Classical.choose_spec (hrep j)).1
  | add f g ihf ihg =>
    obtain ⟨Rf, hmemF, htagF⟩ := ihf
    obtain ⟨Rg, hmemG, htagG⟩ := ihg
    refine ⟨⟨C.realLift x, Rf, Rg, ?_, ?_⟩, ?_, rfl⟩
    · show (((polyRawFamily A f).raw sign _).tag Rf) = _
      exact htagF
    · show (((polyRawFamily A g).raw sign _).tag Rg) = _
      exact htagG
    · show (fun j => (x j : ℂ)) ∈ _ ∩ _
      exact ⟨hmemF, hmemG⟩
  | mul f g ihf ihg =>
    obtain ⟨Rf, hmemF, htagF⟩ := ihf
    obtain ⟨Rg, hmemG, htagG⟩ := ihg
    -- Canonical empty-prefix fiber element at the root.
    have hfib : ((PacketLabel.root m).2, (PacketLabel.root m).2) ∈
        rawPrefixProductFiber (polyRawFamily A f).tree
          (polyRawFamily A g).tree sign _ (PacketLabel.root m).2 :=
      ⟨reachableRawPrefix_zero _ _ _,
        reachableRawPrefix_zero _ _ _,
        by funext i; exact Fin.elim0 i⟩
    let p₀ : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign
        (PacketLabel.root m).1 (PacketLabel.root m).2 :=
      ⟨((PacketLabel.root m).2, (PacketLabel.root m).2),
        (finite_rawPrefixProductFiber _ _ _ _ _).mem_toFinset.mpr hfib⟩
    -- Every root-fiber index equals the canonical one (empty prefixes unique).
    have heq : ∀ q : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
        sign (PacketLabel.root m).1 (PacketLabel.root m).2, q = p₀ := by
      intro q
      apply Subtype.ext
      apply Prod.ext <;> funext i <;> exact Fin.elim0 i
    -- Reuse one sub-root pair across the whole root fiber (substituted).
    classical
    refine ⟨⟨C.realLift x, fun q => by have hqq := heq q; subst hqq; exact Rf,
      fun q => by have hqq := heq q; subst hqq; exact Rg, ?_, ?_⟩, ?_, rfl⟩
    · intro q
      have hqq := heq q
      subst hqq
      exact htagF
    · intro q
      have hqq := heq q
      subst hqq
      exact htagG
    · show (fun j => (x j : ℂ)) ∈ ⋂ q : RawProductIndex _ _ _ _ _, _ ∩ _
      simp only [Set.mem_iInter]
      intro q
      have hqq := heq q
      subst hqq
      exact ⟨hmemF, hmemG⟩

/-- The polynomial core retains the complete original source tag as primitive
data: finite arithmetic introduces no new solved-sheet determinations.
Source: 04-calculus.tex:245–313. -/
def polyPacketCore (A : PacketTuple C s) (p : PacketPolynomial s) :
    PacketCore Tag F n b where
  toPacketAtlas := polyPacketAtlas A p
  PrimitiveLift := Tag
  primitiveLift := id
  backgroundAtlas := C.backgroundAtlas
  background_positive := C.background_positive
  background_nonnegative_children := C.background_nonnegative_children
  background := C.background
  background_raw_identity := C.background_raw_identity
  background_independent := C.background_independent
  logarithm := C.logarithm
  flag_identity := C.flag_identity
  firstBand := C.firstBand
  firstBand_zero := C.firstBand_zero
  realDomain := polyRealDomain A
  realDomain_open := polyRealDomain_open A
  ordinaryDomain := polyOrdinaryDomain A
  ordinaryDomain_open := polyOrdinaryDomain_open A
  ordinary_contains := polyOrdinaryDomain_contains A
  freeDomain := C.freeDomain
  freeDomain_open := C.freeDomain_open
  real_domain_product := fun x => polyRealDomain_product A x
  realLift := C.realLift
  realLift_locally_fixed := by
    intro x hx
    obtain ⟨U, hUopen, hxU, hUfix⟩ :=
      C.realLift_locally_fixed x (polyRealDomain_subset A hx)
    refine ⟨U ∩ polyRealDomain A, hUopen.inter (polyRealDomain_open A),
      ⟨hxU, hx⟩, fun y hy => ?_⟩
    have hyU : y ∈ U := hy.1
    have hyD : y ∈ polyRealDomain A := hy.2
    obtain ⟨hyC, hyfix⟩ := hUfix y hyU
    exact ⟨hyD, hyfix⟩
  realCentral := by
    intro x hx
    refine ⟨polyRealCentralRep A x hx, polyRealCentralRep_mem A x hx, rfl⟩
  realRawRoot := by
    intro sign x hx
    obtain ⟨R, hmem, htag⟩ := polyRealRawRoot_exists A p sign x hx
    exact ⟨⟨R, hmem, htag⟩⟩
  realFunction := polyRealFunction A p
  realFunction_analytic := polyRealFunction_analytic A p
  realFunction_identity := by
    intro x hx
    show (polyCentral A p).value (polyRealCentralRep A x hx)
      (fun j => (x j : ℂ)) = _
    exact polyRealFunction_central A p x hx
  realLogarithm := fun x hx i =>
    C.realLogarithm x (polyRealDomain_subset A hx) i
  realBackground := fun x hx i =>
    C.realBackground x (polyRealDomain_subset A hx) i
  realScaleFunction := C.realScaleFunction
  realScale_analytic :=
    C.realScale_analytic.mono (polyRealDomain_subset A)
  realScale_identity := fun x hx i =>
    C.realScale_identity x (polyRealDomain_subset A hx) i
  realBackgroundFunction := C.realBackgroundFunction
  realBackground_analytic :=
    C.realBackground_analytic.mono (polyRealDomain_subset A)
  realBackground_identity := fun x hx i =>
    C.realBackground_identity x (polyRealDomain_subset A hx) i
  real_logarithm_values := fun x hx i =>
    C.real_logarithm_values x (polyRealDomain_subset A hx) i
  real_background_values := fun x hx i =>
    C.real_background_values x (polyRealDomain_subset A hx) i
  real_background_bounded := by
    obtain ⟨M, hMpos, hM⟩ := C.real_background_bounded
    refine ⟨M, hMpos, fun x hx i => ?_⟩
    exact hM x (polyRealDomain_subset A hx) i
  Cutoff := C.Cutoff
  cutoff := C.cutoff
  cutoff_real := C.cutoff_real

-- Free domain preserved definitionally (shared with the context).
theorem polyPacketCore_free_domain (A : PacketTuple C s) (p : PacketPolynomial s) :
    (polyPacketCore A p).freeDomain = C.freeDomain := rfl

-- Family arrays equal formal arrays (standalone induction mirroring trees).
theorem polyRawFamily_array (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) :
    ((polyRawFamily A p).tree.array sign) =
      polyFormalArray (fun i => (A.core i).tree.array sign) p := by
  induction p with
  | constant z => rfl
  | input i => rfl
  | add f g ihf ihg =>
    have h1 : ((polyRawFamily A (PacketPolynomial.add f g)).tree.array sign) =
        ((polyRawFamily A f).tree.array sign +
          (polyRawFamily A g).tree.array sign) := rfl
    have h2 : polyFormalArray (fun i => (A.core i).tree.array sign)
        (PacketPolynomial.add f g) =
        polyFormalArray (fun i => (A.core i).tree.array sign) f +
          polyFormalArray (fun i => (A.core i).tree.array sign) g := rfl
    rw [h1, h2, ihf, ihg]
  | mul f g ihf ihg =>
    have h1 : ((polyRawFamily A (PacketPolynomial.mul f g)).tree.array sign) =
        ((polyRawFamily A f).tree.array sign *
          (polyRawFamily A g).tree.array sign) := rfl
    have h2 : polyFormalArray (fun i => (A.core i).tree.array sign)
        (PacketPolynomial.mul f g) =
        polyFormalArray (fun i => (A.core i).tree.array sign) f *
          polyFormalArray (fun i => (A.core i).tree.array sign) g := rfl
    rw [h1, h2, ihf, ihg]

-- Formal identity: family arrays realize the stated Hahn convolution.
theorem polyPacketCore_formal (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) :
    ((polyPacketCore A p).tree.array sign).toHahnSeries =
      p.series (fun i => (A.core i).tree.array sign) := by
  have htree : ((polyPacketCore A p).tree.array sign) =
      ((polyRawFamily A p).tree.array sign) := rfl
  rw [htree, polyRawFamily_array, polyFormalArray_series]

-- Local identity: output central values are the polynomial in input
-- central values on the intersection domain itself.
theorem polyPacketCore_local_identity (A : PacketTuple C s)
    (p : PacketPolynomial s) :
    ∀ (r : (polyPacketCore A p).central.Representative)
      (x : ComplexSpace (n + k)),
      x ∈ (polyPacketCore A p).central.domain r →
      ∃ (W : Set (ComplexSpace (n + k)))
        (rep : ∀ i, ((A.core i).central.Representative)),
        IsOpen W ∧ x ∈ W ∧ W ⊆ (polyPacketCore A p).central.domain r ∧
        (∀ i, ((A.core i).central.tag (rep i) =
          (polyPacketCore A p).central.tag r) ∧
          W ⊆ ((A.core i).central.domain (rep i))) ∧
        Set.EqOn ((polyPacketCore A p).central.value r)
          (fun y => p.eval (fun i => ((A.core i).central.value (rep i) y))) W := by
  intro R x hx
  simp only [polyPacketCore, polyPacketAtlas, polyCentral] at R hx ⊢
  -- Now `R : PolyCentralRep A` with tuple fields available.
  refine ⟨polyCentralDomain A R, R.rep,
    (polyCentral A p).domain_open R, hx, Subset.rfl, ?_, fun _ _ => rfl⟩
  intro i
  refine ⟨R.coherent i, fun y hy => ?_⟩
  simp only [polyCentralDomain, Set.mem_iInter] at hy
  exact hy i

-- Real identity: output real values are the polynomial in input real values.
theorem polyPacketCore_real_identity (A : PacketTuple C s)
    (p : PacketPolynomial s) (x : Space (n + k))
    (hx : x ∈ polyRealDomain A) :
    ((polyPacketCore A p).realCentral x hx).value =
      p.eval (fun i => (((A.core i).realCentral x
        (polyRealDomain_input A i hx)).value)) := by
  show polyCentralValue A p (polyRealCentralRep A x hx)
    (fun j => (x j : ℂ)) =
    p.eval (fun i => (((A.core i).realCentral x
      (polyRealDomain_input A i hx)).value))
  show p.eval (fun i => ((A.core i).central.value
      (((A.core i).realCentral x (polyRealDomain_input A i hx)).representative)
      (fun j => (x j : ℂ)))) =
    p.eval (fun i => (((A.core i).realCentral x
      (polyRealDomain_input A i hx)).value))
  apply polyEval_congr
  intro i
  rfl

-- Shrunk ordinary rooms forcing targets into the intersection.
-- Balls around the germ with radius below the room/forcing thresholds.
def polyShrunkRoom (R : PacketRequest m n k b) (ρ : ℝ) (hρ : 0 < ρ) :
    OrdinaryRoom n b where
  smaller := Metric.ball (fun j => (b j : ℂ)) (ρ / 3)
  larger := Metric.ball (fun j => (b j : ℂ)) (ρ * 4 / 3)
  smaller_open := Metric.isOpen_ball
  larger_open := Metric.isOpen_ball
  smaller_convex := convex_ball _ _
  larger_convex := convex_ball _ _
  contains_germ := Metric.mem_ball_self (by linarith)
  compact_closure := by
    apply (isCompact_closedBall _ _).of_isClosed_subset
      isClosed_closure
    exact Metric.closure_ball_subset_closedBall
  larger_compact_closure := by
    apply (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    exact Metric.closure_ball_subset_closedBall
  closure_inside := by
    intro x hx
    have hx' : x ∈ Metric.closedBall (fun j => (b j : ℂ)) (ρ / 3) :=
      Metric.closure_ball_subset_closedBall hx
    have hle : dist x (fun j => (b j : ℂ)) ≤ ρ / 3 :=
      Metric.mem_closedBall.mp hx'
    have hlt : dist x (fun j => (b j : ℂ)) < ρ * 4 / 3 := by linarith
    exact Metric.mem_ball.mpr hlt
  slack := ρ
  slack_positive := hρ
  slack_ball := by
    intro x hx y hy
    rw [Metric.mem_ball] at hy ⊢
    have hx' : dist x (fun j => (b j : ℂ)) ≤ ρ / 3 :=
      Metric.mem_closedBall.mp
        (Metric.closure_ball_subset_closedBall hx)
    calc dist y (fun j => (b j : ℂ))
        ≤ dist y x + dist x (fun j => (b j : ℂ)) := dist_triangle _ _ _
      _ < ρ + ρ / 3 := by linarith [hy]
      _ = ρ * 4 / 3 := by ring

-- Cofinal restriction: refined ordinary rooms force targets into the
-- shrunk intersection (free domains already agree).
theorem polyRestrictionCofinal (A : PacketTuple C s) :
    ∀ R : PacketRequest m n k b,
      ∃ R' : PacketRequest m n k b, R.Refines R' ∧
        ∀ T : PacketTargets C R', ∀ᶠ q in Filter.atTop,
          T.point q ∈ polyRealDomain A := by
  intro R
  -- Radii fitting the request rooms and the forcing neighborhood.
  obtain ⟨r1, hr1pos, hr1⟩ := Metric.isOpen_iff.mp R.ordinary.smaller_open
    (fun j => (b j : ℂ)) R.ordinary.contains_germ
  obtain ⟨r2, hr2pos, hr2⟩ := Metric.isOpen_iff.mp R.ordinary.larger_open
    (fun j => (b j : ℂ))
    (R.ordinary.closure_inside (subset_closure R.ordinary.contains_germ))
  obtain ⟨r3, hr3pos, hr3⟩ := Metric.isOpen_iff.mp (polyOrdinaryDomain_open A)
    b (polyOrdinaryDomain_contains A)
  -- Positive radius below all thresholds.
  set ρ := min (min r1 (3 * r2 / 4)) (min (3 * r3) 1) / 2 with hρdef
  have emin : 0 < min (min r1 (3 * r2 / 4)) (min (3 * r3) 1) := by
    apply lt_min_iff.mpr
    constructor
    · apply lt_min_iff.mpr
      exact ⟨hr1pos, by linarith⟩
    · apply lt_min_iff.mpr
      exact ⟨by linarith, by linarith⟩
  have hρ : 0 < ρ := by rw [hρdef]; linarith [emin]
  have e1 : min (min r1 (3 * r2 / 4)) (min (3 * r3) 1) ≤ r1 :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have e2 : min (min r1 (3 * r2 / 4)) (min (3 * r3) 1) ≤ 3 * r2 / 4 :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have e3 : min (min r1 (3 * r2 / 4)) (min (3 * r3) 1) ≤ 3 * r3 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ1 : ρ / 3 ≤ r1 := by rw [hρdef]; linarith [e1, emin]
  have hρ2 : ρ * 4 / 3 ≤ r2 := by rw [hρdef]; linarith [e2, emin]
  have hρ3 : ρ / 3 ≤ r3 := by rw [hρdef]; linarith [e3, emin]
  have hρ3lt : ρ / 3 < r3 := by rw [hρdef]; linarith [e3, emin]
  have hρnonneg : 0 ≤ ρ / 3 := le_of_lt (by linarith [hρ])
  -- Refined request with shrunk rooms (other fields unchanged).
  refine ⟨{ R with ordinary := polyShrunkRoom R ρ hρ }, ?_, fun T => ?_⟩
  · refine ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl,
      fun u hu => hu, le_refl _, fun _ => le_refl _, fun t ht => ht,
      Finset.Subset.rfl, le_refl _, le_refl _, le_refl _, ?_, ?_, fun _ h => h⟩
    · show (polyShrunkRoom R ρ hρ).smaller ⊆ R.ordinary.smaller
      intro y hy
      apply hr1
      exact Metric.ball_subset_ball hρ1 hy
    · show (polyShrunkRoom R ρ hρ).larger ⊆ R.ordinary.larger
      intro y hy
      apply hr2
      exact Metric.ball_subset_ball hρ2 hy
  · -- Every refined target lies in the intersection (hence eventually).
    apply Filter.Eventually.of_forall
    intro q
    have hadm := T.point_admissible q
    have hord := T.ordinary_range q
    -- Ordinary part in the forcing ball (complex).
    have hmem : (fun j => ((T.point q (Fin.castAdd k j) : ℝ) : ℂ)) ∈
        Metric.ball (fun j => (b j : ℂ)) (ρ / 3) := hord
    have hdist : dist (fun j => ((T.point q (Fin.castAdd k j) : ℝ) : ℂ))
        (fun j => (b j : ℂ)) < ρ / 3 := Metric.mem_ball.mp hmem
    -- Real vector in the forcing ball, hence in the intersection.
    -- Coordinates transfer through the ofReal isometry, then reassemble.
    have hball : (fun j => T.point q (Fin.castAdd k j)) ∈ Metric.ball b r3 := by
      apply Metric.mem_ball.mpr
      have hle : ∀ j, dist (T.point q (Fin.castAdd k j)) (b j) ≤ ρ / 3 := by
        intro j
        have hle0 := le_of_lt hdist
        have hc1 : dist ((T.point q (Fin.castAdd k j) : ℝ) : ℂ) ((b j : ℂ)) ≤ ρ / 3 := by
          have hle' := (dist_pi_le_iff hρnonneg).mp hle0 j
          simpa using hle'
        have hc2 : dist (T.point q (Fin.castAdd k j)) (b j) =
            dist ((T.point q (Fin.castAdd k j) : ℝ) : ℂ) ((b j : ℂ)) :=
          (Complex.isometry_ofReal.dist_eq _ _).symm
        rw [hc2]
        exact hc1
      have hvec : dist (fun j => T.point q (Fin.castAdd k j)) b ≤ ρ / 3 :=
        (dist_pi_le_iff hρnonneg).mpr hle
      linarith [hvec]
    have hforce : (fun j => T.point q (Fin.castAdd k j)) ∈ polyOrdinaryDomain A :=
      hr3 hball
    -- Assemble point membership in the shrunk domain.
    have hC : T.point q ∈ C.realDomain := hadm
    have hfree : (fun j => T.point q (Fin.natAdd n j)) ∈ C.freeDomain :=
      ((C.real_domain_product (T.point q)).mp hadm).2
    refine ⟨hC, Set.mem_iInter.mpr fun i => ?_⟩
    have hi := ((A.core i).real_domain_product (T.point q)).mpr
    apply hi
    refine ⟨?_, ?_⟩
    · have hmemI : (fun j => T.point q (Fin.castAdd k j)) ∈
          (A.core i).ordinaryDomain := by
        have hmemA : (fun j => T.point q (Fin.castAdd k j)) ∈
            ⋂ j, (A.core j).ordinaryDomain := by
          have := hforce
          simp only [polyOrdinaryDomain, Set.mem_inter_iff,
            Set.mem_iInter] at this
          exact Set.mem_iInter.mpr this.2
        exact Set.mem_iInter.mp hmemA i
      exact hmemI
    · rw [A.free_domain i]
      exact hfree

-- The assembled packet central operation (restriction + identities).
def polyPacketCentralOperation (A : PacketTuple C s) (p : PacketPolynomial s) :
    PacketCentralOperation A (polyPacketCore A p) p.eval where
  restriction :=
    { backgroundAtlas := rfl
      background := rfl
      logarithm := rfl
      lift := rfl
      real_subset := polyRealDomain_subset A
      cofinal := polyRestrictionCofinal A }
  input_room := fun i => polyRealDomain_input A i
  local_identity := by
    intro r x hx
    obtain ⟨W, rep, hWopen, hxW, hWsub, htag, heq⟩ :=
      polyPacketCore_local_identity A p r x hx
    exact ⟨W, rep, hWopen, hxW, hWsub, htag, heq⟩
  real_identity := by
    intro x hx
    have h := polyPacketCore_real_identity A p x hx
    -- Input rooms agree up to proof irrelevance.
    simpa using h

-- Dominating transitions via list union (R plus inputs plus ambient).
-- (Placed before the working-list constructions so they range over it.)
-- Explicit parens fix the Or-normal form to R ∨ (inputs ∨ ambient).
def polyPlanTransitions (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : List (TransitionRequest m) :=
  R.transitions ++ (((Finset.univ : Finset (Fin s)).toList.flatMap fun i =>
    ((A.data i).plan R).working.transitions) ++ (D.plan R).working.transitions)

theorem polyPlanTransitions_base (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ R.transitions) : t ∈ polyPlanTransitions A D R := by
  simp only [polyPlanTransitions, List.mem_append]
  exact Or.inl ht

theorem polyPlanTransitions_input (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (i : Fin s) (t : TransitionRequest m)
    (ht : t ∈ ((A.data i).plan R).working.transitions) :
    t ∈ polyPlanTransitions A D R := by
  simp only [polyPlanTransitions, List.mem_append]
  apply Or.inr
  apply Or.inl
  refine List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), ht⟩

theorem polyPlanTransitions_ambient (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (D.plan R).working.transitions) :
    t ∈ polyPlanTransitions A D R := by
  simp only [polyPlanTransitions, List.mem_append]
  apply Or.inr
  exact Or.inr ht

-- Planned requests for the output core (truncations of the output tree;
-- working lists completed with all required child/background uses).
-- Comparisons are empty (vacuously covered); other controls reuse R's.
def polyPlanWorkingUses (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  let out := polyPacketCore A p
  ((polyPlanTransitions A D R).flatMap fun t =>
    let tr := sourcePrefixTruncation out.tree t.sign t.band
      t.prefixValues t.budget
    tr.terms.toList.map fun a =>
      { sign := t.sign,
        label := PacketLabel.child t.band t.prefixValues a,
        backgroundNode := none, owner := t.band,
        region := PacketRegion.fringe })
  ++ R.domainUses.flatMap fun u => if h : u.label.1.val < m then
    [{ u with owner := ⟨u.label.1.val, h⟩, region := PacketRegion.band }]
    else []

-- Background child uses for all background trees (needed for plan closure).
def polyPlanBackgroundUses (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  (List.finRange m).flatMap fun l => [true, false].flatMap fun sign =>
    (List.finRange m).flatMap fun j => (polyPlanTransitions A D R).flatMap fun t =>
      ((sourcePrefixTruncation ((polyPacketCore A p).backgroundAtlas l).tree
        sign j 0 t.budget).terms.toList).map fun a =>
        { sign := sign, label := PacketLabel.child j 0 a,
          backgroundNode := some l, owner := j, region := PacketRegion.fringe }

-- Own-band closure of a use list (idempotent one-step completion).
def polyPlanCloseOwnBand (uses : List (PacketDomainUse m)) :
    List (PacketDomainUse m) :=
  uses ++ uses.flatMap fun u => if h : u.label.1.val < m then
    [{ u with owner := ⟨u.label.1.val, h⟩, region := PacketRegion.band }]
    else []

-- Full working domain uses: transition children, background children,
-- original uses, input uses, all closed under own-band.
def polyPlanInputUses (A : PacketTuple C s)
    (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  (Finset.univ : Finset (Fin s)).toList.flatMap fun i =>
    ((A.data i).plan R).working.domainUses

def polyPlanAmbientUses (D : PacketData C)
    (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  (D.plan R).working.domainUses

-- Mul-node family pairs of a polynomial (raw fiber products arise here).
def polyPlanMulPairs : (p : PacketPolynomial s) →
    List (PacketPolynomial s × PacketPolynomial s)
  | .constant _ => []
  | .input _ => []
  | .add f g => polyPlanMulPairs f ++ polyPlanMulPairs g
  | .mul f g => (f, g) :: polyPlanMulPairs f ++ polyPlanMulPairs g

-- Fixed finite base labels for fiber enumeration (R-lists only, never
-- working.labels, so no circularity): requested labels plus every use-list.
def polyPlanFiberBase (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) : List (Bool × PacketLabel m) :=
  R.labels.toList ++
    ((polyPlanWorkingUses A p D R).map (fun u => (u.sign, u.label)) ++
      ((polyPlanBackgroundUses A p D R).map (fun u => (u.sign, u.label)) ++
        ((polyPlanInputUses A R).map (fun u => (u.sign, u.label)) ++
          (polyPlanAmbientUses D R).map (fun u => (u.sign, u.label)))))

-- Fiber sublabels over the fixed base (finite per label via the fiber
-- Finset): same-depth pairs from every mul-node fiber.
def polyPlanFiberLabels (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  (((polyPlanFiberBase A p D R).flatMap fun sl =>
    (polyPlanMulPairs p).flatMap fun fg =>
      ((rawProductFiberFinset (polyRawFamily A fg.1) (polyRawFamily A fg.2)
        sl.1 sl.2.1 sl.2.2).toList.flatMap fun q =>
        [(sl.1, (⟨sl.2.1, q.1⟩ : PacketLabel m)),
          (sl.1, (⟨sl.2.1, q.2⟩ : PacketLabel m))]))).toFinset

-- Fiber sublabels as domain uses (parent-band owner, fringe, none) for
-- depths ≥ 1; depth-0 sublabels are labels-only (no band owner exists).
def polyPlanFiberUses (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  ((polyPlanFiberBase A p D R).flatMap fun sl =>
    (polyPlanMulPairs p).flatMap fun fg =>
      ((rawProductFiberFinset (polyRawFamily A fg.1) (polyRawFamily A fg.2)
        sl.1 sl.2.1 sl.2.2).toList.flatMap fun q =>
        if h : 1 ≤ sl.2.1.val then
          [{ sign := sl.1, label := (⟨sl.2.1, q.1⟩ : PacketLabel m),
              backgroundNode := none, owner := ⟨sl.2.1.val - 1, by omega⟩,
              region := PacketRegion.fringe },
            { sign := sl.1, label := (⟨sl.2.1, q.2⟩ : PacketLabel m),
              backgroundNode := none, owner := ⟨sl.2.1.val - 1, by omega⟩,
              region := PacketRegion.fringe }]
        else []))

def polyPlanAllUses (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  polyPlanCloseOwnBand
    (((R.domainUses ++ polyPlanWorkingUses A p D R ++ polyPlanBackgroundUses A p D R) ++
      (polyPlanInputUses A R ++ polyPlanAmbientUses D R)) ++
    polyPlanFiberUses A p D R)

def polyPlanWorkingLabels (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  ((R.labels ∪ ((polyPlanTransitions A D R).flatMap fun t =>
    let tr := sourcePrefixTruncation (polyPacketCore A p).tree
      t.sign t.band t.prefixValues t.budget
    tr.terms.toList.map fun a => (t.sign, PacketLabel.child t.band t.prefixValues a)).toFinset) ∪
  Finset.biUnion (Finset.univ : Finset (Fin s)) fun i =>
    ((A.data i).plan R).working.labels) ∪
  (D.plan R).working.labels ∪
  polyPlanFiberLabels A p D R

theorem polyPlanLabels_ambient (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) :
    (D.plan R).working.labels ⊆ polyPlanWorkingLabels A p D R := by
  intro x hx
  simp only [polyPlanWorkingLabels, Finset.mem_union]
  apply Or.inl
  exact Or.inr hx

theorem polyPlanFiberLabels_subset (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) :
    polyPlanFiberLabels A p D R ⊆ polyPlanWorkingLabels A p D R := by
  intro x hx
  simp only [polyPlanWorkingLabels, Finset.mem_union]
  exact Or.inr hx

theorem polyPlanFiberUses_subset (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) (u : PacketDomainUse m)
    (hu : u ∈ polyPlanFiberUses A p D R) :
    u ∈ polyPlanAllUses A p D R := by
  simp only [polyPlanAllUses, polyPlanCloseOwnBand]
  apply List.mem_append_left
  apply List.mem_append_right
  exact hu

theorem polyPlanUses_ambient (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) (u : PacketDomainUse m)
    (hu : u ∈ (D.plan R).working.domainUses) :
    u ∈ polyPlanAllUses A p D R := by
  simp only [polyPlanAllUses, polyPlanCloseOwnBand]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_append_right
  exact hu

-- Input working derivatives union (finite over the tuple).
def polyPlanInputDerivatives (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : Finset (List (ComplexDerivativeSlot (n + k))) :=
  (Finset.biUnion (Finset.univ : Finset (Fin s)) fun i =>
    ((A.data i).plan R).working.derivatives) ∪ (D.plan R).working.derivatives

-- Subword-closed derivatives dominating R, all inputs and ambient.
-- Sublists give all subwords; self-membership keeps the original demands.
def polyPlanDerivatives (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : Finset (List (ComplexDerivativeSlot (n + k))) :=
  (R.derivatives ∪ polyPlanInputDerivatives A D R).biUnion fun w => w.sublists.toFinset

theorem polyPlanDerivatives_superset (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    R.derivatives ⊆ polyPlanDerivatives A D R := by
  intro w hw
  simp only [polyPlanDerivatives, Finset.mem_biUnion, Finset.mem_union]
  exact ⟨w, Or.inl hw, by simp⟩

theorem polyPlanDerivatives_input (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (i : Fin s) :
    ((A.data i).plan R).working.derivatives ⊆ polyPlanDerivatives A D R := by
  intro w hw
  simp only [polyPlanDerivatives, Finset.mem_biUnion, Finset.mem_union]
  refine ⟨w, Or.inr ?_, by simp⟩
  simp only [polyPlanInputDerivatives, Finset.mem_union, Finset.mem_biUnion]
  apply Or.inl
  exact ⟨i, Finset.mem_univ i, hw⟩

theorem polyPlanDerivatives_ambient (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    (D.plan R).working.derivatives ⊆ polyPlanDerivatives A D R := by
  intro w hw
  simp only [polyPlanDerivatives, Finset.mem_biUnion, Finset.mem_union]
  refine ⟨w, Or.inr ?_, by simp⟩
  simp only [polyPlanInputDerivatives, Finset.mem_union]
  exact Or.inr hw

-- Dominating jet/taylor orders (max with all inputs for common tests).
def polyPlanJetOrder (A : PacketTuple C s) (D : PacketData C) (R : PacketRequest m n k b) : ℕ :=
  R.jetOrder ⊔ Finset.sup (Finset.univ : Finset (Fin s)) (fun i => ((A.data i).plan R).working.jetOrder) ⊔
    (D.plan R).working.jetOrder

def polyPlanTaylorOrder (A : PacketTuple C s) (D : PacketData C) (R : PacketRequest m n k b) : ℕ :=
  R.taylorOrder ⊔ Finset.sup (Finset.univ : Finset (Fin s)) (fun i => ((A.data i).plan R).working.taylorOrder) ⊔
    (D.plan R).working.taylorOrder

theorem polyPlanJetOrder_ge (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : R.jetOrder ≤ polyPlanJetOrder A D R :=
  le_max_left _ _ |>.trans (le_max_left _ _)

theorem polyPlanJetOrder_input (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (i : Fin s) :
    ((A.data i).plan R).working.jetOrder ≤ polyPlanJetOrder A D R := by
  apply le_trans _ (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  exact Finset.le_sup (s := (Finset.univ : Finset (Fin s)))
    (f := fun j : Fin s => ((A.data j).plan R).working.jetOrder)
    (Finset.mem_univ i)

theorem polyPlanJetOrder_ambient (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    (D.plan R).working.jetOrder ≤ polyPlanJetOrder A D R :=
  le_max_right _ _

theorem polyPlanTaylorOrder_ge (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : R.taylorOrder ≤ polyPlanTaylorOrder A D R :=
  le_max_left _ _ |>.trans (le_max_left _ _)

theorem polyPlanTaylorOrder_input (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (i : Fin s) :
    ((A.data i).plan R).working.taylorOrder ≤ polyPlanTaylorOrder A D R := by
  apply le_trans _ (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  exact Finset.le_sup (s := (Finset.univ : Finset (Fin s)))
    (f := fun j : Fin s => ((A.data j).plan R).working.taylorOrder)
    (Finset.mem_univ i)

theorem polyPlanTaylorOrder_ambient (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    (D.plan R).working.taylorOrder ≤ polyPlanTaylorOrder A D R :=
  le_max_right _ _

-- Covering comparisons: union of all input comparisons (output Covers
-- implies input Covers for transfer).
def polyPlanComparisons (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : List (RateExpression m) :=
  (((Finset.univ : Finset (Fin s)).toList.flatMap fun i =>
    ((A.data i).plan R).comparisons) ++ (D.plan R).comparisons)

theorem polyPlanComparisons_input (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (i : Fin s) (e : RateExpression m)
    (he : e ∈ ((A.data i).plan R).comparisons) :
    e ∈ polyPlanComparisons A D R := by
  simp only [polyPlanComparisons, List.mem_append]
  apply Or.inl
  refine List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), he⟩

theorem polyPlanComparisons_ambient (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (e : RateExpression m)
    (he : e ∈ (D.plan R).comparisons) :
    e ∈ polyPlanComparisons A D R := by
  simp only [polyPlanComparisons, List.mem_append]
  exact Or.inr he

theorem polyPlanLabels_input (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) (i : Fin s) :
    ((A.data i).plan R).working.labels ⊆ polyPlanWorkingLabels A p D R := by
  intro x hx
  simp only [polyPlanWorkingLabels, Finset.mem_union]
  apply Or.inl
  apply Or.inl
  apply Or.inr
  simp only [Finset.mem_biUnion]
  exact ⟨i, Finset.mem_univ i, hx⟩

theorem polyPlanUses_input (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) (i : Fin s) (u : PacketDomainUse m)
    (hu : u ∈ ((A.data i).plan R).working.domainUses) :
    u ∈ polyPlanAllUses A p D R := by
  have hmem : u ∈ polyPlanInputUses A R := by
    simp only [polyPlanInputUses, List.mem_flatMap, Finset.mem_toList]
    exact ⟨i, Finset.mem_univ i, hu⟩
  simp only [polyPlanAllUses, polyPlanCloseOwnBand]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_append_left
  exact hmem

-- Dominating side weight via list maximum with base (no order-bot needed).
def polyPlanSideWeightList (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : List ℝ :=
  (((Finset.univ : Finset (Fin s)).toList.map fun i =>
    ((A.data i).plan R).working.minimumSideWeight) ++
  [(D.plan R).working.minimumSideWeight])

def polyPlanSideWeight (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : ℝ :=
  (polyPlanSideWeightList A D R).foldr max R.minimumSideWeight

theorem polyPlanSideWeight_ge_base (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    R.minimumSideWeight ≤ polyPlanSideWeight A D R := by
  simp only [polyPlanSideWeight]
  induction polyPlanSideWeightList A D R with
  | nil => exact le_rfl
  | cons _ _ ih => exact le_trans ih (le_max_right _ _)

theorem polyPlanSideWeight_ge_mem (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (x : ℝ)
    (hx : x ∈ polyPlanSideWeightList A D R) :
    x ≤ polyPlanSideWeight A D R :=
  List.le_max_of_le' _ hx le_rfl

theorem polyPlanSideWeight_ge_input (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (i : Fin s) :
    ((A.data i).plan R).working.minimumSideWeight ≤ polyPlanSideWeight A D R := by
  apply polyPlanSideWeight_ge_mem
  simp only [polyPlanSideWeightList, List.mem_append, List.mem_map, Finset.mem_toList]
  apply Or.inl
  exact ⟨i, Finset.mem_univ i, rfl⟩

theorem polyPlanSideWeight_ge_ambient (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    (D.plan R).working.minimumSideWeight ≤ polyPlanSideWeight A D R := by
  apply polyPlanSideWeight_ge_mem
  simp only [polyPlanSideWeightList, List.mem_append, List.mem_singleton]
  exact Or.inr trivial

theorem polyPlanSideWeight_pos (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : 0 < polyPlanSideWeight A D R :=
  lt_of_lt_of_le R.minimumSideWeight_positive
    (polyPlanSideWeight_ge_base A D R)

-- Dominating backstep via list maximum with base.
def polyPlanBackstepList (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : List ℝ :=
  (((Finset.univ : Finset (Fin s)).toList.map fun i =>
    ((A.data i).plan R).working.backstep) ++
  [(D.plan R).working.backstep])

def polyPlanBackstep (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : ℝ :=
  (polyPlanBackstepList A D R).foldr max R.backstep

theorem polyPlanBackstep_ge_base (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    R.backstep ≤ polyPlanBackstep A D R := by
  simp only [polyPlanBackstep]
  induction polyPlanBackstepList A D R with
  | nil => exact le_rfl
  | cons _ _ ih => exact le_trans ih (le_max_right _ _)

theorem polyPlanBackstep_ge_input (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (i : Fin s) :
    ((A.data i).plan R).working.backstep ≤ polyPlanBackstep A D R := by
  have hmem : ((A.data i).plan R).working.backstep ∈
      polyPlanBackstepList A D R := by
    simp only [polyPlanBackstepList, List.mem_append, List.mem_map, Finset.mem_toList]
    apply Or.inl
    exact ⟨i, Finset.mem_univ i, rfl⟩
  simp only [polyPlanBackstep]
  exact List.le_max_of_le' _ hmem le_rfl

theorem polyPlanBackstep_ge_ambient (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    (D.plan R).working.backstep ≤ polyPlanBackstep A D R := by
  have hmem : (D.plan R).working.backstep ∈
      polyPlanBackstepList A D R := by
    simp only [polyPlanBackstepList, List.mem_append, List.mem_singleton]
    exact Or.inr trivial
  simp only [polyPlanBackstep]
  exact List.le_max_of_le' _ hmem le_rfl

theorem polyPlanBackstep_nonneg (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : 0 ≤ polyPlanBackstep A D R :=
  le_trans R.backstep_nonnegative (polyPlanBackstep_ge_base A D R)

-- (polyPlanTransitions lives above, before the working-list constructions.)

-- Dominating normalizations via finset union (R plus all inputs).
-- Classical decidability for the request type (noncomputable, global so
-- definitions and lemmas share one instance).
noncomputable instance {m : ℕ} : DecidableEq (NormalizationRequest m) :=
  Classical.decEq _

def polyPlanNormalizations (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : Finset (NormalizationRequest m) :=
  R.normalizations ∪ ((Finset.biUnion (Finset.univ : Finset (Fin s)) fun i =>
    ((A.data i).plan R).working.normalizations) ∪ (D.plan R).working.normalizations)

theorem polyPlanNormalizations_base (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    R.normalizations ⊆ polyPlanNormalizations A D R := by
  simp only [polyPlanNormalizations]
  exact Finset.subset_union_left

theorem polyPlanNormalizations_input (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (i : Fin s) :
    ((A.data i).plan R).working.normalizations ⊆ polyPlanNormalizations A D R := by
  intro x hx
  simp only [polyPlanNormalizations, Finset.mem_union, Finset.mem_biUnion]
  apply Or.inr
  apply Or.inl
  exact ⟨i, Finset.mem_univ i, hx⟩

theorem polyPlanNormalizations_ambient (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    (D.plan R).working.normalizations ⊆ polyPlanNormalizations A D R := by
  intro x hx
  simp only [polyPlanNormalizations, Finset.mem_union]
  apply Or.inr
  exact Or.inr hx

-- Dominating join epsilon via list minimum with base (pointwise per band).
def polyPlanEpsilonList (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (j : Fin m) : List ℝ :=
  (((Finset.univ : Finset (Fin s)).toList.map fun i =>
    ((A.data i).plan R).working.maximumJoinEpsilon j) ++
  [(D.plan R).working.maximumJoinEpsilon j])

def polyPlanEpsilon (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (j : Fin m) : ℝ :=
  ((polyPlanEpsilonList A D R j).foldr min (R.maximumJoinEpsilon j))

theorem polyPlanEpsilon_le_base (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (j : Fin m) :
    polyPlanEpsilon A D R j ≤ R.maximumJoinEpsilon j := by
  simp only [polyPlanEpsilon]
  induction polyPlanEpsilonList A D R j with
  | nil => exact le_rfl
  | cons _ _ ih => exact le_trans (min_le_right _ _) ih

theorem polyPlanEpsilon_le_input (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (i : Fin s) (j : Fin m) :
    polyPlanEpsilon A D R j ≤
      ((A.data i).plan R).working.maximumJoinEpsilon j := by
  have hmem : ((A.data i).plan R).working.maximumJoinEpsilon j ∈
      polyPlanEpsilonList A D R j := by
    simp only [polyPlanEpsilonList, List.mem_append, List.mem_map, Finset.mem_toList]
    apply Or.inl
    exact ⟨i, Finset.mem_univ i, rfl⟩
  simp only [polyPlanEpsilon]
  exact List.min_le_of_le' _ hmem le_rfl

theorem polyPlanEpsilon_le_ambient (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (j : Fin m) :
    polyPlanEpsilon A D R j ≤
      (D.plan R).working.maximumJoinEpsilon j := by
  have hmem : (D.plan R).working.maximumJoinEpsilon j ∈
      polyPlanEpsilonList A D R j := by
    simp only [polyPlanEpsilonList, List.mem_append, List.mem_singleton]
    exact Or.inr trivial
  simp only [polyPlanEpsilon]
  exact List.min_le_of_le' _ hmem le_rfl

theorem foldr_min_pos (l : List ℝ) (base : ℝ) (hbase : 0 < base)
    (hall : ∀ x ∈ l, 0 < x) : 0 < l.foldr min base := by
  induction l with
  | nil => simpa using hbase
  | cons y ys ih =>
    simp only [List.foldr]
    exact lt_min (hall y List.mem_cons_self)
      (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)))

theorem polyPlanEpsilon_pos (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (j : Fin m) :
    0 < polyPlanEpsilon A D R j := by
  have hmem : ∀ x ∈ polyPlanEpsilonList A D R j, 0 < x := by
    intro x hx
    simp only [polyPlanEpsilonList, List.mem_append, List.mem_map,
      Finset.mem_toList, List.mem_singleton] at hx
    rcases hx with ⟨i, _, rfl⟩ | rfl
    · exact ((A.data i).plan R).working.maximumJoinEpsilon_positive j
    · exact (D.plan R).working.maximumJoinEpsilon_positive j
  simp only [polyPlanEpsilon]
  exact foldr_min_pos _ _ (R.maximumJoinEpsilon_positive j) hmem

-- Complex preimage of the shrunk ordinary domain via real parts.
-- Real embeddings landing here have real parts in the intersection.
def polyComplexU (A : PacketTuple C s) : Set (ComplexSpace n) :=
  (fun z : ComplexSpace n => fun j => (z j).re) ⁻¹' polyOrdinaryDomain A

theorem polyComplexU_open (A : PacketTuple C s) :
    IsOpen (polyComplexU A) := by
  apply IsOpen.preimage _ (polyOrdinaryDomain_open A)
  fun_prop

theorem polyComplexU_contains (A : PacketTuple C s) :
    (fun j => ((b j : ℂ))) ∈ polyComplexU A := by
  simp only [polyComplexU, Set.mem_preimage]
  simpa using polyOrdinaryDomain_contains A

-- Shrunk working ordinary room inside both the request room and the
-- complex preimage (hence real embeddings land in the intersection).
-- Full version also inside all input smallers (for refinement+transport).
def polyComplexUFull (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : Set (ComplexSpace n) :=
  polyComplexU A ∩ (((⋂ i, ((A.data i).plan R).working.ordinary.smaller)) ∩
    (D.plan R).working.ordinary.smaller)

theorem polyComplexUFull_open (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : IsOpen (polyComplexUFull A D R) :=
  (polyComplexU_open A).inter
    ((isOpen_iInter_of_finite fun i =>
      ((A.data i).plan R).working.ordinary.smaller_open).inter
      (D.plan R).working.ordinary.smaller_open)

theorem polyComplexUFull_contains (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    (fun j => ((b j : ℂ))) ∈ polyComplexUFull A D R :=
  ⟨polyComplexU_contains A,
    (Set.mem_iInter.mpr fun i =>
      ((A.data i).plan R).working.ordinary.contains_germ),
    (D.plan R).working.ordinary.contains_germ⟩

def polyWorkingOrdinary (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) : OrdinaryRoom n b :=
  Classical.choose (OrdinaryRoom.bounded_refinement_within R.ordinary
    (polyComplexUFull A D R) (polyComplexUFull_open A D R)
    (polyComplexUFull_contains A D R))

theorem polyWorkingOrdinary_larger_small (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    (polyWorkingOrdinary A D R).larger ⊆ R.ordinary.smaller :=
  (Classical.choose_spec (OrdinaryRoom.bounded_refinement_within R.ordinary
    (polyComplexUFull A D R) (polyComplexUFull_open A D R)
    (polyComplexUFull_contains A D R))).1

theorem polyWorkingOrdinary_larger_U (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    (polyWorkingOrdinary A D R).larger ⊆ polyComplexU A :=
  (Classical.choose_spec (OrdinaryRoom.bounded_refinement_within R.ordinary
    (polyComplexUFull A D R) (polyComplexUFull_open A D R)
    (polyComplexUFull_contains A D R))).2.1 |>.trans Set.inter_subset_left

theorem polyWorkingOrdinary_larger_input (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (i : Fin s) :
    (polyWorkingOrdinary A D R).larger ⊆
      ((A.data i).plan R).working.ordinary.smaller := by
  have hsub := (Classical.choose_spec
    (OrdinaryRoom.bounded_refinement_within R.ordinary
      (polyComplexUFull A D R) (polyComplexUFull_open A D R)
      (polyComplexUFull_contains A D R))).2.1
  apply hsub.trans
  apply Set.inter_subset_right.trans
  apply Set.inter_subset_left.trans
  exact Set.iInter_subset _ i

theorem polyWorkingOrdinary_larger_ambient (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    (polyWorkingOrdinary A D R).larger ⊆
      (D.plan R).working.ordinary.smaller := by
  have hsub := (Classical.choose_spec
    (OrdinaryRoom.bounded_refinement_within R.ordinary
      (polyComplexUFull A D R) (polyComplexUFull_open A D R)
      (polyComplexUFull_contains A D R))).2.1
  apply hsub.trans
  apply Set.inter_subset_right.trans
  exact Set.inter_subset_right

theorem OrdinaryRoom.smaller_subset_larger {n : ℕ} {b : Space n}
    (Q : OrdinaryRoom n b) : Q.smaller ⊆ Q.larger :=
  subset_closure.trans Q.closure_inside

theorem polyWorkingOrdinary_small_subset (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    (polyWorkingOrdinary A D R).smaller ⊆ R.ordinary.smaller :=
  OrdinaryRoom.smaller_subset_larger _ |>.trans
    (polyWorkingOrdinary_larger_small A D R)

theorem polyWorkingOrdinary_large_subset (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    (polyWorkingOrdinary A D R).larger ⊆ R.ordinary.larger :=
  (polyWorkingOrdinary_larger_small A D R).trans
    (OrdinaryRoom.smaller_subset_larger _)

-- Real embeddings in the shrunk larger room land in the intersection.
theorem polyWorkingOrdinary_mem (A : PacketTuple C s) (D : PacketData C)
    (R : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => ((t j : ℂ))) ∈ (polyWorkingOrdinary A D R).larger) :
    t ∈ polyOrdinaryDomain A := by
  have hU : (fun j => ((t j : ℂ))) ∈ polyComplexU A :=
    polyWorkingOrdinary_larger_U A D R ht
  simp only [polyComplexU, Set.mem_preimage] at hU
  simpa using hU

-- Planned requests for the output core (covering comparisons, completed lists).
def polyPlan (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) :
    PlannedPacketRequest (polyPacketCore A p) R where
  working :=
    { R with
      labels := polyPlanWorkingLabels A p D R
      domainUses := polyPlanAllUses A p D R
      minimumSideWeight := polyPlanSideWeight A D R
      minimumSideWeight_positive := polyPlanSideWeight_pos A D R
      maximumJoinEpsilon := polyPlanEpsilon A D R
      maximumJoinEpsilon_positive := polyPlanEpsilon_pos A D R
      derivatives := polyPlanDerivatives A D R
      derivatives_sublist := SublistClosed.biUnion_sublists _
      transitions := polyPlanTransitions A D R
      normalizations := polyPlanNormalizations A D R
      jetOrder := polyPlanJetOrder A D R
      taylorOrder := polyPlanTaylorOrder A D R
      backstep := polyPlanBackstep A D R
      backstep_positive := lt_of_lt_of_le R.backstep_positive (polyPlanBackstep_ge_base A D R)
      ordinary := polyWorkingOrdinary A D R
      ordinaryDomainRequirements := R.ordinaryDomainRequirements ++
        ((D.plan R).working.ordinaryDomainRequirements ++
          (List.ofFn fun i => ((A.data i).plan R).working.ordinaryDomainRequirements).flatten) }
  refines := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.subset_union_left.trans Finset.subset_union_left |>.trans
        Finset.subset_union_left |>.trans Finset.subset_union_left
    · exact Finset.Subset.rfl
    · exact polyPlanDerivatives_superset A D R
    · intro u hu
      simp only [polyPlanAllUses, polyPlanCloseOwnBand]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ hu))))
    · exact polyPlanSideWeight_ge_base A D R
    · intro j
      exact polyPlanEpsilon_le_base A D R j
    · intro t ht
      exact polyPlanTransitions_base A D R t ht
    · exact polyPlanNormalizations_base A D R
    · exact polyPlanJetOrder_ge A D R
    · exact polyPlanTaylorOrder_ge A D R
    · exact polyPlanBackstep_ge_base A D R
    · exact polyWorkingOrdinary_small_subset A D R
    · exact polyWorkingOrdinary_large_subset A D R
    · exact fun _ h => List.mem_append_left _ h
  comparisons := polyPlanComparisons A D R
  comparisons_clockFree := by
    intro e he
    simp only [polyPlanComparisons, List.mem_append, List.mem_flatMap] at he
    rcases he with ⟨i, -, hi⟩ | he
    · exact ((A.data i).plan R).comparisons_clockFree e hi
    · exact (D.plan R).comparisons_clockFree e he
  buffer_requests := fun p hp => hp
  safe_interval := le_refl _
  collar_window := le_refl _
  truncation := fun t ht =>
    sourcePrefixTruncation (polyPacketCore A p).tree t.sign t.band
      t.prefixValues t.budget
  truncation_terms := fun t _ a ha =>
    ((sourcePrefixTruncation (polyPacketCore A p).tree t.sign t.band t.prefixValues
      t.budget).exact_terms a).mp ha |>.2
  child_use := by
    intro t ht a ha
    -- Transition child uses are in the completed list by construction.
    -- Inner new = (((R ++ working) ++ background) ++ inputs).
    simp only [polyPlanAllUses, polyPlanCloseOwnBand]
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    -- Now in `workingUses = transFlat ++ domainFlat`; take the left part.
    simp only [polyPlanWorkingUses, List.mem_append]
    apply Or.inl
    refine List.mem_flatMap.mpr ⟨t, ht, ?_⟩
    refine List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
  backgroundTruncation := fun l sign j t ht _ =>
    sourcePrefixTruncation ((polyPacketCore A p).backgroundAtlas l).tree
      sign j 0 t.budget
  backgroundTruncation_terms := fun l sign j t _ _ a ha =>
    ((sourcePrefixTruncation ((polyPacketCore A p).backgroundAtlas l).tree sign j 0
      t.budget).exact_terms a).mp ha |>.2
  background_child_use := by
    intro l sign j t ht _ a ha
    simp only [polyPlanAllUses, polyPlanCloseOwnBand]
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    -- Membership in the background children flatMap.
    simp only [polyPlanBackgroundUses, List.mem_flatMap, List.mem_map,
      Finset.mem_toList]
    refine ⟨l, by simp, sign, by cases sign <;> simp, j, by simp, t, ht, a, ha, rfl⟩

/-- Every child of a planned transition is a requested label of the polynomial plan: the plan's
labels contain the labels of all its uses.
Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158. -/
theorem polyPlan_child_label (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (polyPlan A p D R).working.transitions) (a : ℝ)
    (ha : a ∈ ((polyPlan A p D R).truncation t ht).terms) :
    (t.sign, PacketLabel.child t.band t.prefixValues a) ∈ (polyPlan A p D R).working.labels := by
  show (t.sign, PacketLabel.child t.band t.prefixValues a) ∈ polyPlanWorkingLabels A p D R
  simp only [polyPlanWorkingLabels, Finset.mem_union,
    List.mem_toFinset, List.mem_flatMap, List.mem_map,
    Finset.mem_toList]
  apply Or.inl
  apply Or.inl
  apply Or.inl
  apply Or.inr
  exact ⟨t, ht, a, ha, rfl⟩

/-- The polynomial plan uses every labelled domain also on its own band.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,141–158. -/
theorem polyPlan_own_band_uses (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) :
    ∀ u ∈ (polyPlan A p D R).working.domainUses, ∀ h : u.label.1.val < m,
      ({sign := u.sign, label := u.label, backgroundNode := u.backgroundNode,
        owner := ⟨u.label.1.val, h⟩, region := .band} : PacketDomainUse m) ∈
        (polyPlan A p D R).working.domainUses := by
  intro u hu h
  have houter : u ∈ polyPlanAllUses A p D R := hu
  show _ ∈ polyPlanAllUses A p D R
  simp only [polyPlanAllUses, polyPlanCloseOwnBand] at houter ⊢
  rw [List.mem_append] at houter ⊢
  cases houter with
  | inl hu_inner =>
    apply Or.inr
    refine List.mem_flatMap.mpr ⟨u, hu_inner, ?_⟩
    simp [h]
  | inr hu_flat =>
    obtain ⟨u', hu'_inner, hmem_flat⟩ := List.mem_flatMap.mp hu_flat
    by_cases h' : u'.label.1.val < m
    · simp only [dite_eq_left h', List.mem_singleton] at hmem_flat
      apply Or.inr
      refine List.mem_flatMap.mpr ⟨u', hu'_inner, ?_⟩
      simp only [dite_eq_left h', List.mem_singleton]
      subst hmem_flat
      rfl
    · simp only [dite_eq_right h', List.not_mem_nil] at hmem_flat

-- Output truncation cutoffs depend only on the request budget, never on the
-- tree (cutoff is `max 0 budget + 1` by construction). Cutoff agreement with
-- input/ambient plans therefore reduces to their cutoffs being budget-derived
-- in the same house style.
theorem polyPlan_truncation_cutoff (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (polyPlan A p D R).working.transitions) :
    ((polyPlan A p D R).truncation t ht).cutoff = max 0 t.budget + 1 := rfl

-- Full input refinement: every input working is refined by the output
-- working (tests/evaluations transport down forgetfully). Joins match via
-- each input availability's initial_joins equality.
theorem polyPlanRefinesInput (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) (i : Fin s) :
    ((A.data i).plan R).working.Refines (polyPlan A p D R).working := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact polyPlanLabels_input A p D R i
  · have hJ : ((A.data i).plan R).working.retainedJoins = R.retainedJoins :=
      (A.data i).availability.initial_joins R
    rw [hJ]
    exact Finset.Subset.rfl
  · exact polyPlanDerivatives_input A D R i
  · intro u hu
    exact polyPlanUses_input A p D R i u hu
  · exact polyPlanSideWeight_ge_input A D R i
  · intro j
    exact polyPlanEpsilon_le_input A D R i j
  · intro t ht
    exact polyPlanTransitions_input A D R i t ht
  · exact polyPlanNormalizations_input A D R i
  · exact polyPlanJetOrder_input A D R i
  · exact polyPlanTaylorOrder_input A D R i
  · exact polyPlanBackstep_ge_input A D R i
  · exact OrdinaryRoom.smaller_subset_larger
      (polyWorkingOrdinary A D R) |>.trans
      (polyWorkingOrdinary_larger_input A D R i)
  · exact (polyWorkingOrdinary_larger_input A D R i).trans
      (OrdinaryRoom.smaller_subset_larger
        (((A.data i).plan R).working.ordinary))
  · exact fun U h => List.mem_append_right _ (List.mem_append_right _
      (requirements_mem_flatten_ofFn _ i U h))

-- Full ambient refinement: the ambient working is refined by the output
-- working (background-side transport). Joins match via ambient initial_joins.
theorem polyPlanRefinesAmbient (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) :
    (D.plan R).working.Refines (polyPlan A p D R).working := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact polyPlanLabels_ambient A p D R
  · have hJ : (D.plan R).working.retainedJoins = R.retainedJoins :=
      D.availability.initial_joins R
    rw [hJ]
    exact Finset.Subset.rfl
  · exact polyPlanDerivatives_ambient A D R
  · intro u hu
    exact polyPlanUses_ambient A p D R u hu
  · exact polyPlanSideWeight_ge_ambient A D R
  · intro j
    exact polyPlanEpsilon_le_ambient A D R j
  · intro t ht
    exact polyPlanTransitions_ambient A D R t ht
  · exact polyPlanNormalizations_ambient A D R
  · exact polyPlanJetOrder_ambient A D R
  · exact polyPlanTaylorOrder_ambient A D R
  · exact polyPlanBackstep_ge_ambient A D R
  · exact OrdinaryRoom.smaller_subset_larger
      (polyWorkingOrdinary A D R) |>.trans
      (polyWorkingOrdinary_larger_ambient A D R)
  · exact (polyWorkingOrdinary_larger_ambient A D R).trans
      (OrdinaryRoom.smaller_subset_larger
        ((D.plan R).working.ordinary))
  · exact fun _ h => List.mem_append_right _ (List.mem_append_left _ h)

-- Tail regime for the polynomial output core via the ambient regime.
-- Points eventually land in the shrunk intersection; flags shift by tails.
def polyRegime (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) : PacketRegimeWitness (polyPacketCore A p) := by
  have hEvent : ∀ᶠ q in atTop,
      (fun j => D.regime.point q (Fin.castAdd k j)) ∈ polyOrdinaryDomain A :=
    D.regime.ordinary_converges.eventually
      ((polyOrdinaryDomain_open A).mem_nhds (polyOrdinaryDomain_contains A))
  have hEx : ∃ N, ∀ q, N ≤ q →
      (fun j => D.regime.point q (Fin.castAdd k j)) ∈ polyOrdinaryDomain A :=
    eventually_atTop.mp hEvent
  let N := Classical.choose hEx
  have hN : ∀ q, N ≤ q →
      (fun j => D.regime.point q (Fin.castAdd k j)) ∈ polyOrdinaryDomain A :=
    Classical.choose_spec hEx
  have htail : Tendsto (fun q : ℕ => q + N) atTop atTop :=
    tendsto_atTop.mpr fun Q => eventually_atTop.mpr ⟨Q, fun q hq => by omega⟩
  refine
    { point := fun q => D.regime.point (q + N)
      admissible := fun q => ?_
      ordinary_converges := D.regime.ordinary_converges.comp htail
      flag := D.regime.flag.tail N
      flag_saturated := D.regime.flag_saturated.tail N
      flag_scale := fun q i => ?_
      flag_background := fun q i => ?_ }
  · -- Points land in the shrunk intersection via the product structure.
    have hxC : D.regime.point (q + N) ∈ C.realDomain :=
      D.regime.admissible (q + N)
    have hOrd : (fun j => D.regime.point (q + N) (Fin.castAdd k j)) ∈
        polyOrdinaryDomain A := hN (q + N) (Nat.le_add_left N q)
    have hFree : (fun j => D.regime.point (q + N) (Fin.natAdd n j)) ∈
        C.freeDomain := ((C.real_domain_product _).mp hxC).2
    exact ((polyRealDomain_product A _).mpr ⟨hOrd, hFree⟩)
  · show D.regime.flag.scale (q + N) i =
      Real.exp (((polyPacketCore A p).realLogarithm _ _ i).value.re)
    rw [D.regime.flag_scale (q + N) i]
    rfl
  · show D.regime.flag.background (q + N) i =
      (((polyPacketCore A p).realBackground _ _ i).value.re)
    rw [D.regime.flag_background (q + N) i]
    rfl

-- Shrunk larger rooms force real embeddings into the output ordinary domain.
theorem polyOrdinaryRoom (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => ((t j : ℂ))) ∈ (polyPlan A p D R).working.ordinary.larger) :
    t ∈ (polyPacketCore A p).ordinaryDomain := by
  exact polyWorkingOrdinary_mem A D R t ht

/-- Output-core coherence order (ambient order reused). -/
def polyCoherenceOrder (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) : ℕ := D.coherenceOrder

/-- Output coverage descends to input and ambient comparison lists
(needed to feed input/ambient coherences from output families). -/
theorem polyPlanCovers_input (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) (ι : Type)
    (Atests : ControlledPacketTests F b (polyPlan A p D R).working ι)
    (h : Atests.Covers (polyPlan A p D R).comparisons) (i : Fin s) :
    Atests.Covers (((A.data i).plan R).comparisons) := by
  intro e he
  exact h e (polyPlanComparisons_input A D R i e he)

theorem polyPlanCovers_ambient (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b) (ι : Type)
    (Atests : ControlledPacketTests F b (polyPlan A p D R).working ι)
    (h : Atests.Covers (polyPlan A p D R).comparisons) :
    Atests.Covers ((D.plan R).comparisons) := by
  intro e he
  exact h e (polyPlanComparisons_ambient A D R e he)

/-- Jet-equivalent tests share their independent input at the comparison
point (free-path and ordinary-value parts only). Follows the input
comparison in `initialSourceCoherence`; consumed by all output germ lemmas.
Source: `04-calculus.tex:223–229`. -/
theorem polyJetEquivalent_inputEq (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R R' : PacketRequest m n k b) (ι ι' : Type)
    (Atests : ControlledPacketTests F b (polyPlan A p D R).working ι)
    (Atests' : ControlledPacketTests F b (polyPlan A p D R').working ι')
    (i : ι) (i' : ι') (z : ℂ) (N : ℕ)
    (hjet : TestsJetEquivalent N (Atests.test i) (Atests'.test i') z) :
    (Atests.test i).input z = (Atests'.test i').input z := by
  simp only [PacketTest.input, hjet.1, hjet.2.1]

/-- Empty thresholds satisfy the coherence covering conditions for any two
output families (readiness over them is vacuous). Consumed by the output
coherence assembly. -/
theorem polyCoherenceThresholds (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R R' : PacketRequest m n k b) (ι ι' : Type)
    (Atests : ControlledPacketTests F b (polyPlan A p D R).working ι)
    (Atests' : ControlledPacketTests F b (polyPlan A p D R').working ι') :
    ∃ H H' : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ Atests.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ H'.comparisons, ∃ t ∈ Atests'.threshold.comparisons, e.1 = t.1) := by
  refine ⟨⟨[]⟩, ⟨[]⟩, ?_, ?_⟩
  · intro e he
    cases he
  · intro e he
    cases he

/-- Polynomial evaluation preserves germ agreement: if every input
coordinate germ agrees near a point, so does the polynomial combination.
Sums close directly; products close by the fixed-derivative product rule.
Source: `04-calculus.tex:306–310` (product rule for a fixed number of
derivatives; sums are simpler). -/
theorem polyEval_eventuallyEq {d : ℕ} (p : PacketPolynomial s)
    {x : ComplexSpace d} {f g : Fin s → ComplexSpace d → ℂ}
    (h : ∀ i, f i =ᶠ[𝓝 x] g i) :
    (fun y => p.eval (fun i => f i y)) =ᶠ[𝓝 x]
      fun y => p.eval (fun i => g i y) := by
  induction p with
  | constant z => exact Filter.Eventually.of_forall fun _ => rfl
  | input i => exact h i
  | add f g ihf ihg => exact ihf.add ihg
  | mul f g ihf ihg => exact ihf.mul ihg

/-- Cutoff-atom germ agreement, conditional on tag equality: jet-equivalent
tests share their independent input (`polyJetEquivalent_inputEq`), and
same-tag representatives share their germ by overlap
(`RepresentativeAt.same_germ`). The tag-equality premise is
`polyCoherenceTagEq`. Source: `04-calculus.tex:311–312` (cutoff errors
recorded alongside the calculus rules). -/
theorem polyCoherenceCutoffGerm (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R R' : PacketRequest m n k b) (ι ι' : Type)
    (Atests : ControlledPacketTests F b (polyPlan A p D R).working ι)
    (Atests' : ControlledPacketTests F b (polyPlan A p D R').working ι')
    (E : ∀ i, PacketEvaluation (polyPacketCore A p) (Atests.test i))
    (E' : ∀ i', PacketEvaluation (polyPacketCore A p) (Atests'.test i'))
    (H H' : RateThreshold m)
    (hcovers : Atests.Covers (polyPlan A p D R).comparisons)
    (hcovers' : Atests'.Covers (polyPlan A p D R').comparisons)
    (i : ι) (i' : ι') (z : ℂ) (c : (polyPacketCore A p).Cutoff)
    (hle : polyCoherenceOrder A p D ≤ (polyPlan A p D R).working.jetOrder)
    (hle' : polyCoherenceOrder A p D ≤ (polyPlan A p D R').working.jetOrder)
    (hjet : TestsJetEquivalent (polyCoherenceOrder A p D)
      (Atests.test i) (Atests'.test i') z)
    (hlift : (polyPacketCore A p).primitiveLift
        (((PacketAtom.cutoff c).evaluation (E i)).lift) =
      (polyPacketCore A p).primitiveLift
        (((PacketAtom.cutoff c).evaluation (E' i')).lift))
    (htag : (((PacketAtom.cutoff c).evaluation (E i)).lift) =
      (((PacketAtom.cutoff c).evaluation (E' i')).lift))
    (hmem : z ∈ (PacketAtom.cutoff c).domain (E i))
    (hmem' : z ∈ (PacketAtom.cutoff c).domain (E' i'))
    (hread : H.Ready (Atests.test i).path z.re)
    (hread' : H'.Ready (Atests'.test i').path z.re)
    (r : RepresentativeAt (PacketAtom.cutoff c).function
      (((PacketAtom.cutoff c).evaluation (E i)).lift) ((Atests.test i).input z))
    (r' : RepresentativeAt (PacketAtom.cutoff c).function
      (((PacketAtom.cutoff c).evaluation (E' i')).lift)
      ((Atests'.test i').input z)) :
    (PacketAtom.cutoff c).function.value r.representative =ᶠ[𝓝 ((Atests.test i).input z)]
      (PacketAtom.cutoff c).function.value r'.representative := by
  have hinput := polyJetEquivalent_inputEq A p D R R' ι ι' Atests Atests' i i' z _ hjet
  revert r'
  rw [←htag, ←hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'

/-- Background-atom germ agreement, conditional on tag equality: jet-equivalent
tests share their independent input (`polyJetEquivalent_inputEq`), and
same-tag representatives share their germ by overlap
(`RepresentativeAt.same_germ`). The tag-equality premise is
`polyCoherenceTagEq`. Source: `04-calculus.tex:299–304` (logarithmic losses
controlled by fringe narrowing). -/
theorem polyCoherenceBackgroundGerm (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (R R' : PacketRequest m n k b) (ι ι' : Type)
    (Atests : ControlledPacketTests F b (polyPlan A p D R).working ι)
    (Atests' : ControlledPacketTests F b (polyPlan A p D R').working ι')
    (E : ∀ i, PacketEvaluation (polyPacketCore A p) (Atests.test i))
    (E' : ∀ i', PacketEvaluation (polyPacketCore A p) (Atests'.test i'))
    (H H' : RateThreshold m)
    (hcovers : Atests.Covers (polyPlan A p D R).comparisons)
    (hcovers' : Atests'.Covers (polyPlan A p D R').comparisons)
    (i : ι) (i' : ι') (z : ℂ) (sign : Bool) (band node : Fin m)
    (hle : polyCoherenceOrder A p D ≤ (polyPlan A p D R).working.jetOrder)
    (hle' : polyCoherenceOrder A p D ≤ (polyPlan A p D R').working.jetOrder)
    (hjet : TestsJetEquivalent (polyCoherenceOrder A p D)
      (Atests.test i) (Atests'.test i') z)
    (hlift : (polyPacketCore A p).primitiveLift
        (((PacketAtom.background sign band node : PacketAtom (polyPacketCore A p)).evaluation (E i)).lift) =
      (polyPacketCore A p).primitiveLift
        (((PacketAtom.background sign band node : PacketAtom (polyPacketCore A p)).evaluation (E' i')).lift))
    (htag : (((PacketAtom.background sign band node : PacketAtom (polyPacketCore A p)).evaluation
        (E i)).lift) =
      (((PacketAtom.background sign band node : PacketAtom (polyPacketCore A p)).evaluation
        (E' i')).lift))
    (hmem : z ∈ (PacketAtom.background sign band node : PacketAtom (polyPacketCore A p)).domain (E i))
    (hmem' : z ∈ (PacketAtom.background sign band node : PacketAtom (polyPacketCore A p)).domain (E' i'))
    (hread : H.Ready (Atests.test i).path z.re)
    (hread' : H'.Ready (Atests'.test i').path z.re)
    (r : RepresentativeAt (PacketAtom.background sign band node : PacketAtom (polyPacketCore A p)).function
      (((PacketAtom.background sign band node : PacketAtom (polyPacketCore A p)).evaluation (E i)).lift)
      ((Atests.test i).input z))
    (r' : RepresentativeAt (PacketAtom.background sign band node : PacketAtom (polyPacketCore A p)).function
      (((PacketAtom.background sign band node : PacketAtom (polyPacketCore A p)).evaluation (E' i')).lift)
      ((Atests'.test i').input z)) :
    (PacketAtom.background sign band node : PacketAtom (polyPacketCore A p)).function.value
      r.representative =ᶠ[𝓝 ((Atests.test i).input z)]
      (PacketAtom.background sign band node : PacketAtom (polyPacketCore A p)).function.value
        r'.representative := by
  have hinput := polyJetEquivalent_inputEq A p D R R' ι ι' Atests Atests' i i' z _ hjet
  revert r'
  rw [←htag, ←hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'

/-- Logarithm-atom germ agreement, conditional on tag equality: jet-equivalent
tests share their independent input (`polyJetEquivalent_inputEq`), and
same-tag representatives share their germ by overlap
(`RepresentativeAt.same_germ`). The tag-equality premise is
`polyCoherenceTagEq`. Source: `04-calculus.tex:299–304`. -/
theorem polyCoherenceLogarithmGerm (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (R R' : PacketRequest m n k b) (ι ι' : Type)
    (Atests : ControlledPacketTests F b (polyPlan A p D R).working ι)
    (Atests' : ControlledPacketTests F b (polyPlan A p D R').working ι')
    (E : ∀ i, PacketEvaluation (polyPacketCore A p) (Atests.test i))
    (E' : ∀ i', PacketEvaluation (polyPacketCore A p) (Atests'.test i'))
    (H H' : RateThreshold m)
    (hcovers : Atests.Covers (polyPlan A p D R).comparisons)
    (hcovers' : Atests'.Covers (polyPlan A p D R').comparisons)
    (i : ι) (i' : ι') (z : ℂ) (sign : Bool) (band node : Fin m)
    (hle : polyCoherenceOrder A p D ≤ (polyPlan A p D R).working.jetOrder)
    (hle' : polyCoherenceOrder A p D ≤ (polyPlan A p D R').working.jetOrder)
    (hjet : TestsJetEquivalent (polyCoherenceOrder A p D)
      (Atests.test i) (Atests'.test i') z)
    (hlift : (polyPacketCore A p).primitiveLift
        (((PacketAtom.logarithm sign band node : PacketAtom (polyPacketCore A p)).evaluation (E i)).lift) =
      (polyPacketCore A p).primitiveLift
        (((PacketAtom.logarithm sign band node : PacketAtom (polyPacketCore A p)).evaluation (E' i')).lift))
    (htag : (((PacketAtom.logarithm sign band node : PacketAtom (polyPacketCore A p)).evaluation
        (E i)).lift) =
      (((PacketAtom.logarithm sign band node : PacketAtom (polyPacketCore A p)).evaluation
        (E' i')).lift))
    (hmem : z ∈ (PacketAtom.logarithm sign band node : PacketAtom (polyPacketCore A p)).domain (E i))
    (hmem' : z ∈ (PacketAtom.logarithm sign band node : PacketAtom (polyPacketCore A p)).domain (E' i'))
    (hread : H.Ready (Atests.test i).path z.re)
    (hread' : H'.Ready (Atests'.test i').path z.re)
    (r : RepresentativeAt (PacketAtom.logarithm sign band node : PacketAtom (polyPacketCore A p)).function
      (((PacketAtom.logarithm sign band node : PacketAtom (polyPacketCore A p)).evaluation (E i)).lift)
      ((Atests.test i).input z))
    (r' : RepresentativeAt (PacketAtom.logarithm sign band node : PacketAtom (polyPacketCore A p)).function
      (((PacketAtom.logarithm sign band node : PacketAtom (polyPacketCore A p)).evaluation (E' i')).lift)
      ((Atests'.test i').input z)) :
    (PacketAtom.logarithm sign band node : PacketAtom (polyPacketCore A p)).function.value
      r.representative =ᶠ[𝓝 ((Atests.test i).input z)]
      (PacketAtom.logarithm sign band node : PacketAtom (polyPacketCore A p)).function.value
        r'.representative := by
  have hinput := polyJetEquivalent_inputEq A p D R R' ι ι' Atests Atests' i i' z _ hjet
  revert r'
  rw [←htag, ←hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'

/-- Background-raw-atom germ agreement, conditional on tag equality:
jet-equivalent tests share their independent input
(`polyJetEquivalent_inputEq`), and same-tag representatives share their germ
by overlap (`RepresentativeAt.same_germ`). The tag-equality premise is
`polyCoherenceTagEq`. Source: `04-calculus.tex:299–304`. -/
theorem polyCoherenceBackgroundRawGerm (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (R R' : PacketRequest m n k b) (ι ι' : Type)
    (Atests : ControlledPacketTests F b (polyPlan A p D R).working ι)
    (Atests' : ControlledPacketTests F b (polyPlan A p D R').working ι')
    (E : ∀ i, PacketEvaluation (polyPacketCore A p) (Atests.test i))
    (E' : ∀ i', PacketEvaluation (polyPacketCore A p) (Atests'.test i'))
    (H H' : RateThreshold m)
    (hcovers : Atests.Covers (polyPlan A p D R).comparisons)
    (hcovers' : Atests'.Covers (polyPlan A p D R').comparisons)
    (i : ι) (i' : ι') (z : ℂ) (node : Fin m) (sign : Bool)
    (α : PacketLabel m)
    (hle : polyCoherenceOrder A p D ≤ (polyPlan A p D R).working.jetOrder)
    (hle' : polyCoherenceOrder A p D ≤ (polyPlan A p D R').working.jetOrder)
    (hjet : TestsJetEquivalent (polyCoherenceOrder A p D)
      (Atests.test i) (Atests'.test i') z)
    (hlift : (polyPacketCore A p).primitiveLift
        (((PacketAtom.backgroundRaw node sign α : PacketAtom (polyPacketCore A p)).evaluation (E i)).lift) =
      (polyPacketCore A p).primitiveLift
        (((PacketAtom.backgroundRaw node sign α : PacketAtom (polyPacketCore A p)).evaluation (E' i')).lift))
    (htag : (((PacketAtom.backgroundRaw node sign α : PacketAtom (polyPacketCore A p)).evaluation
        (E i)).lift) =
      (((PacketAtom.backgroundRaw node sign α : PacketAtom (polyPacketCore A p)).evaluation
        (E' i')).lift))
    (hmem : z ∈ (PacketAtom.backgroundRaw node sign α : PacketAtom (polyPacketCore A p)).domain (E i))
    (hmem' : z ∈ (PacketAtom.backgroundRaw node sign α : PacketAtom (polyPacketCore A p)).domain (E' i'))
    (hread : H.Ready (Atests.test i).path z.re)
    (hread' : H'.Ready (Atests'.test i').path z.re)
    (r : RepresentativeAt (PacketAtom.backgroundRaw node sign α : PacketAtom (polyPacketCore A p)).function
      (((PacketAtom.backgroundRaw node sign α : PacketAtom (polyPacketCore A p)).evaluation (E i)).lift)
      ((Atests.test i).input z))
    (r' : RepresentativeAt (PacketAtom.backgroundRaw node sign α : PacketAtom (polyPacketCore A p)).function
      (((PacketAtom.backgroundRaw node sign α : PacketAtom (polyPacketCore A p)).evaluation (E' i')).lift)
      ((Atests'.test i').input z)) :
    (PacketAtom.backgroundRaw node sign α : PacketAtom (polyPacketCore A p)).function.value
      r.representative =ᶠ[𝓝 ((Atests.test i).input z)]
      (PacketAtom.backgroundRaw node sign α : PacketAtom (polyPacketCore A p)).function.value
        r'.representative := by
  have hinput := polyJetEquivalent_inputEq A p D R R' ι ι' Atests Atests' i i' z _ hjet
  revert r'
  rw [←htag, ←hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'

/-- Raw-atom germ agreement, conditional on tag equality: jet-equivalent
tests share their independent input (`polyJetEquivalent_inputEq`), and
same-tag representatives of the output raw function share their germ by
overlap (`RepresentativeAt.same_germ`), with no input-side argument needed
once tags match (the polynomial germ algebra `polyEval_eventuallyEq` is
available for input-side routes). The tag-equality premise is
`polyCoherenceTagEq`. Source: `04-calculus.tex:291–310` (product rule on a
common fringe; sums are simpler). -/
theorem polyCoherenceRawGerm (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C)
    (R R' : PacketRequest m n k b) (ι ι' : Type)
    (Atests : ControlledPacketTests F b (polyPlan A p D R).working ι)
    (Atests' : ControlledPacketTests F b (polyPlan A p D R').working ι')
    (E : ∀ i, PacketEvaluation (polyPacketCore A p) (Atests.test i))
    (E' : ∀ i', PacketEvaluation (polyPacketCore A p) (Atests'.test i'))
    (H H' : RateThreshold m)
    (hcovers : Atests.Covers (polyPlan A p D R).comparisons)
    (hcovers' : Atests'.Covers (polyPlan A p D R').comparisons)
    (i : ι) (i' : ι') (z : ℂ) (sign : Bool) (α : PacketLabel m)
    (hle : polyCoherenceOrder A p D ≤ (polyPlan A p D R).working.jetOrder)
    (hle' : polyCoherenceOrder A p D ≤ (polyPlan A p D R').working.jetOrder)
    (hjet : TestsJetEquivalent (polyCoherenceOrder A p D)
      (Atests.test i) (Atests'.test i') z)
    (hlift : (polyPacketCore A p).primitiveLift
        (((PacketAtom.raw sign α : PacketAtom (polyPacketCore A p)).evaluation (E i)).lift) =
      (polyPacketCore A p).primitiveLift
        (((PacketAtom.raw sign α : PacketAtom (polyPacketCore A p)).evaluation (E' i')).lift))
    (htag : (((PacketAtom.raw sign α : PacketAtom (polyPacketCore A p)).evaluation
        (E i)).lift) =
      (((PacketAtom.raw sign α : PacketAtom (polyPacketCore A p)).evaluation
        (E' i')).lift))
    (hmem : z ∈ (PacketAtom.raw sign α : PacketAtom (polyPacketCore A p)).domain (E i))
    (hmem' : z ∈ (PacketAtom.raw sign α : PacketAtom (polyPacketCore A p)).domain (E' i'))
    (hread : H.Ready (Atests.test i).path z.re)
    (hread' : H'.Ready (Atests'.test i').path z.re)
    (r : RepresentativeAt (PacketAtom.raw sign α : PacketAtom (polyPacketCore A p)).function
      (((PacketAtom.raw sign α : PacketAtom (polyPacketCore A p)).evaluation (E i)).lift)
      ((Atests.test i).input z))
    (r' : RepresentativeAt (PacketAtom.raw sign α : PacketAtom (polyPacketCore A p)).function
      (((PacketAtom.raw sign α : PacketAtom (polyPacketCore A p)).evaluation (E' i')).lift)
      ((Atests'.test i').input z)) :
    (PacketAtom.raw sign α : PacketAtom (polyPacketCore A p)).function.value
      r.representative =ᶠ[𝓝 ((Atests.test i).input z)]
      (PacketAtom.raw sign α : PacketAtom (polyPacketCore A p)).function.value r'.representative := by
  have hinput := polyJetEquivalent_inputEq A p D R R' ι ι' Atests Atests' i i' z _ hjet
  revert r'
  rw [←htag, ←hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'

/-- Output background evaluations reuse the ambient history evaluations
(the background functions are shared definitionally). -/
def polyAvailabilityBackgroundReuse (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (sign : Bool) (j l : Fin m) :
    LiftedEvaluation ((polyPacketCore A p).background sign j l)
      (((W.state h).family.test u).geometry.room sign j).domain
      (((W.state h).family.test u).input) :=
  ((W.state h).evaluation u).background sign j l

/-- Output logarithm evaluations reuse the ambient history evaluations. -/
def polyAvailabilityLogarithmReuse (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (sign : Bool) (j l : Fin m) :
    LiftedEvaluation ((polyPacketCore A p).logarithm sign j l)
      (((W.state h).family.test u).geometry.room sign j).domain
      (((W.state h).family.test u).input) :=
  ((W.state h).evaluation u).logarithm sign j l

/-- Output background-raw evaluations reuse the ambient history evaluations. -/
def polyAvailabilityBackgroundRawReuse (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (l : Fin m) (sign : Bool) (α : PacketLabel m) :
    LiftedEvaluation ((polyPacketCore A p).backgroundAtlas l |>.raw sign α)
      (((W.state h).evaluation u).backgroundRawDomain l sign α)
      (((W.state h).family.test u).input) :=
  ((W.state h).evaluation u).backgroundRaw l sign α

/-- Output cutoff evaluations reuse the ambient history evaluations. -/
def polyAvailabilityCutoffReuse (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (c : (polyPacketCore A p).Cutoff) :
    LiftedEvaluation ((polyPacketCore A p).cutoff c)
      (((W.state h).evaluation u).cutoffDomain c)
      (((W.state h).family.test u).input) :=
  ((W.state h).evaluation u).cutoff c

/-- Output lifts reuse the ambient history lifts. -/
def polyAvailabilityLiftReuse (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (sign : Bool) (j : Fin m) : Tag :=
  ((W.state h).evaluation u).lift sign j

/-- Reused lifts keep the root identification. -/
theorem polyAvailabilityRootLiftsReuse (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit) :
    polyAvailabilityLiftReuse A p D W h u true C.firstBand =
      polyAvailabilityLiftReuse A p D W h u false C.firstBand := by
  exact ((W.state h).evaluation u).root_lifts

/-- Reused background evaluations keep the determination identity. -/
theorem polyAvailabilityBackgroundIdentityReuse (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (sign : Bool) (j l : Fin m) (z : ℂ)
    (hz : z ∈ (((W.state h).family.test u).geometry.room sign j).domain) :
    (polyAvailabilityBackgroundReuse A p D W h u sign j l).jet [] z =
      ((((W.state h).family.test u).geometry.determination sign j).background z l) := by
  exact ((W.state h).evaluation u).background_identity sign j l z hz

/-- Reused logarithm evaluations keep the determination identity. -/
theorem polyAvailabilityLogarithmIdentityReuse (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (sign : Bool) (j l : Fin m) (z : ℂ)
    (hz : z ∈ (((W.state h).family.test u).geometry.room sign j).domain) :
    (polyAvailabilityLogarithmReuse A p D W h u sign j l).jet [] z =
      ((((W.state h).family.test u).geometry.determination sign j).logarithm l z) := by
  exact ((W.state h).evaluation u).logarithm_identity sign j l z hz

/-- Anchor history data for output availability: a request, its output
targets, chosen independent anchor tests over the output working, and the
anchor index. Histories built from these reach plan workings exactly
(`through_anchors`), which reused ambient histories cannot (their requests
are ambient-plan requests). The anchor evaluations come from the
independent-tests leg; their bounds are the remaining analytic piece. -/
structure PolyAnchorHistory (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) where
  request : PacketRequest m n k b
  targets : PacketTargets (polyPacketCore A p) (polyPlan A p D request).working
  anchorTests : IndependentAnchorTests targets (polyPlan A p D request).comparisons
  index : ℕ

/-- History type for output availability: reused ambient histories plus
anchor histories. States on the left reuse ambient families (re-targeted
evaluations via the output-evaluation hole); states on the right wrap
chosen anchor tests (request matches by construction). -/
def polyAvailabilityHistory (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (W : PacketAvailability C D.plan) : Type :=
  W.History ⊕ PolyAnchorHistory A p D

/-- Unit-indexed family wrapping one anchor test: all family-level data
reuses the anchor family's data at the chosen index. Consumed by anchor
states for `through_anchors`. -/
def polyAnchorUnitFamily (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets (polyPacketCore A p) (polyPlan A p D R).working)
    (I : IndependentAnchorTests T (polyPlan A p D R).comparisons) (q : ℕ) :
    ControlledPacketTests F b (polyPlan A p D R).working Unit where
  test := fun _ => I.family.test q
  ordinary_forward_strip := fun _ => I.family.ordinary_forward_strip q
  ordinary_room_width := fun _ => I.family.ordinary_room_width q
  anchorFloor := I.family.anchorFloor
  anchor_floor := fun _ => I.family.anchor_floor q
  startFloor := I.family.startFloor
  start_floor := fun _ => I.family.start_floor q
  polylogBound := I.family.polylogBound
  polylog_bound := fun _ => I.family.polylog_bound q
  bufferBound := I.family.bufferBound
  buffer_bound := fun _ => I.family.buffer_bound q
  free_rules := fun _ => I.family.free_rules q
  cap_control := I.family.cap_control.reindex (fun _ => q) (fun _ => rfl) (fun _ => le_rfl)
  commonBound := I.family.commonBound
  commonBound_positive := I.family.commonBound_positive
  smallJets := I.family.smallJets
  threshold := I.family.threshold
  logarithm_comparisons := I.family.logarithm_comparisons
  speed_comparisons := I.family.speed_comparisons
  gap_comparisons := I.family.gap_comparisons
  speed_gap_comparisons := I.family.speed_gap_comparisons
  comparisons_diverge := fun _ => I.family.comparisons_diverge q
  ordinary_jet_bound := fun _ => I.family.ordinary_jet_bound q
  positive_jet_small := fun L _ => I.family.positive_jet_small L q
  backgroundControl := fun _ => I.family.backgroundControl q
  background_domain := fun _ => I.family.background_domain q
  background_value := fun _ => I.family.background_value q
  background_reference := fun _ => I.family.background_reference q
  background_bound := fun _ => I.family.background_bound q
  geometry_bound := fun _ => I.family.geometry_bound q
  geometry_error := I.family.geometry_error
  geometry_error_bound := fun _ => I.family.geometry_error_bound q
  individual_return := fun W hW hWb _ => I.family.individual_return W hW hWb q
  ordinary_derivative_taylor := I.family.ordinary_derivative_taylor.restrict (fun _ => q)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => Set.Subset.rfl) le_rfl
  ordinary_room_growth := let ⟨K, hK⟩ := I.family.ordinary_room_growth; ⟨K, fun _ => hK q⟩
  ordinary_room_drift := let ⟨C, hC⟩ := I.family.ordinary_room_drift; ⟨C, fun _ => hC q⟩

/-- Anchor evaluations transport to the unit family definitionally. -/
def polyAnchorUnitEvaluation (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets (polyPacketCore A p) (polyPlan A p D R).working)
    (I : IndependentAnchorTests T (polyPlan A p D R).comparisons) (q : ℕ) :
    ∀ u : Unit, PacketEvaluation (polyPacketCore A p)
      ((polyAnchorUnitFamily A p D R T I q).test u) :=
  fun _ => I.evaluation q

/-- Room domains lie in the ordinary–path intersection (for continuity
restriction and domain design). Mirrors the affine consumer. -/
theorem polyTestBandSource {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    z ∈ T.ordinary.domain ∩ T.path.domain :=
  ⟨(T.room_ordinary_range hz).1, T.geometry.path_domain sign j hz⟩

/-- Use regions lie in their owner room domains (collars and fringes are
subsets of domains by construction). -/
theorem polyTestRegionDomain {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (u : PacketDomainUse m) (z : ℂ)
    (hz : z ∈ match u.region with
      | .band => (T.geometry.room u.sign u.owner).domain
      | .collar => (T.geometry.room u.sign u.owner).collar
      | .fringe => (T.geometry.room u.sign u.owner).fringe) :
    z ∈ (T.geometry.room u.sign u.owner).domain := by
  cases h : u.region with
  | band => simpa only [h] using hz
  | collar =>
    exact (show z ∈ (T.geometry.room u.sign u.owner).collar by
      simpa only [h] using hz).1
  | fringe =>
    exact (show z ∈ (T.geometry.room u.sign u.owner).fringe by
      simpa only [h] using hz).1

/-- Depth lifts for output coverage reuse ambient lifts by band value
(depths below the band count ride the first band). Consumed by the coverage
obligations of `packetEvaluationOfSourceCoverage`. -/
def polyDepthLift (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (W : PacketAvailability C D.plan) (h : W.History)
    (u : Unit) (sign : Bool) (d : Fin (m + 1)) : Tag :=
  if hh : d.val < m then ((W.state h).evaluation u).lift sign ⟨d.val, hh⟩
  else ((W.state h).evaluation u).lift sign C.firstBand

/-- Depth lifts agree at the first-band depth by ambient root lifts. -/
theorem polyDepthLift_root (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (W : PacketAvailability C D.plan) (h : W.History)
    (u : Unit) :
    polyDepthLift A p D W h u true C.firstBand.castSucc =
      polyDepthLift A p D W h u false C.firstBand.castSucc := by
  have hlt : (C.firstBand.castSucc).val < m := C.firstBand.isLt
  have hFB : (⟨(C.firstBand.castSucc).val, hlt⟩ : Fin m) = C.firstBand := by
    apply Fin.ext
    exact rfl
  simp only [polyDepthLift, dif_pos hlt, hFB]
  exact ((W.state h).evaluation u).root_lifts

/-- Depth lifts at band depths are the ambient lifts. -/
theorem polyDepthLift_castSucc (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (W : PacketAvailability C D.plan) (h : W.History)
    (u : Unit) (sign : Bool) (j : Fin m) :
    polyDepthLift A p D W h u sign j.castSucc =
      ((W.state h).evaluation u).lift sign j := by
  have hlt : (j.castSucc).val < m := j.isLt
  have hj : (⟨(j.castSucc).val, hlt⟩ : Fin m) = j := by
    apply Fin.ext
    exact rfl
  simp only [polyDepthLift, dif_pos hlt, hj]

/-- Cutoff lifts for output coverage reuse ambient cutoff lifts. -/
def polyCutoffLift (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (W : PacketAvailability C D.plan) (h : W.History)
    (u : Unit) (c : (polyPacketCore A p).Cutoff) : Tag :=
  (((W.state h).evaluation u).cutoff c).lift

/-- Cutoff coverage reuses ambient cutoff evaluations. -/
theorem polyProducerCutoffCover (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (W : PacketAvailability C D.plan) (h : W.History)
    (u : Unit) (c : (polyPacketCore A p).Cutoff) (z : ℂ)
    (hz : z ∈ (((W.state h).evaluation u).cutoffDomain c)) :
    Nonempty (RepresentativeAt ((polyPacketCore A p).cutoff c)
      (polyCutoffLift A p D W h u c)
      (((W.state h).family.test u).input z)) := by
  obtain ⟨r, _⟩ := (((W.state h).evaluation u).cutoff c).sample_representative hz
  exact ⟨r⟩

/-- Background-atlas coverage reuses ambient background-raw evaluations. -/
theorem polyProducerBackgroundRawCover (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (z : ℂ)
    (hz : z ∈ (((W.state h).evaluation u).backgroundRawDomain l sign ⟨j.castSucc, α⟩)) :
    Nonempty (RepresentativeAt
      (((polyPacketCore A p).backgroundAtlas l).raw sign ⟨j.castSucc, α⟩)
      (polyDepthLift A p D W h u sign j.castSucc)
      (((W.state h).family.test u).input z)) := by
  obtain ⟨r, _⟩ :=
    (((W.state h).evaluation u).backgroundRaw l sign ⟨j.castSucc, α⟩).sample_representative hz
  have hL := (((W.state h).evaluation u).backgroundRaw_lift l sign j α)
  rw [polyDepthLift_castSucc, ←hL]
  exact ⟨r⟩

/-- Background determination values reuse ambient background identities. -/
theorem polyProducerBackgroundValue (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (sign : Bool) (j l : Fin m) (z : ℂ)
    (hz : z ∈ (((W.state h).family.test u).geometry.room sign j).domain)
    (r : RepresentativeAt ((polyPacketCore A p).background sign j l)
      (polyDepthLift A p D W h u sign j.castSucc)
      (((W.state h).family.test u).input z)) :
    r.value =
      ((((W.state h).family.test u).geometry.determination sign j).background z l) := by
  revert r
  rw [polyDepthLift_castSucc]
  intro r
  obtain ⟨ro, hro⟩ :=
    (((W.state h).evaluation u).background sign j l).sample_representative hz
  have hL := (((W.state h).evaluation u).background_lift sign j l)
  revert hro
  revert ro
  rw [hL]
  intro ro hro
  have hEq : r.value = ro.value :=
    (RepresentativeAt.same_germ r ro).eq_of_nhds
  have hro : ro.value =
      (((W.state h).evaluation u).background sign j l).jet [] z :=
    (hro []).symm
  have hjet : (((W.state h).evaluation u).background sign j l).jet [] z =
      ((((W.state h).family.test u).geometry.determination sign j).background z l) :=
    ((W.state h).evaluation u).background_identity sign j l z hz
  exact hEq.trans (hro.trans hjet)

/-- Logarithm coverage reuses ambient logarithm evaluations. -/
theorem polyProducerLogarithmCover (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (sign : Bool) (j l : Fin m) (z : ℂ)
    (hz : z ∈ (((W.state h).family.test u).geometry.room sign j).domain) :
    Nonempty (RepresentativeAt ((polyPacketCore A p).logarithm sign j l)
      (polyDepthLift A p D W h u sign j.castSucc)
      (((W.state h).family.test u).input z)) := by
  obtain ⟨r, _⟩ :=
    (((W.state h).evaluation u).logarithm sign j l).sample_representative hz
  have hL := (((W.state h).evaluation u).logarithm_lift sign j l)
  rw [polyDepthLift_castSucc, ←hL]
  exact ⟨r⟩

/-- Logarithm determination values reuse ambient logarithm identities. -/
theorem polyProducerLogarithmValue (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (sign : Bool) (j l : Fin m) (z : ℂ)
    (hz : z ∈ (((W.state h).family.test u).geometry.room sign j).domain)
    (r : RepresentativeAt ((polyPacketCore A p).logarithm sign j l)
      (polyDepthLift A p D W h u sign j.castSucc)
      (((W.state h).family.test u).input z)) :
    r.value =
      ((((W.state h).family.test u).geometry.determination sign j).logarithm l z) := by
  revert r
  rw [polyDepthLift_castSucc]
  intro r
  obtain ⟨ro, hro⟩ :=
    (((W.state h).evaluation u).logarithm sign j l).sample_representative hz
  have hL := (((W.state h).evaluation u).logarithm_lift sign j l)
  revert hro
  revert ro
  rw [hL]
  intro ro hro
  have hEq : r.value = ro.value :=
    (RepresentativeAt.same_germ r ro).eq_of_nhds
  have hro : ro.value =
      (((W.state h).evaluation u).logarithm sign j l).jet [] z :=
    (hro []).symm
  have hjet : (((W.state h).evaluation u).logarithm sign j l).jet [] z =
      ((((W.state h).family.test u).geometry.determination sign j).logarithm l z) :=
    ((W.state h).evaluation u).logarithm_identity sign j l z hz
  exact hEq.trans (hro.trans hjet)

/-- Constant-case raw coverage: per-input representatives at a common lift
bundle to a constant-raw representative (values ignore representatives). -/
theorem polyRawCoverConst (A : PacketTuple C s) (z : ℂ) (sign : Bool)
    (α : PacketLabel m) (lift : Tag) (x : ComplexSpace (n + k))
    (base : ∀ i, ∃ r : ((A.core i).raw sign α).Representative,
      ((A.core i).raw sign α).tag r = lift ∧
      x ∈ ((A.core i).raw sign α).domain r) :
    Nonempty (RepresentativeAt
      ((polyRawFamily A (PacketPolynomial.constant z)).raw sign α) lift x) := by
  choose rep hrep using base
  refine ⟨⟨⟨lift, rep, fun j => (hrep j).1⟩, ?_, rfl⟩⟩
  show x ∈ ⋂ j, ((A.core j).raw sign α).domain (rep j)
  exact Set.mem_iInter.mpr fun j => (hrep j).2

/-- Input-case raw coverage: same bundling through uniform evaluation
representatives. -/
theorem polyRawCoverInput (A : PacketTuple C s) (i : Fin s) (sign : Bool)
    (α : PacketLabel m) (lift : Tag) (x : ComplexSpace (n + k))
    (base : ∀ j, ∃ r : ((A.core j).raw sign α).Representative,
      ((A.core j).raw sign α).tag r = lift ∧
      x ∈ ((A.core j).raw sign α).domain r) :
    Nonempty (RepresentativeAt
      ((polyRawFamily A (PacketPolynomial.input i)).raw sign α) lift x) := by
  choose rep hrep using base
  refine ⟨⟨⟨lift, rep, fun j => (hrep j).1⟩, ?_, rfl⟩⟩
  show x ∈ ⋂ j, ((A.core j).raw sign α).domain (rep j)
  exact Set.mem_iInter.mpr fun j => (hrep j).2

/-- Add-case raw coverage: representatives from both sides bundle through
the common-lift sum. -/
theorem polyRawCoverAdd (A : PacketTuple C s) (f g : PacketPolynomial s)
    (sign : Bool) (α : PacketLabel m) (lift : Tag) (x : ComplexSpace (n + k))
    (hrepf : ∃ r : ((polyRawFamily A f).raw sign α).Representative,
      ((polyRawFamily A f).raw sign α).tag r = lift ∧
      x ∈ ((polyRawFamily A f).raw sign α).domain r)
    (hrepg : ∃ r : ((polyRawFamily A g).raw sign α).Representative,
      ((polyRawFamily A g).raw sign α).tag r = lift ∧
      x ∈ ((polyRawFamily A g).raw sign α).domain r) :
    Nonempty (RepresentativeAt
      ((polyRawFamily A (PacketPolynomial.add f g)).raw sign α) lift x) := by
  obtain ⟨rf, htagf, hmemf⟩ := hrepf
  obtain ⟨rg, htagg, hmemg⟩ := hrepg
  refine ⟨⟨⟨lift, rf, rg, htagf, htagg⟩, ?_, rfl⟩⟩
  show x ∈ ((polyRawFamily A f).raw sign α).domain rf ∩
    ((polyRawFamily A g).raw sign α).domain rg
  exact ⟨hmemf, hmemg⟩

/-- Mul-case raw coverage: representatives on all fiber labels bundle
through the raw product representative. -/
theorem polyRawCoverMul (A : PacketTuple C s) (f g : PacketPolynomial s)
    (sign : Bool) (α : PacketLabel m) (lift : Tag) (x : ComplexSpace (n + k))
    (left : ∀ β : PacketLabel m, ∃ r : ((polyRawFamily A f).raw sign β).Representative,
      ((polyRawFamily A f).raw sign β).tag r = lift ∧
      x ∈ ((polyRawFamily A f).raw sign β).domain r)
    (right : ∀ γ : PacketLabel m, ∃ r : ((polyRawFamily A g).raw sign γ).Representative,
      ((polyRawFamily A g).raw sign γ).tag r = lift ∧
      x ∈ ((polyRawFamily A g).raw sign γ).domain r) :
    Nonempty (RepresentativeAt
      ((polyRawFamily A (PacketPolynomial.mul f g)).raw sign α) lift x) := by
  show Nonempty (RepresentativeAt
    (liftedRawProduct (polyRawFamily A f) (polyRawFamily A g) sign α.1 α.2) lift x)
  refine ⟨?_⟩
  apply rawProductRepresentativeAt
  · intro p
    exact ⟨(left ⟨α.1, p.val.1⟩).choose,
      ((left ⟨α.1, p.val.1⟩).choose_spec).2,
      ((left ⟨α.1, p.val.1⟩).choose_spec).1⟩
  · intro p
    exact ⟨(right ⟨α.1, p.val.2⟩).choose,
      ((right ⟨α.1, p.val.2⟩).choose_spec).2,
      ((right ⟨α.1, p.val.2⟩).choose_spec).1⟩

/-- Raw coverage at all labels by recursion: constant/input by bundling,
sums and products from the induction hypotheses (products need the fiber
labels, hence all-label generality). -/
theorem polyRawCoverageAll (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) (α : PacketLabel m) (lift : Tag) (x : ComplexSpace (n + k))
    (base : ∀ (β : PacketLabel m) (i),
      ∃ r : ((A.core i).raw sign β).Representative,
      ((A.core i).raw sign β).tag r = lift ∧
      x ∈ ((A.core i).raw sign β).domain r) :
    Nonempty (RepresentativeAt ((polyPacketCore A p).raw sign α) lift x) := by
  induction p generalizing α with
  | constant z => exact polyRawCoverConst A z sign α lift x (base α)
  | input i => exact polyRawCoverInput A i sign α lift x (base α)
  | add f g ihf ihg =>
    obtain ⟨rf⟩ := ihf α
    obtain ⟨rg⟩ := ihg α
    have hf : ∃ r : ((polyRawFamily A f).raw sign α).Representative,
        ((polyRawFamily A f).raw sign α).tag r = lift ∧
        x ∈ ((polyRawFamily A f).raw sign α).domain r :=
      ⟨rf.representative, rf.same_lift, rf.contains⟩
    have hg : ∃ r : ((polyRawFamily A g).raw sign α).Representative,
        ((polyRawFamily A g).raw sign α).tag r = lift ∧
        x ∈ ((polyRawFamily A g).raw sign α).domain r :=
      ⟨rg.representative, rg.same_lift, rg.contains⟩
    obtain ⟨rAdd⟩ := polyRawCoverAdd A f g sign α lift x hf hg
    exact ⟨⟨rAdd.representative, rAdd.contains, rAdd.same_lift⟩⟩
  | mul f g ihf ihg =>
    have left : ∀ β : PacketLabel m,
        ∃ r : ((polyRawFamily A f).raw sign β).Representative,
        ((polyRawFamily A f).raw sign β).tag r = lift ∧
        x ∈ ((polyRawFamily A f).raw sign β).domain r := by
      intro β
      obtain ⟨rβ⟩ := ihf β
      exact ⟨rβ.representative, rβ.same_lift, rβ.contains⟩
    have right : ∀ γ : PacketLabel m,
        ∃ r : ((polyRawFamily A g).raw sign γ).Representative,
        ((polyRawFamily A g).raw sign γ).tag r = lift ∧
        x ∈ ((polyRawFamily A g).raw sign γ).domain r := by
      intro γ
      obtain ⟨rγ⟩ := ihg γ
      exact ⟨rγ.representative, rγ.same_lift, rγ.contains⟩
    obtain ⟨rMul⟩ := polyRawCoverMul A f g sign α lift x left right
    exact ⟨⟨rMul.representative, rMul.contains, rMul.same_lift⟩⟩

/-- Raw coverage leaf: per-input representatives at a common lift (at every
label, since products descend to fiber labels) bundle to an output raw
representative. The per-input base is an external coverage obligation.
Consumed by the producer's raw-coverage input. -/
theorem polyRawCoverageLeaf (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) (α : PacketLabel m) (lift : Tag) (x : ComplexSpace (n + k))
    (base : ∀ (β : PacketLabel m) (i),
      ∃ r : ((A.core i).raw sign β).Representative,
      ((A.core i).raw sign β).tag r = lift ∧
      x ∈ ((A.core i).raw sign β).domain r) :
    Nonempty (RepresentativeAt ((polyPacketCore A p).raw sign α) lift x) :=
  polyRawCoverageAll A p sign α lift x base

/-- Producer source domain: the ordinary–path intersection (covers every
band room via bandSource, hence every use region). Open and continuous by
construction; coverage stays external. -/
def polyProducerDomain (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (W : PacketAvailability C D.plan) (h : W.History)
    (u : Unit) : Set ℂ :=
  (((W.state h).family.test u).ordinary.domain ∩
    (((W.state h).family.test u).path.domain))

/-- Producer domains are open. -/
theorem polyProducerDomain_open (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (W : PacketAvailability C D.plan) (h : W.History)
    (u : Unit) : IsOpen (polyProducerDomain A p D W h u) := by
  unfold polyProducerDomain
  exact (((W.state h).family.test u).ordinary.domain_open.inter
    (((W.state h).family.test u).path.domain_open))

/-- Inputs are continuous on producer domains. -/
theorem polyProducerDomain_continuous (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit) :
    ContinuousOn (((W.state h).family.test u).input)
      (polyProducerDomain A p D W h u) :=
  (((W.state h).family.test u).input_continuousOn)

/-- Requested band rooms lie in producer domains. -/
theorem polyProducerRequestedBand (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hlabel : (sign, ⟨j.castSucc, α⟩) ∈ ((W.state h).request).labels) :
    (((W.state h).family.test u).geometry.room sign j).domain ⊆
      polyProducerDomain A p D W h u := by
  intro z hz
  exact polyTestBandSource _ _ _ _ hz

/-- Use regions lie in producer domains. -/
theorem polyProducerRegionSubset (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (W : PacketAvailability C D.plan) (h : W.History)
    (u : Unit) (v : PacketDomainUse m) :
    (match v.region with
      | .band => (((W.state h).family.test u).geometry.room v.sign v.owner).domain
      | .collar => (((W.state h).family.test u).geometry.room v.sign v.owner).collar
      | .fringe => (((W.state h).family.test u).geometry.room v.sign v.owner).fringe) ⊆
      polyProducerDomain A p D W h u := by
  intro z hz
  have hroom := polyTestRegionDomain _ _ _ hz
  exact polyTestBandSource _ _ _ _ hroom

/-- Requested domains lie in producer domains (background uses share the
same domain choice). -/
theorem polyProducerRequestedDomains (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (v : PacketDomainUse m) (hv : v ∈ ((W.state h).request).domainUses) :
    match v.backgroundNode with
    | none => (match v.region with
      | .band => (((W.state h).family.test u).geometry.room v.sign v.owner).domain
      | .collar => (((W.state h).family.test u).geometry.room v.sign v.owner).collar
      | .fringe => (((W.state h).family.test u).geometry.room v.sign v.owner).fringe) ⊆
      polyProducerDomain A p D W h u
    | some _ => (match v.region with
      | .band => (((W.state h).family.test u).geometry.room v.sign v.owner).domain
      | .collar => (((W.state h).family.test u).geometry.room v.sign v.owner).collar
      | .fringe => (((W.state h).family.test u).geometry.room v.sign v.owner).fringe) ⊆
      polyProducerDomain A p D W h u := by
  cases hbn : v.backgroundNode
  · exact polyProducerRegionSubset A p D W h u v
  · exact polyProducerRegionSubset A p D W h u v

/-- Background zero prefixes lie in producer domains. -/
theorem polyProducerBackgroundZeroPrefix (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (l : Fin m) (sign : Bool) (j : Fin m) :
    (((W.state h).family.test u).geometry.room sign j).domain ⊆
      polyProducerDomain A p D W h u := by
  intro z hz
  exact polyTestBandSource _ _ _ _ hz

/-- Inputs are continuous on band rooms (for the producer's band input). -/
theorem polyProducerContinuousBand (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (W : PacketAvailability C D.plan) (h : W.History) (u : Unit)
    (sign : Bool) (j : Fin m) :
    ContinuousOn (((W.state h).family.test u).input)
      ((((W.state h).family.test u).geometry.room sign j).domain) :=
  ((((W.state h).family.test u).input_continuousOn).mono
    (fun z hz => polyTestBandSource _ _ _ _ hz))

/-- Exact source requirements at one raw prefix. Products ask only for
sources in the finite reachable collision fiber, recursively down the
polynomial. Every source remains at the retained output depth.
Source: 04-calculus.tex:245–268,280–313. -/
def polyRawSourceCoverage (A : PacketTuple C s) (sign : Bool)
    (lift : Tag) (x : ComplexSpace (n + k)) :
    PacketPolynomial s → PacketLabel m → Prop
  | .constant _, α => ∀ i, Nonempty (RepresentativeAt ((A.core i).raw sign α) lift x)
  | .input _, α => ∀ i, Nonempty (RepresentativeAt ((A.core i).raw sign α) lift x)
  | .add f g, α =>
      polyRawSourceCoverage A sign lift x f α ∧ polyRawSourceCoverage A sign lift x g α
  | .mul f g, α => ∀ q : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign α.1 α.2,
      polyRawSourceCoverage A sign lift x f ⟨α.1, q.val.1⟩ ∧
        polyRawSourceCoverage A sign lift x g ⟨α.1, q.val.2⟩

/-- The recursive finite source requirements characterize the actual output
representatives exactly. No coverage at unrelated labels is required.
Source: 04-calculus.tex:245–268,280–313. -/
theorem polyRawSourceCoverage_iff (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) (α : PacketLabel m) (lift : Tag) (x : ComplexSpace (n + k)) :
    polyRawSourceCoverage A sign lift x p α ↔
      Nonempty (RepresentativeAt ((polyRawFamily A p).raw sign α) lift x) := by
  induction p generalizing α with
  | constant c =>
    constructor
    · intro h
      apply polyRawCoverConst A c sign α lift x
      intro i
      obtain ⟨r⟩ := h i
      exact ⟨r.representative, r.same_lift, r.contains⟩
    · rintro ⟨r⟩ i
      have hx0 : x ∈ polyRawDomain A sign α r.representative := r.contains
      have hx : ∀ j, x ∈ ((A.core j).raw sign α).domain (r.representative.rep j) := by
        simpa only [polyRawDomain, Set.mem_iInter] using hx0
      exact ⟨r.representative.rep i, hx i,
        (r.representative.coherent i).trans r.same_lift⟩
  | input e =>
    constructor
    · intro h
      apply polyRawCoverInput A e sign α lift x
      intro i
      obtain ⟨r⟩ := h i
      exact ⟨r.representative, r.same_lift, r.contains⟩
    · rintro ⟨r⟩ i
      have hx0 : x ∈ polyRawDomain A sign α r.representative := r.contains
      have hx : ∀ j, x ∈ ((A.core j).raw sign α).domain (r.representative.rep j) := by
        simpa only [polyRawDomain, Set.mem_iInter] using hx0
      exact ⟨r.representative.rep i, hx i,
        (r.representative.coherent i).trans r.same_lift⟩
  | add f g ihf ihg =>
    constructor
    · rintro ⟨hf, hg⟩
      obtain ⟨rf⟩ := (ihf α).mp hf
      obtain ⟨rg⟩ := (ihg α).mp hg
      exact polyRawCoverAdd A f g sign α lift x
        ⟨rf.representative, rf.same_lift, rf.contains⟩
        ⟨rg.representative, rg.same_lift, rg.contains⟩
    · rintro ⟨r⟩
      have hx : x ∈ ((polyRawFamily A f).raw sign α).domain r.representative.repF ∧
          x ∈ ((polyRawFamily A g).raw sign α).domain r.representative.repG := r.contains
      exact ⟨(ihf α).mpr ⟨r.representative.repF, hx.1,
          r.representative.coherentF.trans r.same_lift⟩,
        (ihg α).mpr ⟨r.representative.repG, hx.2,
          r.representative.coherentG.trans r.same_lift⟩⟩
  | mul f g ihf ihg =>
    constructor
    · intro h
      refine ⟨rawProductRepresentativeAt (polyRawFamily A f) (polyRawFamily A g)
        sign α.1 α.2 lift x ?_ ?_⟩
      · intro q
        exact ((ihf ⟨α.1, q.val.1⟩).mp (h q).1).some
      · intro q
        exact ((ihg ⟨α.1, q.val.2⟩).mp (h q).2).some
    · rintro ⟨r⟩ q
      have hx := (r.representative.mem_domain x).mp r.contains q
      exact ⟨(ihf ⟨α.1, q.val.1⟩).mpr
          ⟨r.representative.left q, hx.1,
            (r.representative.left_lift q).trans r.same_lift⟩,
        (ihg ⟨α.1, q.val.2⟩).mpr
          ⟨r.representative.right q, hx.2,
            (r.representative.right_lift q).trans r.same_lift⟩⟩

/-- A raw prefix is evaluated only where the actual original finite source
fiber has representatives at the retained determination. Unrequested
prefixes impose no room inclusion. Source: 04-calculus.tex:95–127,245–313. -/
def polyRawCoveredDomain (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (depthLift : Bool → Fin (m + 1) → Tag) (sign : Bool) (α : PacketLabel m) : Set ℂ :=
  {z | z ∈ T.ordinary.domain ∩ T.path.domain ∧
    polyRawSourceCoverage A sign (depthLift sign α.1) (T.input z) p α}

/-- The finite source domain is open because its matching original
representatives have open domains. Source: 04-calculus.tex:95–127,245–313. -/
theorem polyRawCoveredDomain_open (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (depthLift : Bool → Fin (m + 1) → Tag) (sign : Bool) (α : PacketLabel m) :
    IsOpen (polyRawCoveredDomain A p T depthLift sign α) := by
  have h := sourceCoverageDomain_open ((polyRawFamily A p).raw sign α)
    (T.ordinary.domain ∩ T.path.domain)
    (T.ordinary.domain_open.inter T.path.domain_open) T.input T.input_continuousOn
    (depthLift sign α.1)
  simpa only [polyRawCoveredDomain, polyRawSourceCoverage_iff] using h

/-- Independent inputs remain continuous on the actual source subdomains.
Source: 04-calculus.tex:95–127. -/
theorem polyRawCoveredDomain_continuous (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (depthLift : Bool → Fin (m + 1) → Tag) (sign : Bool) (α : PacketLabel m) :
    ContinuousOn T.input (polyRawCoveredDomain A p T depthLift sign α) :=
  T.input_continuousOn.mono fun _ hz => hz.1

/-- Coverage is required only on the finite requested band and use regions.
The raw domain itself is the actual finite intersection of original source
rooms at matching determinations. Source: 04-calculus.tex:95–127,291–313. -/
structure PolyRequestedRawCoverage (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (depthLift : Bool → Fin (m + 1) → Tag) : Prop where
  band : ∀ sign (j : Fin m) (α : Space j.val),
    (sign, ⟨j.castSucc, α⟩) ∈ R.labels → ∀ z ∈ (T.geometry.room sign j).domain,
      polyRawSourceCoverage A sign (depthLift sign j.castSucc) (T.input z) p ⟨j.castSucc, α⟩
  use : ∀ v ∈ R.domainUses, v.backgroundNode = none →
    (v.owner.val = v.label.1.val ∨
      (v.owner.val + 1 = v.label.1.val ∧ v.region = .fringe) ∨
      v.label.1.val = m) →
    ∀ z ∈ (match v.region with
      | .band => (T.geometry.room v.sign v.owner).domain
      | .collar => (T.geometry.room v.sign v.owner).collar
      | .fringe => (T.geometry.room v.sign v.owner).fringe),
      polyRawSourceCoverage A v.sign (depthLift v.sign v.label.1) (T.input z) p v.label

/-- New polynomial raw coverage extends an original source evaluation,
retaining its background, logarithm and cutoff evaluations on their actual
domains. Only the new raw functions require new representative coverage.
Source: 04-calculus.tex:245–313. -/
def polyEvaluationOfSourceCoverage (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T)
    (domain : Bool → PacketLabel m → Set ℂ)
    (domain_open : ∀ sign α, IsOpen (domain sign α))
    (continuous : ∀ sign α, ContinuousOn T.input (domain sign α))
    (depthLift : Bool → Fin (m + 1) → Tag)
    (bandLift : ∀ sign j, depthLift sign j.castSucc = E.lift sign j)
    (terminal_eq : ∀ sign, depthLift sign (Fin.last m) = E.terminalLift sign)
    (rawCoverage : ∀ sign α z, z ∈ domain sign α →
      Nonempty (RepresentativeAt ((polyPacketCore A p).raw sign α)
        (depthLift sign α.1) (T.input z)))
    (requestedBand : ∀ sign (j : Fin m) (α : Space j.val),
      (sign, ⟨j.castSucc, α⟩) ∈ R.labels →
      (T.geometry.room sign j).domain ⊆ domain sign ⟨j.castSucc, α⟩)
    (requestedMain : ∀ v ∈ R.domainUses, v.backgroundNode = none →
      (v.owner.val = v.label.1.val ∨
        (v.owner.val + 1 = v.label.1.val ∧ v.region = .fringe) ∨
        v.label.1.val = m) →
      (match v.region with
        | .band => (T.geometry.room v.sign v.owner).domain
        | .collar => (T.geometry.room v.sign v.owner).collar
        | .fringe => (T.geometry.room v.sign v.owner).fringe) ⊆ domain v.sign v.label) :
    PacketEvaluation (polyPacketCore A p) T :=
  { E with
    domain := domain
    domain_open := domain_open
    raw := fun sign α => ((polyPacketCore A p).raw sign α).evaluationOfPointCoverage
      (domain sign α) (domain_open sign α) T.input (continuous sign α)
      (depthLift sign α.1) (rawCoverage sign α)
    requested_band := fun sign j α hl _ hz => requestedBand sign j α hl hz.1.1
    raw_lift := fun sign j _ => bandLift sign j
    raw_terminal_lift := fun sign _ => terminal_eq sign
    requested_domains := by
      intro v hv
      cases hbg : v.backgroundNode <;> simp only [hbg]
      · intro ho z hz
        apply requestedMain v hv hbg ho
        have h := hz.1
        cases he : v.region <;> rw [he] at h <;> first | exact h | exact h.1
      · simpa only [hbg] using E.requested_domains v hv }

/-- Original finite raw coverage on precisely the requested regions
constructs the output evaluations. The other original source evaluations
and their domains are retained. Source: 04-calculus.tex:95–127,245–313. -/
def polyEvaluationOnRawSourceDomains (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (depthLift : Bool → Fin (m + 1) → Tag)
    (bandLift : ∀ sign j, depthLift sign j.castSucc = E.lift sign j)
    (terminal_eq : ∀ sign, depthLift sign (Fin.last m) = E.terminalLift sign)
    (coverage : PolyRequestedRawCoverage A p T depthLift) :
    PacketEvaluation (polyPacketCore A p) T :=
  polyEvaluationOfSourceCoverage A p E (polyRawCoveredDomain A p T depthLift)
    (polyRawCoveredDomain_open A p T depthLift)
    (polyRawCoveredDomain_continuous A p T depthLift) depthLift bandLift terminal_eq
    (fun sign α z hz => (polyRawSourceCoverage_iff A p sign α
      (depthLift sign α.1) (T.input z)).mp hz.2)
    (fun sign j α hlabel z hz =>
      ⟨polyTestBandSource T sign j z hz, coverage.band sign j α hlabel z hz⟩)
    (fun v hv hbg hvalid z hz =>
      ⟨polyTestBandSource T v.sign v.owner z (polyTestRegionDomain T v z hz),
        coverage.use v hv hbg hvalid z hz⟩)

/-- Output bounds reuse the ambient threshold (all proved transfers are
stated over it). Assembly parameter. -/
def polyOutputThreshold (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (W : PacketAvailability C D.plan) (h : W.History) :
    RateThreshold m :=
  ((W.state h).bounds).threshold

/-- Output bounds reuse the ambient constant. Assembly parameter. -/
def polyOutputConstant (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (W : PacketAvailability C D.plan) (h : W.History) :
    ℝ :=
  ((W.state h).bounds).constant

/-- Output bounds reuse the ambient join precision. Assembly parameter. -/
def polyOutputJoinPrecision (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (W : PacketAvailability C D.plan) (h : W.History) :
    ℝ :=
  ((W.state h).bounds).joinPrecision

/-- Output bounds reuse the ambient fringe precision. Assembly parameter. -/
def polyOutputFringePrecision (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (W : PacketAvailability C D.plan) (h : W.History) :
    ℝ :=
  ((W.state h).bounds).fringePrecision

/-- Finite polynomial arithmetic retains the complete original determination
as its primitive lift. Equal retained determinations at the same independent
input therefore identify the output germs by the original overlap identity.
Source: `04-calculus.tex:223–231,245–313`. -/
theorem polyCoherenceDetermination (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (R R' : PacketRequest m n k b) (ι ι' : Type)
    (Atests : ControlledPacketTests F b (polyPlan A p D R).working ι)
    (Atests' : ControlledPacketTests F b (polyPlan A p D R').working ι')
    (E : ∀ i, PacketEvaluation (polyPacketCore A p) (Atests.test i))
    (E' : ∀ i', PacketEvaluation (polyPacketCore A p) (Atests'.test i'))
    (H H' : RateThreshold m)
    (i : ι) (i' : ι') (z : ℂ) (a : PacketAtom (polyPacketCore A p))
    (hjet : TestsJetEquivalent (polyCoherenceOrder A p D)
      (Atests.test i) (Atests'.test i') z)
    (hlift : (polyPacketCore A p).primitiveLift ((a.evaluation (E i)).lift) =
      (polyPacketCore A p).primitiveLift ((a.evaluation (E' i')).lift))
    (hmem : z ∈ a.domain (E i))
    (hmem' : z ∈ a.domain (E' i'))
    (hread : H.Ready (Atests.test i).path z.re)
    (hread' : H'.Ready (Atests'.test i').path z.re)
    (r : RepresentativeAt a.function ((a.evaluation (E i)).lift)
      ((Atests.test i).input z))
    (r' : RepresentativeAt a.function ((a.evaluation (E' i')).lift)
      ((Atests'.test i').input z)) :
    a.function.value r.representative =ᶠ[𝓝 ((Atests.test i).input z)]
      a.function.value r'.representative := by
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hlift
  have hinput := polyJetEquivalent_inputEq A p D R R' ι ι' Atests Atests' i i' z _ hjet
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'

/-- Output-core coherence for the polynomial packet plan.
Source: `04-calculus.tex:245–313`.
Empty thresholds and the complete retained determinations give local germ
agreement through `polyCoherenceDetermination`. -/
theorem polyCoherence (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) :
    PacketCoherence (polyPacketCore A p) (polyCoherenceOrder A p D)
      (polyPlan A p D) := by
  refine ⟨fun R R' ι ι' Atests Atests' E E' hc hc' => ?_,
    fun R R' ι ι' Atests Atests' E E' hc hc' => ?_⟩
  obtain ⟨H, H', hH, hH'⟩ :=
    polyCoherenceThresholds A p D R R' ι ι' Atests Atests'
  refine ⟨H, H', hH, hH', fun i i' z a hle hle' _ _ hjet hlift hmem hmem' hread hread' r r' => ?_⟩
  exact polyCoherenceDetermination A p D R R' ι ι' Atests Atests' E E' H H'
    i i' z a hjet hlift hmem hmem' hread hread' r r'
  -- The flag atoms: the argument of `polyCoherenceDetermination`.
  obtain ⟨H, H', hH, hH'⟩ :=
    polyCoherenceThresholds A p D R R' ι ι' Atests Atests'
  refine ⟨H, H', hH, hH', fun i i' z a hle hle' _ _ hjet hlift hmem hmem' hread hread' r r' => ?_⟩
  have htag : (a.evaluation (E i)).lift = (a.evaluation (E' i')).lift := hlift
  have hinput := polyJetEquivalent_inputEq A p D R R' ι ι' Atests Atests' i i' z _ hjet
  revert r'
  rw [← htag, ← hinput]
  intro r'
  exact RepresentativeAt.same_germ r r'

-- Working retains the request's joins definitionally (needed for
-- `PacketAvailability.initial_joins`; the update never touches the field).
theorem polyAvailability_initial_joins (A : PacketTuple C s)
    (p : PacketPolynomial s) (D : PacketData C)
    (R : PacketRequest m n k b) :
    (polyPlan A p D R).working.retainedJoins = R.retainedJoins := rfl

#print axioms polyCoherenceDetermination
#print axioms polyCoherence
#print axioms polyEvaluationOfSourceCoverage
#print axioms polyRawSourceCoverage_iff
/-- `logPlusNorm` is nonnegative. -/
theorem logPlusNorm_nonneg (a : ℂ) : 0 ≤ logPlusNorm a :=
  Real.log_nonneg (le_max_left 1 ‖a‖)

theorem real_log_two_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two


/-- Affine majorants for the log-bound constants: since `polyRawLogBound`
is affine in the input bound, a bound `Blin ≤ A₁ * S + A₀` propagates
recursively (the computation keeping `raw_growth` affine in Q-scales). -/
def polyRawLogCoeff₁ (A₁ Nf Ns : ℝ) : PacketPolynomial s → ℝ
  | .constant _ => 0
  | .input _ => A₁
  | .add f g => polyRawLogCoeff₁ A₁ Nf Ns f + polyRawLogCoeff₁ A₁ Nf Ns g
  | .mul f g => Nf * Ns * (polyRawLogCoeff₁ A₁ Nf Ns f + polyRawLogCoeff₁ A₁ Nf Ns g)

def polyRawLogCoeff₀ (A₁ A₀ Nf Ns : ℝ) : PacketPolynomial s → ℝ
  | .constant c => logPlusNorm c
  | .input _ => A₀
  | .add f g => Real.log 2 + polyRawLogCoeff₀ A₁ A₀ Nf Ns f
      + polyRawLogCoeff₀ A₁ A₀ Nf Ns g
  | .mul f g => Nf * Real.log 2 + Nf * (Ns * Real.log 2
      + Ns * (polyRawLogCoeff₀ A₁ A₀ Nf Ns f + polyRawLogCoeff₀ A₁ A₀ Nf Ns g))

/-- Log-coefficient `₁` is nonnegative for nonnegative parameters. -/
theorem polyRawLogCoeff₁_nonneg (A₁ Nf Ns : ℝ)
    (hA₁ : 0 ≤ A₁) (hNf : 0 ≤ Nf) (hNs : 0 ≤ Ns)
    (p : PacketPolynomial s) : 0 ≤ polyRawLogCoeff₁ A₁ Nf Ns p := by
  induction p with
  | constant _ => exact le_rfl
  | input _ => exact hA₁
  | add f g ihf ihg => exact add_nonneg ihf ihg
  | mul f g ihf ihg =>
    exact mul_nonneg (mul_nonneg hNf hNs) (add_nonneg ihf ihg)

/-- Log-coefficient `₀` is nonnegative for nonnegative parameters. -/
theorem polyRawLogCoeff₀_nonneg (A₁ A₀ Nf Ns : ℝ)
    (hA₀ : 0 ≤ A₀) (hNf : 0 ≤ Nf) (hNs : 0 ≤ Ns)
    (p : PacketPolynomial s) : 0 ≤ polyRawLogCoeff₀ A₁ A₀ Nf Ns p := by
  induction p with
  | constant c => exact logPlusNorm_nonneg c
  | input _ => exact hA₀
  | add f g ihf ihg =>
    exact add_nonneg (add_nonneg real_log_two_nonneg ihf) ihg
  | mul f g ihf ihg =>
    exact add_nonneg (mul_nonneg hNf real_log_two_nonneg)
      (mul_nonneg hNf (add_nonneg (mul_nonneg hNs real_log_two_nonneg)
        (mul_nonneg hNs (add_nonneg ihf ihg))))

/-- Constructive upper bound on the cardinality of all collision fibers
occurring in the recursive evaluation of `q : PacketPolynomial s` at depth `d`
and prefix `π`. -/
def polyMaxFiberCard (A : PacketTuple C s) (sign : Bool) :
    PacketPolynomial s → (d : Fin (m + 1)) → Space d.val → ℕ
  | .constant _, _, _ => 0
  | .input _, _, _ => 0
  | .add f g, d, π =>
      max (polyMaxFiberCard A sign f d π) (polyMaxFiberCard A sign g d π)
  | .mul f g, d, π =>
      let S := rawProductFiberFinset (polyRawFamily A f) (polyRawFamily A g) sign d π
      max S.card (S.sup fun fib =>
        max (polyMaxFiberCard A sign f d fib.1) (polyMaxFiberCard A sign g d fib.2))

/-- Uniform upper bound on `polyMaxFiberCard` across all requested labels in `L`. -/
def polyRequestMaxFiberCard (A : PacketTuple C s) (p : PacketPolynomial s)
    (L : Finset (Bool × PacketLabel m)) : ℕ :=
  L.sup fun a => polyMaxFiberCard A a.1 p a.2.1 a.2.2

theorem polyMaxFiberCard_le_request (A : PacketTuple C s) (p : PacketPolynomial s)
    {L : Finset (Bool × PacketLabel m)} {sign : Bool} {α : PacketLabel m}
    (hmem : (sign, α) ∈ L) :
    polyMaxFiberCard A sign p α.1 α.2 ≤ polyRequestMaxFiberCard A p L :=
  Finset.le_sup (f := fun a : Bool × PacketLabel m => polyMaxFiberCard A a.1 p a.2.1 a.2.2) hmem


#print axioms polyRawCoveredDomain_open
#print axioms polyEvaluationOnRawSourceDomains


end Hilbert16.PacketCalculus

import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Taylor transport of already extracted lateral arrays

The summands are determined by the actual coordinate-increment arrays. At
order k, all ordered old-coordinate words are summed with their product of
increment coefficients and the factor 1/k!. No arbitrary zero-preserving
operator is substituted for the Taylor rule.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Filter
open scoped Topology

universe u

abbrev PairedChartArray {Context : Type u} (m : ℕ) (c : Retest.OrdinaryChart Context) :=
  Bool → Retest.CoefficientArray m (ComplexChartGerm c)

/-- Constant complex germs in a retained ordinary chart. -/
def chartConstant {Context : Type u} (c : Retest.OrdinaryChart Context) (z : ℂ) :
    ComplexChartGerm c := ComplexChartGerm.ofFun (fun _ => z) analyticAt_const

/-- The finite ordinary Taylor summand for one exponent-increment word. -/
def coordinateTaylorJet {Context : Type u} {c d : Retest.OrdinaryChart Context} {m : ℕ}
    (φ : Retest.OrdinaryChartMap c d)
    (increment : Fin d.dimension → Retest.CoefficientArray m (ComplexChartGerm c))
    (word : List (Retest.FlagExponent m)) : ComplexChartGerm d →+ ComplexChartGerm c := by
  classical
  exact ∑ slots : Fin word.length → Fin d.dimension,
    ComplexChartMap.weightedJet φ (List.ofFn slots)
      (chartConstant c ((word.length.factorial : ℂ)⁻¹) *
        ∏ i, (increment (slots i)).coeff (word.get i))

/-- A finite extraction after an unused-node insertion. The support is the
retained raw support, and the increments are actual positive coordinate
increments whose realizations must be identified by the retest certificate. -/
structure TaylorRetest {Context : Type u} {c d : Retest.OrdinaryChart Context}
    {m m' : ℕ} (source : PairedChartArray m d) where
  insertion : Retest.FlagInsertion m m'
  ordinary : Retest.OrdinaryChartMap c d
  increment : Bool → Fin d.dimension → Retest.CoefficientArray m' (ComplexChartGerm c)
  incrementSupport : Bool → Set (Retest.FlagExponent m')
  exact_increment_support : ∀ sign ν,
    ν ∈ incrementSupport sign ↔ ∃ j, (increment sign j).coeff ν ≠ 0
  increment_left_finite : ∀ sign, Retest.PrefixLeftFinite (incrementSupport sign)
  increment_positive : ∀ sign ν, ν ∈ incrementSupport sign → 0 < ν
  rawSupport : Bool → Set (Retest.FlagExponent m')
  raw_left_finite : ∀ sign, Retest.PrefixLeftFinite (rawSupport sign)
  retained_support : ∀ sign,
    Function.support (insertion.seriesRingHom (source sign).toHahnSeries).coeff ⊆ rawSupport sign

namespace TaylorRetest

variable {Context : Type u} {c d : Retest.OrdinaryChart Context}
  {m m' : ℕ} {source : PairedChartArray m d}

def apply (T : TaylorRetest (c := c) (m' := m') source) :
    Bool → Retest.FlagExponent m' → ComplexChartGerm c := fun sign =>
  Retest.coefficientTransport (T.raw_left_finite sign) (T.increment_left_finite sign)
    (T.increment_positive sign)
    (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
    (T.insertion.seriesRingHom (source sign).toHahnSeries).coeff

private theorem insertion_zero (e : Retest.FlagInsertion m m') :
    e.extendCoefficients (0 : Retest.FlagExponent m → ComplexChartGerm d) = 0 := by
  classical
  funext ν
  change Function.extend e.map (0 : Retest.FlagExponent m → ComplexChartGerm d) 0 ν = 0
  by_cases h : ∃ μ, e.map μ = ν
  · obtain ⟨μ, rfl⟩ := h
    exact e.orderEmbedding.injective.extend_apply _ _ μ
  · exact Function.extend_apply' _ _ ν h

/-- The same fixed extraction acts on every intermediate array of a finite
recipe. Raw support bounds are checked for its actual intermediate arrays. -/
def operator (T : TaylorRetest (c := c) (m' := m') source)
    (f : Bool → Retest.FlagExponent m → ComplexChartGerm d) :
    Bool → Retest.FlagExponent m' → ComplexChartGerm c := fun sign =>
  Retest.coefficientTransport (T.raw_left_finite sign) (T.increment_left_finite sign)
    (T.increment_positive sign)
    (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
    (T.insertion.extendCoefficients (f sign))

@[simp]
theorem operator_zero (T : TaylorRetest (c := c) (m' := m') source) :
    T.operator (fun _ _ => 0) = fun _ _ => 0 := by
  funext sign
  let H := Retest.coefficientTransport (T.raw_left_finite sign) (T.increment_left_finite sign)
    (T.increment_positive sign)
    (fun p => coordinateTaylorJet T.ordinary (T.increment sign) p.2)
  change H (T.insertion.extendCoefficients
    (0 : Retest.FlagExponent m → ComplexChartGerm d)) = 0
  rw [insertion_zero]
  exact H.map_zero

/-- This operator agrees with the formal-series insertion on the actual array. -/
theorem apply_eq_operator (T : TaylorRetest (c := c) (m' := m') source) :
    T.apply = T.operator (fun sign => (source sign).coeff) := by
  funext sign ν
  simp only [apply, operator, Retest.FlagInsertion.coeff_seriesRingHom]
  rfl

/-- The finite Taylor operator transports a zero pair of already extracted
arrays. This does not assert the model-specific coefficient descent diagram.
Source: 05-elimination.tex:1038–1051; 04-calculus.tex:1089–1144. -/
theorem map_zero (T : TaylorRetest (c := c) (m' := m') source)
    (hzero : ∀ sign ν, (source sign).coeff ν = 0) :
    T.apply = fun _ _ => 0 := by
  rw [apply_eq_operator]
  have h : (fun sign => (source sign).coeff) = fun _ _ => 0 := by
    funext sign ν
    exact hzero sign ν
  rw [h, operator_zero]

end TaylorRetest

/-- Put a packet's coefficients in a chart that retains its complete context. -/
def pairedArrayInChart {Context : Type u} {m n : ℕ} {b : Space n}
    (context : Context) (A : PairedArray m n b) :
    PairedChartArray m ({context := context, dimension := n, point := b} :
      Retest.OrdinaryChart Context) := by
  classical
  intro sign
  refine ⟨(fun ν => ⟨(A sign).coeff ν⟩), ?_⟩
  apply (A sign).prefixLeftFinite.mono
  intro ν hν
  change (A sign).coeff ν ≠ 0
  intro hzero
  apply hν
  apply ComplexChartGerm.ext
  exact hzero

#print axioms TaylorRetest.map_zero
#print axioms pairedArrayInChart

end Hilbert16.Blueprint

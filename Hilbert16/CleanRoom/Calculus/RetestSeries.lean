import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The Hahn series of retained terminal germs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

private theorem coordinates_add (m : ℕ) (u v : Retest.FlagExponent m) :
    exponentCoordinates m (u + v) = exponentCoordinates m u + exponentCoordinates m v := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    exact congrFun (ih (ofLex u).2 (ofLex v).2) i

/-- Insertion of zero exponents is additive on the retained flag.
Source: `04-calculus.tex:245–285,1107–1137`. -/
def raiseExponentAdd {m M : ℕ} (e : Fin m ↪o Fin M) :
    Retest.FlagExponent m →+ Retest.FlagExponent M where
  toFun := raiseExponent e
  map_zero' := by
    have zero : exponentCoordinates m 0 = 0 := by
      simpa only [exponentOfCoordinates_zero] using exponentCoordinates_ofCoordinates m (0 : Space m)
    rw [raiseExponent, zero, ← exponentOfCoordinates_zero M]
    congr 1
    funext j
    by_cases hj : j ∈ range e
    · obtain ⟨i, rfl⟩ := hj
      rw [extendScaleCoefficient_old] <;> rfl
    · rw [extendScaleCoefficient_new e 0 j hj] <;> rfl
  map_add' u v := by
    apply (exponentCoordinateEquiv M).symm.injective
    change exponentCoordinates M (raiseExponent e (u + v)) =
      exponentCoordinates M (raiseExponent e u + raiseExponent e v)
    simp only [raiseExponent, coordinates_add, exponentCoordinates_ofCoordinates]
    funext j
    by_cases hj : j ∈ range e
    · obtain ⟨i, rfl⟩ := hj
      simp
    · simp [extendScaleCoefficient_new, hj]

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core}
  {source : RootCertificate P B} {E D : Endpoint source}

namespace Retention

variable (p : Retention E D)

/-- Ordinary coefficient germs retain their actual independent inputs.
Source: `04-calculus.tex:1107–1137`. -/
def coefficientPullback : ComplexOrdinaryGerm E.b →+* ComplexOrdinaryGerm D.b :=
  let L : Space D.n →L[ℝ] Space E.n := coordinateSelector p.ordinary
  ComplexOrdinaryGerm.pullback L (L.analyticAt D.b) (funext p.base)

theorem coefficientPullback_val (f : ComplexOrdinaryGerm E.b) :
    (p.coefficientPullback f).val =
      ((Quotient.out f.val ∘ (coordinateSelector (𝕜 := ℝ) p.ordinary)) : Germ (𝓝 D.b) ℂ) := by
  let L : Space D.n →L[ℝ] Space E.n := coordinateSelector p.ordinary
  have hit : L D.b = E.b := funext p.base
  change f.val.compTendsto L (hit ▸ L.continuous.continuousAt) = _
  conv_lhs => rw [← Quotient.out_eq f.val]
  exact Germ.coe_compTendsto _ _

/-- Retaining the exponent positions and pulling back the ordinary coefficients is a
ring homomorphism on the two signed arrays, applied to each sign independently.
Source: `04-calculus.tex:245–285,1107–1137`. -/
def reindexSeries : HahnSeries (Retest.FlagExponent E.m) (ComplexOrdinaryGerm E.b) →+*
    HahnSeries (Retest.FlagExponent D.m) (ComplexOrdinaryGerm D.b) := by
  let exponents := HahnSeries.embDomainRingHom (R := ComplexOrdinaryGerm E.b)
    (raiseExponentAdd p.node) (raiseExponent_strictMono p.node).injective
    (fun u v => (raiseExponent_strictMono p.node).le_iff_le)
  let coeff := p.coefficientPullback
  let coefficients : HahnSeries (Retest.FlagExponent D.m) (ComplexOrdinaryGerm E.b) →+*
      HahnSeries (Retest.FlagExponent D.m) (ComplexOrdinaryGerm D.b) :=
    { toFun := fun x => x.map coeff
      map_zero' := HahnSeries.map_zero coeff.toZeroHom
      map_one' := HahnSeries.map_one coeff.toMonoidWithZeroHom
      map_add' := fun _ _ => HahnSeries.map_add coeff.toAddMonoidHom
      map_mul' := fun _ _ => HahnSeries.map_mul coeff.toNonUnitalRingHom }
  exact coefficients.comp exponents

theorem reindexSeries_retained (x : HahnSeries (Retest.FlagExponent E.m) (ComplexOrdinaryGerm E.b))
    (ν : Retest.FlagExponent E.m) :
    (p.reindexSeries x).coeff (raiseExponent p.node ν) = p.coefficientPullback (x.coeff ν) := by
  let e := OrderEmbedding.ofStrictMono (raiseExponent p.node) (raiseExponent_strictMono p.node)
  change p.coefficientPullback ((HahnSeries.embDomain e x).coeff (e ν)) = _
  rw [HahnSeries.embDomain_coeff]

theorem reindexSeries_new (x : HahnSeries (Retest.FlagExponent E.m) (ComplexOrdinaryGerm E.b))
    {ν : Retest.FlagExponent D.m} (new : ν ∉ range (raiseExponent p.node)) :
    (p.reindexSeries x).coeff ν = 0 := by
  change p.coefficientPullback ((HahnSeries.embDomain
    (OrderEmbedding.ofStrictMono (raiseExponent p.node) (raiseExponent_strictMono p.node)) x).coeff ν) = _
  rw [HahnSeries.embDomain_of_notMem_range new, map_zero]

theorem reindexSeries_single (ν : Retest.FlagExponent E.m) (c : ComplexOrdinaryGerm E.b) :
    p.reindexSeries (HahnSeries.single ν c) =
      HahnSeries.single (raiseExponent p.node ν) (p.coefficientPullback c) := by
  change ((HahnSeries.embDomain
    (OrderEmbedding.ofStrictMono (raiseExponent p.node) (raiseExponent_strictMono p.node))
    (HahnSeries.single ν c)).map p.coefficientPullback.toZeroHom) = _
  rw [HahnSeries.embDomain_single, HahnSeries.map_single] <;> rfl

/-- Every polynomial of actually retained operand series has the retained result series,
including constants and products of negative-order raw operands.
Source: `04-calculus.tex:245–285,1107–1137`. -/
theorem reindexSeries_polynomial {s : ℕ}
    (X : Fin s → Retest.CoefficientArray E.m (ComplexOrdinaryGerm E.b))
    (Y : Fin s → Retest.CoefficientArray D.m (ComplexOrdinaryGerm D.b))
    (operands : ∀ i, (Y i).toHahnSeries = p.reindexSeries (X i).toHahnSeries)
    (f : PacketPolynomial s) : f.series Y = p.reindexSeries (f.series X) := by
  induction f with
  | constant z =>
    rw [PacketPolynomial.series, PacketPolynomial.series, reindexSeries_single]
    have zero : raiseExponent p.node 0 = 0 := (raiseExponentAdd p.node).map_zero
    rw [zero] <;> rfl
  | input i => exact operands i
  | add f g hf hg => simp only [PacketPolynomial.series, hf, hg, map_add]
  | mul f g hf hg => simp only [PacketPolynomial.series, hf, hg, map_mul]

/-- The slot comparison gives the exact series used by addition and multiplication on the
refined chart. Source: `04-calculus.tex:245–285,1107–1137`. -/
theorem arrays.reindexSeries {i : Fin (E.d + 1)} (h : p.arrays i) (sign : Bool) :
    ((D.slots (p.slot i)).core.tree.array sign).toHahnSeries =
      p.reindexSeries ((E.slots i).core.tree.array sign).toHahnSeries := by
  apply HahnSeries.ext
  funext ν
  by_cases retained : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ, rfl⟩ := retained
    rw [p.reindexSeries_retained]
    apply Subtype.ext
    rw [p.coefficientPullback_val]
    simpa only [Retest.CoefficientArray.toHahnSeries, raiseExponent, exponentOfCoordinates_coordinates] using
      h.1 sign (exponentCoordinates E.m μ)
  · rw [p.reindexSeries_new _ retained]
    have unsupported : ∃ j, j ∉ range p.node ∧ exponentCoordinates D.m ν j ≠ 0 := by
      by_contra! h
      exact retained (raiseExponent_of_supported p.node ν h)
    obtain ⟨j, inserted, nonzero⟩ := unsupported
    simpa only [Retest.CoefficientArray.toHahnSeries, exponentOfCoordinates_coordinates] using
      h.2 sign (exponentCoordinates D.m ν) j inserted nonzero

end Retention

#print axioms Retention.reindexSeries
#print axioms Retention.reindexSeries_polynomial
#print axioms Retention.arrays.reindexSeries

end Hilbert16.CleanRoom

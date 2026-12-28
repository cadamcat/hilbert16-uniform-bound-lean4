import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRetest
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The finite series of the selected prepared retest -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PreparedRetention

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {later : LaterWordsFamily} {source : RootCertificate P A}
  {E D : PreparedEndpoint later source} (p : PreparedRetention E D)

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
  rw [HahnSeries.embDomain_single, HahnSeries.map_single]
  rfl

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
    rw [zero]
    rfl
  | input i => exact operands i
  | add f g hf hg => simp only [PacketPolynomial.series, hf, hg, map_add]
  | mul f g hf hg => simp only [PacketPolynomial.series, hf, hg, map_mul]

/-- The two pointwise reads of the signed arrays are exactly equality
with the reindexed series.
Source: `04-calculus.tex:245–285,1107–1137`. -/
theorem retainsArray_iff_series (X : PairedArray E.m E.n E.b) (Y : PairedArray D.m D.n D.b) :
    p.RetainsArray X Y ↔ ∀ sign, (Y sign).toHahnSeries = p.reindexSeries (X sign).toHahnSeries := by
  constructor
  · intro retained sign
    apply HahnSeries.ext
    funext ν
    by_cases inRange : ν ∈ range (raiseExponent p.node)
    · obtain ⟨μ, rfl⟩ := inRange
      rw [p.reindexSeries_retained]
      exact retained.1 sign μ
    · rw [p.reindexSeries_new _ inRange]
      exact retained.2 sign ν inRange
  · intro series
    refine ⟨fun sign ν => ?_, fun sign ν absent => ?_⟩
    · exact (congrArg (fun x => x.coeff (raiseExponent p.node ν)) (series sign)).trans
        (p.reindexSeries_retained _ ν)
    · exact (congrArg (fun x => x.coeff ν) (series sign)).trans
        (p.reindexSeries_new _ absent)

/-- Reuse the same selected operand pairs on each sign for polynomial
formation. The finite convolution rule pays the new pair of output
arrays, including negative-order inputs.
Source: `04-calculus.tex:245–285,1090–1101,1107–1137`. -/
theorem polynomial_arrays {s : ℕ} (X : Fin s → PairedArray E.m E.n E.b)
    (Y : Fin s → PairedArray D.m D.n D.b) (Z : PairedArray E.m E.n E.b) (W : PairedArray D.m D.n D.b)
    (operands : ∀ i, p.RetainsArray (X i) (Y i)) (polynomial : PacketPolynomial s)
    (old : ∀ sign, (Z sign).toHahnSeries = polynomial.series (fun i => X i sign))
    (new : ∀ sign, (W sign).toHahnSeries = polynomial.series (fun i => Y i sign)) : p.RetainsArray Z W := by
  apply (p.retainsArray_iff_series Z W).mpr
  intro sign
  rw [old sign, new sign]
  exact p.reindexSeries_polynomial (fun i => X i sign) (fun i => Y i sign)
    (fun i => (p.retainsArray_iff_series (X i) (Y i)).mp (operands i) sign) polynomial

#print axioms retainsArray_iff_series
#print axioms polynomial_arrays

end Hilbert16.CleanRoom.PreparedRetention

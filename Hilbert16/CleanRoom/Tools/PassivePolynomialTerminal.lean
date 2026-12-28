import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Terminal coefficients of the polynomials on a passive chart

Zero insertion and ordinary pullback preserve the signed formal
polynomials on the selected operand cores.
Source: `04-calculus.tex:245–285,1107–1137`, `11-counting.tex:872–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.EliminationCharts
open scoped Topology

variable {Tag T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)}

private def passiveCoefficientPullback (base : ordinary S S.flag.ordinaryLimit = b) :
    ComplexOrdinaryGerm b →+* ComplexOrdinaryGerm S.flag.ordinaryLimit :=
  ComplexOrdinaryGerm.pullback (ordinary S) ((ordinary S).analyticAt _) base

private theorem passiveCoefficientPullback_val (base : ordinary S S.flag.ordinaryLimit = b)
    (f : ComplexOrdinaryGerm b) :
    (passiveCoefficientPullback base f).val =
      ((Quotient.out f.val ∘ ordinary S) : Germ (𝓝 S.flag.ordinaryLimit) ℂ) := by
  let L := ordinary S
  have atImage : Tendsto L (𝓝 S.flag.ordinaryLimit) (𝓝 (L S.flag.ordinaryLimit)) :=
    L.continuous.continuousAt
  have tends := atImage.mono_right (le_of_eq (congrArg nhds base))
  change f.val.compTendsto L tends = _
  conv_lhs => rw [← Quotient.out_eq f.val]
  exact Germ.coe_compTendsto _ _

private def passiveSeries (base : ordinary S S.flag.ordinaryLimit = b) :
    HahnSeries (Retest.FlagExponent m) (ComplexOrdinaryGerm b) →+*
      HahnSeries (Retest.FlagExponent S.scaleCount) (ComplexOrdinaryGerm S.flag.ordinaryLimit) := by
  let exponents := HahnSeries.embDomainRingHom (R := ComplexOrdinaryGerm b)
    (raiseExponentAdd S.oldNode) (raiseExponent_strictMono S.oldNode).injective
    (fun u v => (raiseExponent_strictMono S.oldNode).le_iff_le)
  let coeff := passiveCoefficientPullback base
  let coefficients : HahnSeries (Retest.FlagExponent S.scaleCount) (ComplexOrdinaryGerm b) →+*
      HahnSeries (Retest.FlagExponent S.scaleCount) (ComplexOrdinaryGerm S.flag.ordinaryLimit) :=
    { toFun := fun x => x.map coeff
      map_zero' := HahnSeries.map_zero coeff.toZeroHom
      map_one' := HahnSeries.map_one coeff.toMonoidWithZeroHom
      map_add' := fun _ _ => HahnSeries.map_add coeff.toAddMonoidHom
      map_mul' := fun _ _ => HahnSeries.map_mul coeff.toNonUnitalRingHom }
  exact coefficients.comp exponents

private theorem passiveSeries_kept (base : ordinary S S.flag.ordinaryLimit = b)
    (x : HahnSeries (Retest.FlagExponent m) (ComplexOrdinaryGerm b)) (ν : Retest.FlagExponent m) :
    (passiveSeries base x).coeff (raiseExponent S.oldNode ν) =
      passiveCoefficientPullback base (x.coeff ν) := by
  let e := OrderEmbedding.ofStrictMono (raiseExponent S.oldNode) (raiseExponent_strictMono S.oldNode)
  change passiveCoefficientPullback base ((HahnSeries.embDomain e x).coeff (e ν)) = _
  rw [HahnSeries.embDomain_coeff]

private theorem passiveSeries_new (base : ordinary S S.flag.ordinaryLimit = b)
    (x : HahnSeries (Retest.FlagExponent m) (ComplexOrdinaryGerm b)) {ν : Retest.FlagExponent S.scaleCount}
    (outside : ν ∉ range (raiseExponent S.oldNode)) : (passiveSeries base x).coeff ν = 0 := by
  let e := OrderEmbedding.ofStrictMono (raiseExponent S.oldNode) (raiseExponent_strictMono S.oldNode)
  change passiveCoefficientPullback base ((HahnSeries.embDomain e x).coeff ν) = _
  rw [HahnSeries.embDomain_of_notMem_range outside,map_zero]

private theorem passiveSeries_preserves_polynomial (base : ordinary S S.flag.ordinaryLimit = b)
    {s : ℕ} (X : Fin s → Retest.CoefficientArray m (ComplexOrdinaryGerm b))
    (Y : Fin s → Retest.CoefficientArray S.scaleCount (ComplexOrdinaryGerm S.flag.ordinaryLimit))
    (operands : ∀ i, (Y i).toHahnSeries = passiveSeries base (X i).toHahnSeries)
    (p : PacketPolynomial s) : p.series Y = passiveSeries base (p.series X) := by
  induction p with
  | constant z =>
    rw [PacketPolynomial.series,PacketPolynomial.series]
    let e := OrderEmbedding.ofStrictMono (raiseExponent S.oldNode) (raiseExponent_strictMono S.oldNode)
    let coeff := passiveCoefficientPullback base
    change _ = (HahnSeries.embDomain e (HahnSeries.single 0
      (ComplexOrdinaryGerm.ofFun (fun _ => z) analyticAt_const))).map coeff.toZeroHom
    rw [HahnSeries.embDomain_single,HahnSeries.map_single]
    have zero : e 0 = 0 := (raiseExponentAdd S.oldNode).map_zero
    rw [zero]
    rfl
  | input i => exact operands i
  | add p q hp hq => simp only [PacketPolynomial.series,hp,hq,map_add]
  | mul p q hp hq => simp only [PacketPolynomial.series,hp,hq,map_mul]

private theorem terminal_iff_passiveSeries (base : ordinary S S.flag.ordinaryLimit = b)
    (old : PacketAtlas Tag F n b) (new : PacketAtlas T S.signature S.ordinaryCount S.flag.ordinaryLimit) :
    Terminal S old new ↔ ∀ sign, (new.tree.array sign).toHahnSeries =
      passiveSeries base (old.tree.array sign).toHahnSeries := by
  constructor
  · intro terminal sign
    apply HahnSeries.ext
    funext ν
    by_cases kept : ν ∈ range (raiseExponent S.oldNode)
    · obtain ⟨μ,rfl⟩ := kept
      rw [passiveSeries_kept]
      apply Subtype.ext
      rw [passiveCoefficientPullback_val]
      simpa only [Retest.CoefficientArray.toHahnSeries,raiseExponent,exponentOfCoordinates_coordinates]
        using terminal.1 sign (exponentCoordinates m μ)
    · rw [passiveSeries_new _ _ kept]
      have unsupported : ∃ j, j ∉ range S.oldNode ∧ exponentCoordinates S.scaleCount ν j ≠ 0 := by
        by_contra! h
        exact kept (raiseExponent_of_supported S.oldNode ν h)
      obtain ⟨j,inserted,nonzero⟩ := unsupported
      simpa only [Retest.CoefficientArray.toHahnSeries,exponentOfCoordinates_coordinates]
        using terminal.2 sign (exponentCoordinates S.scaleCount ν) j inserted nonzero
  · intro series
    constructor
    · intro sign γ
      have h := congrArg (fun x => x.coeff (raiseExponent S.oldNode (exponentOfCoordinates m γ)))
        (series sign)
      rw [passiveSeries_kept] at h
      simpa only [Retest.CoefficientArray.toHahnSeries,raiseExponent,exponentCoordinates_ofCoordinates,
        passiveCoefficientPullback_val] using congrArg Subtype.val h
    · intro sign γ j inserted nonzero
      have outside : exponentOfCoordinates S.scaleCount γ ∉ range (raiseExponent S.oldNode) := by
        rintro ⟨μ,hμ⟩
        have h := congrArg (fun ν => exponentCoordinates S.scaleCount ν j) hμ
        simp only [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_new _ _ _ inserted] at h
        exact nonzero h.symm
      have h := congrArg (fun x => x.coeff (exponentOfCoordinates S.scaleCount γ)) (series sign)
      rw [passiveSeries_new _ _ outside] at h
      exact h

/-- If the literal operands have the retained terminal arrays, the
two actual polynomial realizations have the retained terminal array. -/
theorem terminal_of_joint_polynomials {s : ℕ} (p : PacketPolynomial s)
    {X : Fin s → PacketCore Tag F n b}
    {Y : Fin s → PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {old : PacketCore Tag F n b} {new : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}
    (base : ordinary S S.flag.ordinaryLimit = b)
    (inputs : ∀ i, Terminal S (X i).toPacketAtlas (Y i).toPacketAtlas)
    (before : RootExpression.joint p X old) (after : RootExpression.joint p Y new) :
    Terminal S old.toPacketAtlas new.toPacketAtlas := by
  apply (terminal_iff_passiveSeries base _ _).mpr
  intro sign
  rw [after.2.2.2.1 sign,before.2.2.2.1 sign]
  exact passiveSeries_preserves_polynomial base _ _
    (fun i => (terminal_iff_passiveSeries base _ _).mp (inputs i) sign) p

/-- A terminal comparison preserves positivity: retained exponents have
their original order, and all other coefficients vanish. -/
theorem Terminal.positive_of_old
    {old : PacketAtlas Tag F n b} {new : PacketAtlas T S.signature S.ordinaryCount S.flag.ordinaryLimit}
    (terminal : Terminal S old new) (base : ordinary S S.flag.ordinaryLimit = b)
    (positive : old.tree.array.IsPositive) : new.tree.array.IsPositive := by
  intro sign ν neg
  have series := (terminal_iff_passiveSeries base _ _).mp terminal sign
  have coeff := congrArg (fun x => x.coeff ν) series
  change (new.tree.array sign).coeff ν = _ at coeff
  rw [coeff]
  by_cases kept : ν ∈ range (raiseExponent S.oldNode)
  · obtain ⟨μ,rfl⟩ := kept
    have zero : raiseExponent S.oldNode 0 = 0 := (raiseExponentAdd S.oldNode).map_zero
    have oldNeg : μ < 0 := (raiseExponent_strictMono S.oldNode).lt_iff_lt.mp
      (by simpa only [zero] using neg)
    rw [passiveSeries_kept]
    change passiveCoefficientPullback base ((old.tree.array sign).coeff μ) = 0
    rw [positive sign μ oldNeg,map_zero]
  · exact passiveSeries_new _ _ kept

#print axioms terminal_of_joint_polynomials
#print axioms Terminal.positive_of_old

end Hilbert16.CleanRoom.Refinement

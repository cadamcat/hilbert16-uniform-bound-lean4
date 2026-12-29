import Mathlib.Analysis.Calculus.ContDiff.Defs
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.EliminationCharts.ReplayAtoms
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.OwningSymbols.Pending.BackgroundLabelBounds
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedOwningWordBounds
import Hilbert16.OrdinaryProducers.DifferentiatedCoefficient
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.IndependentDerivatives.Assembly
/-!
# One real derivative on the original packet room

An independent derivative packet in the last ordinary direction has the
ambient jet of the original field as its real value, once that value is
real and the derivative keeps the original real room. The ordinary limit
of that jet is the ambient jet of the original limit.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCenters

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Representatives of one lifted function at one point have one value. -/
theorem representative_value_agreement {d : ℕ} {g : LiftedFunction Tag d}
    {lift : Tag} {x : ComplexSpace d} (r s : RepresentativeAt g lift x) :
    r.value = s.value :=
  g.overlap r.representative s.representative
    (r.same_lift.trans s.same_lift.symm) ⟨r.contains, s.contains⟩

/-- Equal lifted functions and equal lifts give equal representative values. -/
theorem representative_value_cast {d : ℕ}
    {g g' : LiftedFunction Tag d} (hg : g = g')
    {lift lift' : Tag} (hl : lift = lift') {z : ComplexSpace d}
    (r : RepresentativeAt g lift z) (s : RepresentativeAt g' lift' z) :
    r.value = s.value := by
  subst hg
  subst hl
  exact representative_value_agreement r s

/-- A derivative packet that keeps the free domain is on the same flag as
its source. The real room of the derivative is the smaller one. -/
theorem samePacketFlag_of_restriction (P Q : RealPacketField Tag F n b)
    (R : PacketRestriction P.core Q.core)
    (hfree : Q.core.freeDomain = P.core.freeDomain) : SamePacketFlag P Q := by
  have hne : Q.core.freeDomain.Nonempty := by
    rw [hfree]
    exact freeDomain_nonempty_of_witness P.data.regime
  refine {
    ordinary_subset := ordinary_subset_of_real_subset hne R.real_subset
    free_eq := hfree
    domain_subset := R.real_subset
    background_atlas := R.backgroundAtlas
    background := R.background
    logarithm := R.logarithm
    lift := fun x _ => congrFun R.lift x
    scale := ?_ }
  intro x hxQ
  funext i
  have hxP : x ∈ P.core.realDomain := R.real_subset hxQ
  rw [RealPacketField.scale_eq_realScale Q hxQ i,
    RealPacketField.scale_eq_realScale P hxP i,
    Q.core.realScale_identity x hxQ i, P.core.realScale_identity x hxP i]
  congr 1
  apply congrArg Complex.re
  have hband : Q.core.firstBand = P.core.firstBand := by
    apply Fin.ext
    rw [Q.core.firstBand_zero, P.core.firstBand_zero]
  have hfun : Q.core.logarithm true Q.core.firstBand i =
      P.core.logarithm true P.core.firstBand i := by
    rw [hband, R.logarithm]
  exact representative_value_cast hfun (congrFun R.lift x)
    (Q.core.realLogarithm x hxQ i) (P.core.realLogarithm x hxP i)

end Hilbert16.OrdinaryProducers

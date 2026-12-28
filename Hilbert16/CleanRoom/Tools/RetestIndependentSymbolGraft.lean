import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestGraftedSeries
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentUnknownArrays
import Hilbert16.CleanRoom.Tools.RetestTailArithmetic
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
/-! # The entire ambient dependent owning symbol from its retained coefficients -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.LocalElimination Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {r : ℕ} {u : Space r}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)

/-- Taking the coefficient at the original owning exponent and grafting
it behind its zero prefix commutes with the retained exponent map. This
uses the full coefficient arrays, including zero-weight child occurrences. -/
theorem independentGraftedSeries_of_coefficients (j : Fin E.m)
    (X : Retest.CoefficientArray E.m (ComplexOrdinaryGerm (Fin.append E.b u)))
    (Y : Retest.CoefficientArray D.m (ComplexOrdinaryGerm (Fin.append D.b u)))
    (old : ℝ → Retest.CoefficientArray E.m (ComplexOrdinaryGerm (Fin.append E.b u)))
    (new : ℝ → Retest.CoefficientArray D.m (ComplexOrdinaryGerm (Fin.append D.b u)))
    (graft₀ : ∀ ν, X.coeff ν = if ∀ q : Fin E.m, q.val < j.val → exponentCoordinates E.m ν q = 0 then
      (old (exponentCoordinates E.m ν j)).coeff ν else 0)
    (graft₁ : ∀ ν, Y.coeff ν = if ∀ q : Fin D.m, q.val < (p.node j).val → exponentCoordinates D.m ν q = 0 then
      (new (exponentCoordinates D.m ν (p.node j))).coeff ν else 0)
    (coeff : ∀ a, (new a).toHahnSeries = p.independentReindexSeries π base (old a).toHahnSeries) :
    Y.toHahnSeries = p.independentReindexSeries π base X.toHahnSeries := by
  classical
  apply HahnSeries.ext
  funext ν
  by_cases kept : ν ∈ range (raiseExponent p.node)
  · obtain ⟨μ,rfl⟩ := kept
    rw [p.independentReindex_retained π base]
    change Y.coeff (raiseExponent p.node μ) = ComplexOrdinaryGerm.pullback π (π.analyticAt _) base (X.coeff μ)
    rw [graft₀,graft₁]
    by_cases h : ∀ q : Fin E.m, q.val < j.val → exponentCoordinates E.m μ q = 0
    · rw [if_pos h, if_pos ((p.exponent_prefix_zero j μ).mpr h)]
      have rate : exponentCoordinates D.m (raiseExponent p.node μ) (p.node j) = exponentCoordinates E.m μ j := by
        simp [raiseExponent,exponentCoordinates_ofCoordinates,extendScaleCoefficient_old]
      rw [rate]
      have eq := congrArg (fun z => z.coeff (raiseExponent p.node μ)) (coeff (exponentCoordinates E.m μ j))
      rw [p.independentReindex_retained π base] at eq
      exact eq
    · rw [if_neg h, if_neg (mt (p.exponent_prefix_zero j μ).mp h),map_zero]
  · rw [p.independentReindex_new π base _ kept]
    change Y.coeff ν = 0
    rw [graft₁]
    split_ifs with h
    · have eq := congrArg (fun z => z.coeff ν) (coeff (exponentCoordinates D.m ν (p.node j)))
      rw [p.independentReindex_new π base _ kept] at eq
      exact eq
    · rfl

/-- The selected dependent symbol is the graft of its actual symbolic
coefficient family, so it remains only to compare that family on the
common owning exponent. -/
theorem independentSymbols_dependent_series_of_coefficients
    {TU TW : Type}
    {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
    {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)}
    (oldLaw : PacketData C) (newLaw : PacketData C')
    (j : Fin E.m) (dep : j ∉ range E.F.freeNode) (i : Fin r) (imaginary : Bool) (sign : Bool)
    (hi : j.val + 1 < E.m) (hi' : (p.node j).val + 1 < D.m)
    (coeff : ∀ a,
      (retainedSymbolSeries C' newLaw (p.node j) hi' (unknownDerivativeSlot D.n D.k i imaginary)
        (fun q _ slot => retainedOwningTail C' newLaw q slot)
        (retainedLaterSources C' newLaw (p.node j) hi' (unknownDerivativeSlot D.n D.k i imaginary))).hahnCoefficient a sign =
        p.independentReindexSeries π base ((retainedSymbolSeries C oldLaw j hi (unknownDerivativeSlot E.n E.k i imaginary)
          (fun q _ slot => retainedOwningTail C oldLaw q slot)
          (retainedLaterSources C oldLaw j hi (unknownDerivativeSlot E.n E.k i imaginary))).hahnCoefficient a sign)) :
    ((retainedSymbols C' newLaw (p.node j) (unknownDerivativeSlot D.n D.k i imaginary)).atlas.tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((retainedSymbols C oldLaw j (unknownDerivativeSlot E.n E.k i imaginary)).atlas.tree.array sign).toHahnSeries := by
  classical
  apply p.independentGraftedSeries_of_coefficients π base j _ _
    (fun a => ((retainedSymbolSeries C oldLaw j hi (unknownDerivativeSlot E.n E.k i imaginary)
      (fun q _ slot => retainedOwningTail C oldLaw q slot)
      (retainedLaterSources C oldLaw j hi (unknownDerivativeSlot E.n E.k i imaginary))).coef a).tail.atlas.tree.array sign)
    (fun a => ((retainedSymbolSeries C' newLaw (p.node j) hi' (unknownDerivativeSlot D.n D.k i imaginary)
      (fun q _ slot => retainedOwningTail C' newLaw q slot)
      (retainedLaterSources C' newLaw (p.node j) hi' (unknownDerivativeSlot D.n D.k i imaginary))).coef a).tail.atlas.tree.array sign)
  · exact retainedSymbols_dependent_array C oldLaw j (unknownDerivativeSlot E.n E.k i imaginary) hi dep sign
  · exact retainedSymbols_dependent_array C' newLaw (p.node j) (unknownDerivativeSlot D.n D.k i imaginary) hi' (p.dependent j dep) sign
  · exact coeff

#print axioms independentGraftedSeries_of_coefficients
#print axioms independentSymbols_dependent_series_of_coefficients

end Hilbert16.CleanRoom.Retention

import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.FactorsBeforeCeiling
import Hilbert16.IndependentDerivatives.SourceControls.FreeTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.SymbolBandRoot
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.TailSideAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.BandRootTransport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedDependent
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedScaleFactors
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesFunctions
/-! # Source factors of retained owning symbols before the angular ceiling

At a free node the factor is one. At a dependent node the factor comes
from the root estimate and the retained descendant series on the actual
graft. The conversion to an owning symbol keeps that comparison and the
backward-interval transport.
Source: `04-calculus.tex:46–77,315–402,407–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem retainedDependent_factorsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) (hi : j.val + 1 < m) (hj : j ∉ Set.range F.freeNode)
    (σ : ∀ q : Fin m, nextBand j hi ≤ q → ∀ s : ComplexDerivativeSlot (n + k), SymbolTail C D q s)
    (sources : LaterSlotSources C D j hi slot σ)
    (fixed : ∀ q h, TailFactorsBeforeCeiling (σ q h slot).toPacketTailCore) :
    TailFactorsBeforeCeiling (retainedDependent C D j slot hi hj σ sources).toPacketTailCore := by
  have tail := (retainedDependent_with_sources_items C D j slot hi hj σ sources).choose_spec.2.2.2
  change (retainedDependent C D j slot hi hj σ sources).toPacketTailCore = _ at tail
  rw [tail]
  let original := symbolBandData C D j hi slot σ sources
  let series := retainedSymbolSeries C D j hi slot σ sources
  let retained := seriesBandData original series
  have same := retainedSymbolSeries_same C D j hi slot σ sources
  have coefficients : (fun a => (series.coef a).fn) = original.coefficient := funext same.coefficient
  have children : (fun _ : Bool => series.support) = original.children := funext (fun _ => same.support)
  let root := symbolBandRootEstimatesOf C D j hi slot σ sources hj (graftBand original)
  let estimates := seriesBandEstimates original series coefficients children root
  have rootFactor : BandRootFactorTransport estimates (fun _ => (1 / 2 : ℝ)) :=
    bandRootEstimatesTransport_factor root (graftBand_raw_eq original retained coefficients)
      (graftBand_children_eq original retained children) _
      (symbolBandRoot_factorTransport C D j hi slot σ sources hj (graftBand original))
  exact TailFactorsBeforeCeiling.band (graftBand retained) estimates (fun _ => (1 / 2 : ℝ))
    (fun _ => by norm_num) (fun _ _ _ => rfl) rootFactor
    (retainedSymbolSeries_factorsBeforeCeiling C D j hi slot σ sources fixed)

theorem retainedOwningTail_factorsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    TailFactorsBeforeCeiling (retainedOwningTail C D j slot).toPacketTailCore := by
  by_cases hj : j ∈ Set.range F.freeNode
  · rw [retainedOwningTail_free C D j slot hj]
    exact TailFactorsBeforeCeiling.of_constant one_pos
      (freeSymbolTail_factorTransport C D j slot hj.choose hj.choose_spec
        (freeSymbolAtlas_exists C j slot hj.choose hj.choose_spec).some)
  · have hi := dependent_has_next j hj
    rw [retainedOwningTail_dependent C D j slot hi hj]
    exact retainedDependent_factorsBeforeCeiling C D j slot hi hj _ (retainedLaterSources C D j hi slot)
      (fun q h => retainedOwningTail_factorsBeforeCeiling C D q slot)
termination_by m - j.val
decreasing_by
  have later := Fin.le_iff_val_le_val.mp ‹nextBand j _ ≤ q›
  change j.val + 1 ≤ q.val at later
  have := j.isLt
  have := q.isLt
  omega

/-- The selected owning symbol has a positive source factor fixed before
the ceiling. Its full estimates and backward-interval transport refer to
the same symbol. -/
theorem retainedSymbols_factorsBeforeCeiling (C : PacketCore Tag F n b) (D : PacketData C)
    (j : Fin m) (slot : ComplexDerivativeSlot (n + k)) :
    ∃ theta : PacketRequest m n k b → ℝ, (∀ R, 0 < theta R) ∧ SourceFactorBeforeCeiling theta ∧
      OwningSymbolFactorTransport (retainedSymbols C D j slot) theta ∧
      SymbolBackstepStable (retainedSymbols C D j slot) := by
  obtain ⟨factor, positive, fixed, bounds⟩ := retainedOwningTail_factorsBeforeCeiling C D j slot
  obtain ⟨_, _, _, stable⟩ := retainedSymbols_sources C D j slot
  exact ⟨factor, positive, fixed, symbolTail_factorTransport (retainedOwningTail C D j slot) factor bounds, stable⟩

#print axioms retainedOwningTail_factorsBeforeCeiling
#print axioms retainedSymbols_factorsBeforeCeiling

end Hilbert16.RetestCompatibility.DerivativePassive

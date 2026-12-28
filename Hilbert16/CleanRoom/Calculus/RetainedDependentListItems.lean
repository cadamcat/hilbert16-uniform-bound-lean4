import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.ExponentialBandControls
import Hilbert16.IndependentDerivatives.SourceControls.SymbolBandRoot
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandTailItems
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailItems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.TailSideAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.GraftedBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedDependent
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolSeries
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesBand
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.SeriesFunctions
/-! # The finite items of the retained dependent symbols

The exponential root estimates use the same symbol demand as the other
terms of the dependent series. This reads the finite items independently
of the numerical controls and the ordinary room.
Source: `04-calculus.tex:141–158,291–313,315–402`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected exponential roots use the recorded symbol demand before estimates are evaluated. -/
theorem expRoots_listItemsRead (C : PacketCore Tag F n b) (D : PacketData C) : ExpRootsListItemsRead C D := by
  intro p hp hp0 l next control hnext R R' hR hR' same
  obtain ⟨_, _, _, _, demand⟩ := (expBackgroundBandEstimates_with_source_controls_items C D p hp hp0 l next control hnext
    (graftBand (expBackgroundBandData C D p hp hp0 l next control))).choose_spec
  rw [demand R hR, demand R' hR']
  exact symbolDemand_agreeOnItems_room C p hp same

/-- The actual graft selected for a dependent symbol reads only the finite list items. -/
theorem retainedDependent_listItemsRead (C : PacketCore Tag F n b) (D : PacketData C) :
    DependentListItemsRead C D := by
  intro j slot hi hj σ hsource reads
  change (retainedDependent_with_sources_items C D j slot hi hj σ hsource).choose.toPacketTailCore.ListItemsRead
  obtain ⟨_, _, _, core⟩ := (retainedDependent_with_sources_items C D j slot hi hj σ hsource).choose_spec
  rw [core]
  exact graftedDependent_listItemsRead C D (expRoots_listItemsRead C D) j slot hi hj σ hsource reads

#print axioms expRoots_listItemsRead
#print axioms retainedDependent_listItemsRead

end Hilbert16.RetestCompatibility.DerivativePassive

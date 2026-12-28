import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestDerivativeStep
import Hilbert16.CleanRoom.Tools.RetestFormulaInduction
import Hilbert16.CleanRoom.Tools.RetestScaleFactors
import Hilbert16.CleanRoom.Tools.RetestSymbolDescent
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The formula comparison from retained backgrounds and displayed monomials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- The outstanding operation-level formula laws follow from the full
retained dependent background arrays and the displayed monomial tree
comparison. The independent derivative uses its actual selected
owning-symbol recursion, including the later-scale factors. -/
theorem formulaSeriesLeaves_of_background_monomial (background : p.BackgroundSeries)
    (monomial : ∀ {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b},
      PacketRestriction E.field.core C → PacketRestriction D.field.core C' →
      ∀ γ sign, ((taylorTree C' (extendScaleCoefficient p.node γ)).array sign).toHahnSeries =
        p.reindexSeries (((taylorTree C γ).array sign).toHahnSeries)) : p.FormulaSeriesLeaves := by
  constructor
  · intro C Q C' Q' oldCut newCut γ old new sign
    rw [old.2,new.2]
    exact monomial oldCut newCut γ sign
  · intro C Q C' Q' oldCut newCut retained i old new
    apply p.derivativeStep_series_of_dependent_symbols retained i old new
    intro oldLaw newLaw j dep sign
    have bg (l : Fin E.m) (dep : l ∉ range E.F.freeNode) (sign : Bool) :
        ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
          p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries := by
      rw [oldCut.backgroundAtlas,newCut.backgroundAtlas]
      exact background l dep sign
    exact p.symbols_series_of_scale_factors oldLaw newLaw i bg
      (fun i _ hi hi' l hl d hl' d' => p.retainedScaleSeries_of_monomial oldLaw.choose newLaw.choose bg
        (monomial oldCut newCut) i hi hi' l hl d hl' d') j sign

#print axioms formulaSeriesLeaves_of_background_monomial

end Hilbert16.CleanRoom.Retention

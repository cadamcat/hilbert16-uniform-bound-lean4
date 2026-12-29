import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.Blueprint.FlagCalculus.CertifiedBackgroundTransport
import Hilbert16.Blueprint.RealLiftFiniteBoundsCopies
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.TerminalAtlas.InitialChartCore

/-!
# `PacketTargets.value_zero_of_actualValue_zero`

One declaration of `Hilbert16.Blueprint.Elimination.ExactZeroCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

/-- Vanishing target actual values vanish as real field values at the target
points. Source: `03-separation.tex:222–227`; `05-elimination.tex:1106–1135`. -/
theorem PacketTargets.value_zero_of_actualValue_zero
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {R : PacketRequest m n k b}
    (T : PacketTargets P.core R) (q : ℕ)
    (h0 : T.actualValue q = 0) : P.value (T.point q) = 0 := by
  have hx : T.point q ∈ P.core.realDomain := T.point_admissible q
  have htag : P.core.central.tag (T.central q).representative =
      P.core.central.tag (P.core.realCentral (T.point q) hx).representative := by
    rw [(T.central q).same_lift,
      (P.core.realCentral (T.point q) hx).same_lift, T.lift_real]
  have hmem : (fun j => ((T.point q j : ℝ) : ℂ)) ∈
      P.core.central.domain (T.central q).representative ∩
        P.core.central.domain
          (P.core.realCentral (T.point q) hx).representative :=
    ⟨(T.central q).contains, (P.core.realCentral (T.point q) hx).contains⟩
  have heq : (T.central q).value = (P.core.realCentral (T.point q) hx).value :=
    P.core.central.overlap _ _ htag hmem
  have h0' : (T.central q).value = 0 := h0
  have hPv : ((P.value (T.point q) : ℝ) : ℂ) = 0 := by
    rw [← P.actual (T.point q) hx, ← heq]
    exact h0'
  exact_mod_cast hPv

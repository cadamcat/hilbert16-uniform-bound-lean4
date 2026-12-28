import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Tails
/-! # Source factors for full band-root bounds

Source: 03-separation.tex:91–112,174–204; 04-calculus.tex:356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The factor is fixed before the family, and its certificate accompanies
the same full bound, including the band transitions. -/
def BandRootFactorTransport {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} {BA : BandAtlas BD}
    (RE : BandRootEstimates BA) (theta : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b) (hW : (RE.demand R hR).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) (K : ℝ),
    PacketLabelGrowth A E (RE.demand R hR) K → RE.sideNeed R K ≤ R.minimumSideWeight →
      ∃ TB : OwningSymbols.TailBoundsOn (bandPart i π R) BA.atlas A E B
          (fun a => RE.evaluate R hR W hW (A.test a) (E a)),
        TailSourceFactorOutput B TB.toTailLabelBoundsOn (theta R)

end Hilbert16.IndependentDerivatives

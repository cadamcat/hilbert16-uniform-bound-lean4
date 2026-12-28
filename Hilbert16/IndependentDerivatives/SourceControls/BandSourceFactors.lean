import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BandRootFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.BandBoundsFactors
import Hilbert16.IndependentDerivatives.SourceControls.Pending.BandFactorMinimum
import Hilbert16.IndependentDerivatives.SourceControls.Pending.TailFactorMonotone
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.PolyAssemblyBase
/-! # Band assembly from retained root and child sources

Source: 03-separation.tex:91–112,174–204; 04-calculus.tex:356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Choose the actual full root and child bounds with their certificates,
then assemble those same bounds at the positive factor of the finite request.
All input suppliers use the original band data and the same differentiated
bounds; their thresholds, losses, reserves and transitions remain present. -/
theorem bandTail_factorTransport
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    {BD : BandData C D i hi π root} (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (thetaRoot : PacketRequest m n k b → ℝ)
    (thetaChild : ℝ → PacketRequest m n k b → ℝ)
    (hpositiveRoot : ∀ R, 0 < thetaRoot R)
    (hpositiveChild : ∀ a R, 0 < thetaChild a R)
    (hroot : BandRootFactorTransport RE thetaRoot)
    (hchild : ∀ a, TailFactorTransport (BD.tail a) (thetaChild a)) :
    TailFactorTransport (bandTailCoreOf BA RE) (bandSourceFactor i π thetaRoot thetaChild) := by
  classical
  intro R hR hG W hW ι A E B K hGrow hSide
  have factors := bandSourceFactor_spec i π thetaRoot thetaChild R
    (hpositiveRoot R) (fun a _ => hpositiveChild a (childReq i π a R))
  have hrootDemand := bandRootDemand_refines BA RE R hR
  have hrootGrowth : PacketLabelGrowth A E (RE.demand R hR) K :=
    PacketLabelGrowth.of_refines hrootDemand hGrow
  have hrootSide : RE.sideNeed R K ≤ R.minimumSideWeight :=
    (bandRootSideNeed_le BA RE R K).trans hSide
  obtain ⟨Bre, hBre⟩ := hroot R hR hG W (hrootDemand.trans hW) ι A E B K
    hrootGrowth hrootSide
  have childBounds (a : ℝ) (ha : a ∈ bandChildKeys i R) :
      ∃ TB : OwningSymbols.TailBoundsOn
        (tailRequested ⟨i.val + 1, hi⟩ (Fin.snoc π a) (childReq i π a R))
        (BD.tail a).atlas A E B
        (fun t => childEval BA RE R hR a ha W hW (A.test t) (E t)),
        TailSourceFactorOutput B TB.toTailLabelBoundsOn (thetaChild a (childReq i π a R)) := by
    have hdemand := bandChildDemand_refines BA RE R hR a ha
    have hgrowth := PacketLabelGrowth.of_refines hdemand hGrow
    have hside : (BD.tail a).sideNeed (childReq i π a R) K ≤
        (childReq i π a R).minimumSideWeight :=
      (bandChildSideNeed_le BA RE R K a ha).trans hSide
    exact hchild a (childReq i π a R) (bandChildRequest_prefix i hi π a R)
      (bandChildRequest_guarded hG a) W (hdemand.trans hW) ι A E B K hgrowth hside
  let Bch := fun a ha => (childBounds a ha).choose
  refine ⟨bandBoundsFromInputs BA RE R hR W hW ι A E B Bre Bch, ?_⟩
  exact bandBoundsFromInputs_factor_output BA RE R hR W hW ι A E B Bre Bch
    (bandSourceFactor i π thetaRoot thetaChild R)
    (hBre.mono factors.1.le factors.2.1)
    (fun a ha => (childBounds a ha).choose_spec.mono factors.1.le (factors.2.2 a ha))

end Hilbert16.IndependentDerivatives

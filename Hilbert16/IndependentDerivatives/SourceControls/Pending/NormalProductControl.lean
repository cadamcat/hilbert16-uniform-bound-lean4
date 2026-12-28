import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.NormalTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
/-! # Selecting the two bounds for a tail product

Source: 04-calculus.tex:245–313,356–402,407–429.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n+k)}

/-- At the requests of this convolution choose the two full bounds
with the estimates for the actual competing jets. The factor estimates
are selected before taking the smaller positive precisions.
Source: 03-separation.tex:91–112,174–205 and 04-calculus.tex:245–313,407–429. -/
def NormalProductControl
    (X : PacketTailCore C D p π g) (Y : PacketTailCore C D p π' h)
    (hX : NormalAtlas p π X.atlas) (hY : NormalAtlas p π' Y.atlas) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R), TailUsesGuarded R →
    ∀ (W : PacketRequest m n k b) (hW : (productLeafDemand X Y hX hY R hR).Refines W)
      (ι : Type) (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
      (B : DifferentiatedPacketBounds A E) (K : ℝ),
      PacketLabelGrowth A E (leftDemand X Y hX hY R hR) K →
      PacketLabelGrowth A E (rightDemand X Y hX hY R hR) K →
      X.sideNeed (factorRequest X.atlas Y.atlas true R) K ≤ R.minimumSideWeight →
      Y.sideNeed (factorRequest X.atlas Y.atlas false R) K ≤ R.minimumSideWeight →
      ∃ (U : OwningSymbols.TailBoundsOn
            (tailRequested p π (factorRequest X.atlas Y.atlas true R)) X.atlas A E B
            (fun i => X.evaluate _ ((factorSpec hX hY).tail true R hR) W
              ((leftLeafDemand_refines X Y hX hY R hR).trans hW) (A.test i) (E i)))
        (V : OwningSymbols.TailBoundsOn
            (tailRequested p π' (factorRequest X.atlas Y.atlas false R)) Y.atlas A E B
            (fun i => Y.evaluate _ ((factorSpec hX hY).tail false R hR) W
              ((rightLeafDemand_refines X Y hX hY R hR).trans hW) (A.test i) (E i))),
        ProductMultiplierControl (tailRequested p (π + π') R)
          U.toTailLabelBoundsOn V.toTailLabelBoundsOn

/-- Take the control after restricting each input to its prefix path.
Source: 04-calculus.tex:245–268,407–429. -/
def TailProductControl
    (X : PacketTailCore C D p π g) (Y : PacketTailCore C D p π' h) : Prop :=
  NormalProductControl (normalTailCoreOf X) (normalTailCoreOf Y)
    (normalTailCoreOf_spec X).2.1 (normalTailCoreOf_spec Y).2.1

/-- At each finite demand, the same choices which retain the original
source data pay for both multiplier estimates.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
theorem normalProductControl_of_origins
    {X : PacketTailCore C D p π g} {Y : PacketTailCore C D p π' h}
    (hX : NormalAtlas p π X.atlas) (hY : NormalAtlas p π' Y.atlas)
    {θ φ : PacketRequest m n k b → ℝ}
    (hx : TailFactorTransport X θ) (hy : TailFactorTransport Y φ) :
    NormalProductControl X Y hX hY := by
  intro R hR hG W hW ι A E B K gx gy sx sy
  have fs := factorSpec hX hY
  obtain ⟨U, hu⟩ := hx _ (fs.tail true R hR) (fs.guarded true R hG) W
    ((leftLeafDemand_refines X Y hX hY R hR).trans hW) ι A E B K gx sx
  obtain ⟨V, hv⟩ := hy _ (fs.tail false R hR) (fs.guarded false R hG) W
    ((rightLeafDemand_refines X Y hX hY R hR).trans hW) ι A E B K gy sy
  exact ⟨U, V, productMultiplierControl_of_origins _ hu hv⟩

/-- Normalization transports the two selected origin proofs before
the actual terms of the convolution are formed.
Source: 04-calculus.tex:245–268,407–429. -/
theorem tailProductControl_of_origins
    {X : PacketTailCore C D p π g} {Y : PacketTailCore C D p π' h}
    {θ φ : PacketRequest m n k b → ℝ}
    (hx : TailFactorTransport X θ) (hy : TailFactorTransport Y φ) :
    TailProductControl X Y :=
  normalProductControl_of_origins (normalTailCoreOf_spec X).2.1 (normalTailCoreOf_spec Y).2.1
    (normalTail_factorTransport X θ hx) (normalTail_factorTransport Y φ hy)

/-- If the left factor has bounded jets, no origin need be chosen for
the right factor. Its terms are multiplied by those bounded jets.
Source: 04-calculus.tex:356–363,407–415. -/
theorem normalProductControl_of_bounded_left
    {X : PacketTailCore C D p π g} (Y : PacketTailCore C D p π' h)
    (hX : NormalAtlas p π X.atlas) (hY : NormalAtlas p π' Y.atlas)
    {θ : PacketRequest m n k b → ℝ}
    (hx : TailFactorTransport X θ) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ R hR W hW (T : PacketTest F n b W) (E : PacketEvaluation C T)
      sign (j : Fin m) (α : Space j.val) w z,
      logPlusNorm (((X.evaluate R hR W hW T E).raw sign ⟨j.castSucc, α⟩).jet w z) ≤ c) :
    NormalProductControl X Y hX hY := by
  intro R hR hG W hW ι A E B K gx gy sx sy
  have fs := factorSpec hX hY
  obtain ⟨U, hu⟩ := hx _ (fs.tail true R hR) (fs.guarded true R hG) W
    ((leftLeafDemand_refines X Y hX hY R hR).trans hW) ι A E B K gx sx
  obtain ⟨V⟩ := Y.bounds _ (fs.tail false R hR) (fs.guarded false R hG) W
    ((rightLeafDemand_refines X Y hX hY R hR).trans hW) ι A E B K gy sy
  refine ⟨U, V, hu.multiplier_control _ _, tailMultiplierControl_of_bounded _ _ _ hc ?_⟩
  intro i
  exact bound _ (fs.tail true R hR) W
    ((leftLeafDemand_refines X Y hX hY R hR).trans hW) (A.test i) (E i)

end Hilbert16.IndependentDerivatives

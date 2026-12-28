import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SelectedLeafRoom
import Hilbert16.OwningSymbols.Tails
/-! # Product demands from separately prepared tails -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C₁ C₂ : PacketCore Tag F n b} {D₁ : PacketData C₁} {D₂ : PacketData C₂}
  {p : Fin m} {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
  (T₁ : PacketTailCore C₁ D₁ p π g) (T₂ : PacketTailCore C₂ D₂ p π' h)
  (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)

/-- The requested product and the finite demands of its two actual factors.
Source: 03-separation.tex:91 to 03-separation.tex:112; 04-calculus.tex:245 to 04-calculus.tex:313. -/
def pairedProductDemand (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R) :
    PacketRequest m n k b :=
  unionReq (unionReq (tailRequested p (π + π') R)
    (T₁.demand (factorRequest T₁.atlas T₂.atlas true R) ((factorSpec hN₁ hN₂).tail true R hR)))
    (T₂.demand (factorRequest T₁.atlas T₂.atlas false R) ((factorSpec hN₁ hN₂).tail false R hR))

open Classical in
/-- The finite labels used when cutting the ordinary room of the product.
Source: 04-calculus.tex:157 to 04-calculus.tex:158 and 04-calculus.tex:280 to 04-calculus.tex:313. -/
def pairedProductCutLabels (R : PacketRequest m n k b) : Finset (Bool × PacketLabel m) :=
  factorCutLabels T₁.atlas T₂.atlas true p π R ∪
    factorCutLabels T₁.atlas T₂.atlas false p π' R

/-- Fit the common request into the ordinary domains of the selected
terminal coefficients of both factors. Source: 04-calculus.tex:46 to 04-calculus.tex:77 and 04-calculus.tex:280 to 04-calculus.tex:313. -/
def pairedProductLeafDemand (R : PacketRequest m n k b) (hR : PrefixTailRequest p (π + π') R) :
    PacketRequest m n k b :=
  leafRoomRequestSelected [T₁.atlas, T₂.atlas] (pairedProductCutLabels T₁ T₂ R)
    (pairedProductDemand T₁ T₂ hN₁ hN₂ R hR)

/-- The common fitted request retains the product demand.
Source: 03-separation.tex:91 to 03-separation.tex:112; 04-calculus.tex:280 to 04-calculus.tex:313. -/
theorem pairedProductLeafDemand_refines (R : PacketRequest m n k b)
    (hR : PrefixTailRequest p (π + π') R) :
    (pairedProductDemand T₁ T₂ hN₁ hN₂ R hR).Refines (pairedProductLeafDemand T₁ T₂ hN₁ hN₂ R hR) :=
  leafRoomRequestSelected_refines _ _ _

/-- The fitted request retains the original output labels and uses.
Source: 03-separation.tex:91 to 03-separation.tex:112; 04-calculus.tex:280 to 04-calculus.tex:313. -/
theorem pairedProductLeafDemand_refines_tail (R : PacketRequest m n k b)
    (hR : PrefixTailRequest p (π + π') R) :
    (tailRequested p (π + π') R).Refines (pairedProductLeafDemand T₁ T₂ hN₁ hN₂ R hR) :=
  ((unionReq_refines_left _ _).trans (unionReq_refines_left _ _)).trans
    (pairedProductLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR)

/-- The common fitted request retains the left factor's original demand.
Source: 03-separation.tex:91 to 03-separation.tex:112; 04-calculus.tex:280 to 04-calculus.tex:313. -/
theorem pairedProductLeafDemand_refines_left (R : PacketRequest m n k b)
    (hR : PrefixTailRequest p (π + π') R) :
    (T₁.demand (factorRequest T₁.atlas T₂.atlas true R) ((factorSpec hN₁ hN₂).tail true R hR)).Refines
      (pairedProductLeafDemand T₁ T₂ hN₁ hN₂ R hR) :=
  ((unionReq_refines_right _ _).trans (unionReq_refines_left _ _)).trans
    (pairedProductLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR)

/-- The common fitted request retains the right factor's original demand.
Source: 03-separation.tex:91 to 03-separation.tex:112; 04-calculus.tex:280 to 04-calculus.tex:313. -/
theorem pairedProductLeafDemand_refines_right (R : PacketRequest m n k b)
    (hR : PrefixTailRequest p (π + π') R) :
    (T₂.demand (factorRequest T₁.atlas T₂.atlas false R) ((factorSpec hN₁ hN₂).tail false R hR)).Refines
      (pairedProductLeafDemand T₁ T₂ hN₁ hN₂ R hR) :=
  (unionReq_refines_right _ _).trans (pairedProductLeafDemand_refines T₁ T₂ hN₁ hN₂ R hR)

end Hilbert16.OwningSymbols

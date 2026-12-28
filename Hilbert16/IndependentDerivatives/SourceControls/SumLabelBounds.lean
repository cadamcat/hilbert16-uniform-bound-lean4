import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.SumLabelBounds
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
/-! # Literal source bounds for sums of tails

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus Classical Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Use the literal sum of the two supported lists, retaining each local
cutoff and its cost together with the common growth estimates.
Source: 03-separation.tex:174–205 and 04-calculus.tex:245–313,407–453. -/
def sumLabelBoundsOfInputs {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (L₁ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas (E a))
    (L₂ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas (E a))
    (Ls : ∀ a, TailEvalOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) (E a))
    (hL : ∀ a, SumEvalSpec (L₁ a) (L₂ a) (Ls a))
    (TB₁ : OwningSymbols.TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas A E B L₁)
    (TB₂ : OwningSymbols.TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas A E B L₂) :
    TailLabelBoundsOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) A E B Ls :=
  sumLabelBoundsData T₁ T₂ R A E B L₁ L₂ Ls hL TB₁ TB₂

end Hilbert16.IndependentDerivatives

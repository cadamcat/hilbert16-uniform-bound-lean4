import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.OwningSymbols.Pending.ArithmeticHeldLaws
import Hilbert16.IndependentDerivatives.SourceControls.SumTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.ProductTailTransport
/-! # Held preparation of coefficient tails

Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:245–268,280–304,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open private tailRequested_keepsOwnedEntryPrefixesAt
  from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}

/-- A tail that requests the input and its two roots has the two held
preparation laws and the input origins of its terminal labels and earlier uses. -/
theorem PacketTailCore.heldRequestLaws_of_tailRequested (T : PacketTailCore C D p π g)
    (shape : ∀ R (hR : PrefixTailRequest p π R), T.demand R hR = tailRequested p π R) :
    T.HeldRequestLaws := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L R hL hR _ kept _
    rw [shape L hL, shape R hR]
    exact (tailRequested_heldDemandsKept p π kept).2
  · intro L R hL hR _ _ _ j _ _ entry
    rw [shape L hL, shape R hR]
    exact tailRequested_keepsOwnedEntryPrefixesAt p π entry
  · intro R hR
    rw [shape R hR]
    exact tailRequested_labelsAtOrAfter hR
  · intro R hR
    rw [shape R hR]
    exact tailRequested_terminalLabelsFrom p π R
  · intro R hR
    rw [shape R hR]
    exact fun u used _ => ⟨u, used, rfl, rfl⟩

/-- A coefficient preparation keeps the held item and prefix laws, and it
uses a derivative-word demand monotone in the input word set. -/
def CoefTail.HeldPreparation (x : CoefTail C D p π) : Prop :=
  x.tail.HeldRequestLaws ∧ TailDemandReadsWords x.tail

theorem CoefTail.zero_heldPreparation : (CoefTail.zero C D p π).HeldPreparation := by
  refine ⟨PacketTailCore.heldRequestLaws_of_tailRequested _ (fun _ _ => rfl), ?_⟩
  exact fun _ _ paid => paid

theorem CoefTail.const_heldPreparation (c : ℂ) : (CoefTail.const C D p π c).HeldPreparation := by
  refine ⟨PacketTailCore.heldRequestLaws_of_tailRequested _ (fun _ _ => rfl), ?_⟩
  exact fun _ _ paid => paid

theorem CoefTail.cast_heldPreparation {x : CoefTail C D p π} {same : π = π'}
    (source : x.HeldPreparation) : (x.cast same).HeldPreparation := by
  subst π'
  exact source

end Hilbert16.OwningSymbols

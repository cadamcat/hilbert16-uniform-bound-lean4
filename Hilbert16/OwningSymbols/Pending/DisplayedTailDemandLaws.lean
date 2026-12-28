import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedHistoryHeldCuts
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.OwningSymbols.FiniteRequestHeld
import Hilbert16.OwningSymbols.Pending.BackgroundRequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.BandTerminalOrigins
import Hilbert16.OwningSymbols.Pending.DisplayedDemandAtPrefix
import Hilbert16.OwningSymbols.Pending.DisplayedEnteringLabels
import Hilbert16.OwningSymbols.Pending.DisplayedFixedOrigins
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Held demands of the displayed monomial tail

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304,315–354.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open private tailRequested_isPrefix from Hilbert16.OwningSymbols.Pending.BandTailCore
open private tailRequested_keepsOwnedEntryPrefixesAt from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected displayed subtree reads the actual Taylor occurrences, with
its fixed earlier zero items supplied by the packet core. -/
theorem PacketTailCore.heldWithZeros_of_displayedDemand {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p 0 g) (γ : Space m) (zero : ∀ j : Fin m, j.val < p.val → γ j = 0)
    (scale : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scale sign j l))
    (demand : ∀ R (hR : PrefixTailRequest p 0 R),
      T.demand R hR = displayedSourceRequest F C γ scale scaleRep (tailRequested p 0 R)) : T.HeldWithZeros := by
  let source := displayedSourceRequest F C γ scale scaleRep
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L R hL hR _ kept _
    rw [demand L hL, demand R hR]
    change HeldItemsCovered (withZeros C (source (tailRequested p 0 L))) (source (tailRequested p 0 R))
    exact heldItemsCovered_refine_left (withZeros_refines C _) rfl
      (displayedSourceRequest_heldItems C γ scale scaleRep (tailRequested_heldDemandsKept p 0 kept).2)
  · intro L R hL hR _ kept _ j joined _ input
    rw [demand L hL, demand R hR]
    change OwnedEntryPrefixesAt j (withZeros C (source (tailRequested p 0 L))) (source (tailRequested p 0 R))
    exact displayedSourceRequest_keepsOwnedEntryPrefixesAt C γ scale scaleRep joined
      (tailRequested_heldDemandsKept p 0 kept).2
      (tailRequested_keepsOwnedEntryPrefixesAt p (0 : Space p.val) input)
  · intro R hR x used early
    rw [demand R hR] at used
    exact displayedSourceLabels_earlierReserved C γ scale (tailRequested_isPrefix hR) zero used early
  · intro R hR
    rw [demand R hR]
    change TerminalLabelsFrom R (source (tailRequested p 0 R))
    intro ⟨x, used, terminal⟩
    exact tailRequested_terminalLabelsFrom p 0 R
      ⟨x, displayedSourceLabels_terminalOrigin C γ scale used terminal, terminal⟩
  · intro R hR u used early
    rw [demand R hR] at used
    exact displayedSourceUses_earlierOrigin C γ scale (tailRequested_isPrefix hR) zero used early

/-- At every earlier zero prefix, the displayed subtree's items reaching
that depth agree with the parent band. -/
theorem PacketTailCore.preservesZeroAtOrBeyond_of_displayedDemand {C : PacketCore Tag F n b} {D : PacketData C}
    {j p : Fin m} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p 0 g)
    (earlier : j ≤ p) (γ : Space m)
    (zero : ∀ a : Fin m, a.val < p.val → γ a = 0)
    (scale : Bool → (l : Fin m) → LaterRate l → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign l h, OrdinaryCoefficient n b (scale sign l h))
    (demand : ∀ R (hR : PrefixTailRequest p 0 R),
      T.demand R hR = displayedSourceRequest F C γ scale scaleRep (tailRequested p 0 R)) :
    T.PreservesRequestPrefixAtOrBeyond j 0 := by
  intro R hR input
  rw [demand R hR]
  have root : UnderPrefix j 0 (⟨p.castSucc, 0⟩ : PacketLabel m) :=
    ⟨Fin.le_iff_val_le_val.mp earlier, fun _ => rfl⟩
  exact displayedSourceRequest_underZeroAtOrBeyond C γ
    (fun a ha => zero a (ha.trans_le (Fin.le_iff_val_le_val.mp earlier))) scale scaleRep
    (tailRequested_underPrefix input root)

#print axioms PacketTailCore.heldWithZeros_of_displayedDemand
#print axioms PacketTailCore.preservesZeroAtOrBeyond_of_displayedDemand

end Hilbert16.OwningSymbols

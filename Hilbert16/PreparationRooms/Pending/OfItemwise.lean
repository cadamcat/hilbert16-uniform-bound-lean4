import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PreparationRooms.Kept
import Hilbert16.Retest.FormalArray
/-! # Fitted-room retention from itemwise room cuts -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Introduce K,L,O and the hypotheses of the kept-room clause.
Apply hroom to V=O.ordinary.larger and W=O.ordinary.smaller. The room's
closure_inside and subset_closure give W ⊆ V. The last conjunct of the fit
gives every new-item guard: K.overlay O keeps K's labels, transitions and
uses and O's ordinary room. The room components of (prep K).Refines O put
each point of O in the relevant intersection in hroom's conclusion.
Source: 03-separation.tex:91–112,1146–1162; 04-calculus.tex:46–77,95–127.
Constants: none. -/
/-- The itemwise intersection law of a specified preparation supplies its
fitted-room retention clause. The stronger room law is an explicit input.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
theorem PreparationKeepsFittedRoomsIn.of_itemwise
    {Q : PacketCore Tag F n b}
    {prep : PacketRequest m n k b → PacketRequest m n k b}
    (hroom : ∀ K L : PacketRequest m n k b, K.Refines L →
      ∀ V W : Set (ComplexSpace n),
        V ⊆ L.ordinary.larger → W ⊆ L.ordinary.smaller → W ⊆ V →
        (∀ U, PacketRequest.NewItemDomain Q K L U → closure V ⊆ U) →
        (prep K).ordinary.larger ∩ V ⊆ (prep L).ordinary.larger ∧
        (prep K).ordinary.smaller ∩ W ⊆ (prep L).ordinary.smaller) :
    PreparationKeepsFittedRoomsIn Q prep := by
  intro K L O hKL hW hV hfit hprep
  have hWV : O.ordinary.smaller ⊆ O.ordinary.larger :=
    fun z hz => O.ordinary.closure_inside (subset_closure hz)
  have hguard : ∀ U, PacketRequest.NewItemDomain Q K L U →
      closure O.ordinary.larger ⊆ U :=
    fun U hU => hfit.2.2 U hU
  obtain ⟨hLargerCut, hSmallerCut⟩ :=
    hroom K L hKL O.ordinary.larger O.ordinary.smaller hV hW hWV hguard
  unfold PacketRequest.Refines at hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hSmallerRoom, hLargerRoom, -⟩ := hprep
  exact ⟨fun z hz => hSmallerCut ⟨hSmallerRoom hz, hz⟩,
    fun z hz => hLargerCut ⟨hLargerRoom hz, hz⟩⟩

end Hilbert16.Blueprint

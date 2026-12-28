import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionEval
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionResponse
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.OrdinaryProducers.SectionSource
/-!
# Jet identities along the ordinary zero section

A raw or background jet of the projected evaluation is the old jet of the
embedded word. Requested background labels survive the request pullback.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

variable {n k : ℕ}

/-- A projected raw jet is the old raw jet of the embedded word. -/
theorem projectPacketEvaluation_raw_jet
    {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((projectPacketEvaluation U hsec E).raw sign α).jet word z =
      (E.raw sign α).jet (embedZeroSectionWord n k word) z :=
  sectionLiftedEvaluation_jet (funext (projectPacketTest_input U hsec)) (E.raw sign α) word z

/-- A projected background-raw jet is the old jet of the embedded word. -/
theorem projectPacketEvaluation_backgroundRaw_jet
    {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((projectPacketEvaluation U hsec E).backgroundRaw l sign α).jet word z =
      (E.backgroundRaw l sign α).jet (embedZeroSectionWord n k word) z :=
  sectionLiftedEvaluation_jet (funext (projectPacketTest_input U hsec))
    (E.backgroundRaw l sign α) word z

/-- A projected background jet is the old background jet of the embedded word. -/
theorem projectPacketEvaluation_background_jet
    {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
    {U : PacketTest F (n + 1) (0 : Space (n + 1)) W}
    (hsec : ∀ z : ℂ, U.ordinary.value z =
      complexOrdinarySection n (complexOrdinaryProjection n (U.ordinary.value z)))
    (E : PacketEvaluation C U) (sign : Bool) (j l : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((projectPacketEvaluation U hsec E).background sign j l).jet word z =
      (E.background sign j l).jet (embedZeroSectionWord n k word) z :=
  sectionLiftedEvaluation_jet (funext (projectPacketTest_input U hsec))
    (E.background sign j l) word z

/-- A requested background label survives the request pullback. -/
theorem requestedBackground_of_pullback {m : ℕ}
    (W : PacketRequest m (n + 1) k (0 : Space (n + 1)))
    {sign : Bool} {j : Fin m} {α : Space j.val} {l : Fin m}
    (h : RequestedBackgroundLabel (pullbackPacketRequest W) sign j α l) :
    RequestedBackgroundLabel W sign j α l := by
  unfold RequestedBackgroundLabel at h ⊢
  rcases h with ⟨u, hu, hrest⟩
  exact ⟨u, (by simpa [pullbackPacketRequest] using hu), hrest⟩

end Hilbert16.OrdinaryProducers

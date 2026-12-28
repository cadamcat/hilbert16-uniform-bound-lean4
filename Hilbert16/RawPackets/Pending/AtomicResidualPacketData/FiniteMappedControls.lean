import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameGrowthControl
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FrameMaps.FiniteMapDomainPreparation
import Hilbert16.FrameMaps.FiniteSourcePreparation
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.RoomRetention
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.MappedRooms
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.PreparationFits
/-! # Controls of one finite retained map library preparation

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–354.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AtomicResidualPacketData
open Set Hilbert16.Blueprint Hilbert16.FrameMaps Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Compose the native prefix with precisely the given maps at their actual
raised source requests. The same literal finite preparation has fixed guards
for full fits and for retention of both ordinary boxes.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–354. -/
theorem finiteMappedPreparation_controls (C : PacketCore Tag F n b)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (domains : PreparationDomainPullbacks C prepare)
    (fits : GuardedPreparationFits C prepare)
    (keeps : NativeFiniteRooms.KeepsRooms C prepare)
    (r : ℕ) (Q : Fin r → PacketCore Tag F n b)
    (M : ∀ j, PreparedPacketEvaluationMap C (Q j))
    (growth : Fin r → PacketRequest m n k b → ℝ)
    (mapDomains : ∀ j, PreparationDomainPullbacks C (M j).prepare) :
    let prepared := frameFiniteMapLibraryPreparation r prepare (fun _ => C) Q M growth
    GuardedPreparationFits C prepared ∧ NativeFiniteRooms.KeepsRooms C prepared := by
  let source := fun (j : Fin r) (R : PacketRequest m n k b) =>
    (M j).prepare ((M j).raised (growth j) R)
  have hliteral : frameFiniteMapLibraryPreparation r prepare (fun _ => C) Q M growth =
      frameFiniteSourceLibraryPreparation r prepare source :=
    frameFiniteMapLibraryPreparation_eq_sources r prepare (fun _ => C) Q M growth source
      (fun _ _ => rfl)
  have hsourceFits : ∀ j, GuardedPreparationFits C (source j) := by
    intro j
    exact GuardedPreparationFits.raisedMap C (Q j) (M j)
      (fun R => (M j).sideNeed R (growth j ((M j).prepare R)))
  have hsourceDomains : ∀ j, PreparationDomainPullbacks C (source j) := by
    intro j
    exact preparedRaisedMap_domainPullbacks C (Q j) (M j) (mapDomains j)
      (fun R => (M j).sideNeed R (growth j ((M j).prepare R)))
  have hsourceKeeps : ∀ j, NativeFiniteRooms.KeepsRooms C (source j) := by
    intro j
    obtain ⟨Y, hY⟩ := preparedMapGuardedRooms_exists C C (Q j) (M j)
    refine ⟨Y, ?_⟩
    intro K L hs hl hpay
    simp only [source, PreparedPacketEvaluationMap.raised,
      (M j).prepare_raiseSideWeight] at hs hl ⊢
    exact hY K L hs hl hpay
  have hsourceShrinks : ∀ j, NativeFiniteRooms.ShrinksRooms (source j) := by
    intro j R
    have h := (M j).refines ((M j).raised (growth j) R)
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hs, hl, _⟩
    exact ⟨hs, hl⟩
  have hshrinks : NativeFiniteRooms.ShrinksRooms prepare := by
    intro R
    rcases refines R with ⟨_, _, _, _, _, _, _, _, _, _, _, hs, hl, _⟩
    exact ⟨hs, hl⟩
  have hfiniteFits := (GuardedPreparationFits.finite C r prepare source
    fits refines hsourceFits hsourceDomains).1
  have hfiniteKeeps := (NativeFiniteRooms.KeepsRooms.finite C r prepare source
    keeps hshrinks domains hsourceKeeps hsourceShrinks hsourceDomains).1
  simpa only [hliteral] using And.intro hfiniteFits hfiniteKeeps

end Hilbert16.RawPackets.AtomicResidualPacketData

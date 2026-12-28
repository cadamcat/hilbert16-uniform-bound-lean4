import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
/-! # The background tail demand of requests of the same shape have the same shape -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The background tail demand of requests of the same shape have the same shape. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
theorem backgroundTailDemand_sameShape (V : PacketAtlas Tag F n b) (l p : Fin m) (π : Space p.val)
    {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') :
    (backgroundRoomDemand V l p π L).SameGrowthShape
      (backgroundRoomDemand V l p π L') := by
  unfold PacketRequest.SameGrowthShape at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  change (backgroundDemand l p π L).labels = (backgroundDemand l p π L').labels ∧
    (backgroundDemand l p π L).domainUses = (backgroundDemand l p π L').domainUses ∧
    L.transitions = L'.transitions ∧ L.derivatives = L'.derivatives
  classical
  have membershipTest : (fun u : PacketDomainUse m => decide (u ∉ L.domainUses)) =
      (fun u => decide (u ∉ L'.domainUses)) := by
    funext u
    by_cases mem : u ∈ L.domainUses
    · have mem' := h2 ▸ mem
      simp [mem, mem']
    · have mem' := h2 ▸ mem
      simp [mem, mem']
  simp only [backgroundDemand, backgroundGeneratedUses, tailRequested, membershipTest,
    h1, h2, h3, h4, and_self]

end Hilbert16.OwningSymbols

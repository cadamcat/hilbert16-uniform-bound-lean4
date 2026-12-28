import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Tails
/-! # Adding the two roots keeps equal shapes equal -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Adding the two roots keeps equal shapes equal. Source: 03-separation.tex:93–103; 04-calculus.tex:101–127,245–313. -/
theorem tailRequested_sameShape (p : Fin m) (π : Space p.val) {L L' : PacketRequest m n k b}
    (h : L.SameGrowthShape L') : (tailRequested p π L).SameGrowthShape (tailRequested p π L') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold PacketRequest.SameGrowthShape tailRequested
  exact ⟨by rw [h1], h2, h3, h4⟩

end Hilbert16.OwningSymbols

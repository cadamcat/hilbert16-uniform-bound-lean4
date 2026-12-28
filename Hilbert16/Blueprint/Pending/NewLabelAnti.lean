import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # A label new beyond a larger request is new beyond a smaller one

Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `rintro (⟨hl, hnot⟩ | ⟨u, hu, hnot, hs, hl⟩ | ⟨t, ht, hnot, a, ha, hcase⟩)`;
`h : R.Refines O` gives `R.labels ⊆ O.labels` (`h.1`), the uses of `R` among those of `O`
(`h.2.2.2.1`) and the transitions of `R` among those of `O` (`h.2.2.2.2.2.2.1`); in each case
the item missing from `O` is missing from `R` (`fun hR => hnot (… hR)`), and the rest is kept. -/
/-- A label that `R'` may use beyond a request `O` refining `R` is one that `R'` may use beyond
`R`: the label pairs, uses and transitions of `R` are among those of `O`.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
theorem PacketRequest.NewLabel_anti (C : PacketCore Tag F n b) {R O R' : PacketRequest m n k b}
    (h : R.Refines O) {sign : Bool} {α : PacketLabel m} :
    PacketRequest.NewLabel C O R' sign α → PacketRequest.NewLabel C R R' sign α := by
  intro hN
  unfold PacketRequest.NewLabel at hN ⊢
  rcases hN with ⟨hl, hnot⟩ | ⟨u, hu, hnot, hs, hlab⟩ | ⟨t, ht, hnot, a, ha, hcase⟩
  · left
    exact ⟨hl, fun hR => hnot (h.1 hR)⟩
  · right
    left
    exact ⟨u, hu, fun hR => hnot (h.2.2.2.1 u hR), hs, hlab⟩
  · right
    right
    exact ⟨t, ht, fun hR => hnot (h.2.2.2.2.2.2.1 t hR), a, ha, hcase⟩

end Hilbert16.Blueprint

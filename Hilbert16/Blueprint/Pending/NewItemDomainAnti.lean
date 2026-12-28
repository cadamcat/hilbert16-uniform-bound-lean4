import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # A domain new beyond a larger request is new beyond a smaller one

Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `rintro (⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩)`;
`h : R.Refines O` puts the transitions of `R` among those of `O` (`h.2.2.2.2.2.2.1`), its label
pairs among those of `O` (`h.1`) and its uses among those of `O` (`h.2.2.2.1`); in each case the
item missing from `O` is missing from `R`, and the listed domain is kept. -/
/-- A domain that `R'` adds beyond a request `O` refining `R`, through one of its items, is one
that `R'` adds beyond `R`.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
theorem PacketRequest.NewItemDomain_anti (C : PacketCore Tag F n b)
    {R O R' : PacketRequest m n k b} (h : R.Refines O) {U : Set (ComplexSpace n)} :
    PacketRequest.NewItemDomain C O R' U → PacketRequest.NewItemDomain C R R' U := by
  rintro (⟨t, ht, hnot, hU⟩ | ⟨x, hx, hnot, hU⟩ | ⟨u, hu, hnot, hU⟩)
  · exact Or.inl ⟨t, ht, fun hR => hnot (h.2.2.2.2.2.2.1 t hR), hU⟩
  · exact Or.inr (Or.inl ⟨x, hx, fun hR => hnot (h.1 hR), hU⟩)
  · exact Or.inr (Or.inr ⟨u, hu, fun hR => hnot (h.2.2.2.1 u hR), hU⟩)

end Hilbert16.Blueprint

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Transport along a finite isolation chain

Index casts retain the selected path, working anchor and lifted branches.
Source: 03-separation.tex:1065–1116,1211–1299.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem samePacketPath_trans {R₁ R₂ R₃ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    {T₃ : PacketTest F n b R₃}
    (h₁₂ : SamePacketPath T₁ T₂) (h₂₃ : SamePacketPath T₂ T₃) :
    SamePacketPath T₁ T₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1,
   h₁₂.2.2.1.trans h₂₃.2.2.1, h₁₂.2.2.2.1.trans h₂₃.2.2.2.1,
   h₁₂.2.2.2.2.1.trans h₂₃.2.2.2.2.1,
   h₁₂.2.2.2.2.2.trans h₂₃.2.2.2.2.2⟩

theorem samePacketPath_cast_right {R₁ R₂ R₃ : PacketRequest m n k b}
    {T : PacketTest F n b R₁} {U : PacketTest F n b R₂}
    {U' : PacketTest F n b R₃} (hreq : R₃ = R₂)
    (htest : hreq ▸ U' = U)
    (h : SamePacketPath T U) : SamePacketPath T U' := by
  cases hreq
  cases htest
  exact h

theorem selectedPrefix_test_cast_index {D : PacketData C}
    {V : PacketPathSupply C D} {p p' : Fin m} {ell : Space m}
    (e : p = p') (G : SelectedCoupledPrefix V p ell) :
    ∃ hreq : (V.state (e ▸ G).history).request = (V.state G.history).request,
      hreq ▸ (e ▸ G).test = G.test := by
  cases e
  exact ⟨rfl, rfl⟩

theorem selectedPrefix_test_cast_coeff {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell ell' : Space m}
    (e : ell = ell') (G : SelectedCoupledPrefix V p ell) :
    ∃ hreq : (V.state (e ▸ G).history).request = (V.state G.history).request,
      hreq ▸ (e ▸ G).test = G.test := by
  cases e
  exact ⟨rfl, rfl⟩

theorem selectedPrefix_anchor_eq_index {D : PacketData C}
    {V : PacketPathSupply C D} {p p' : Fin m} {ell : Space m}
    (e : p = p') (G : SelectedCoupledPrefix V p ell) :
    (e ▸ G).test.workingAnchor = G.test.workingAnchor := by
  cases e
  rfl

theorem selectedPrefix_anchor_eq_coeff {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell ell' : Space m}
    (e : ell = ell') (G : SelectedCoupledPrefix V p ell) :
    (e ▸ G).test.workingAnchor = G.test.workingAnchor := by
  cases e
  rfl

theorem selectedPrefix_lift_eq_index {D : PacketData C}
    {V : PacketPathSupply C D} {p p' : Fin m} {ell : Space m}
    (e : p = p') (G : SelectedCoupledPrefix V p ell) :
    ((e ▸ G).evaluation ()).lift = ((G.evaluation ()).lift) := by
  cases e
  rfl

theorem selectedPrefix_lift_eq_coeff {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell ell' : Space m}
    (e : ell = ell') (G : SelectedCoupledPrefix V p ell) :
    ((e ▸ G).evaluation ()).lift = ((G.evaluation ()).lift) := by
  cases e
  rfl


end Hilbert16.PackageProofs.FirstLeafIsolation

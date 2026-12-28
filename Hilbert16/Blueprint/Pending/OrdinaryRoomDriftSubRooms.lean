import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Vertical drift of tests with the same ordinary values and references on smaller rooms -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Obtain `⟨C, hC⟩ := h` and keep `C`. Fix `i sign j z` with `z` in the room of
`test' i` and `|z.im| ≤ 1`. Then `z` lies in the room of `test (index i)` (`hroom`), and the ordinary
value and the real reference of `test' i` are those of `test (index i)` (`hvalue i`,
`hreference i`). Rewrite them into `hC (index i) sign j z`.
source: 04-calculus.tex:49–52.
constants: the same `C`. -/
/-- Vertical drift passes to tests with the same ordinary values and real references whose rooms
lie in the old rooms, with each cut at or after the old one. This serves reindexings, restrictions of a family to later angular starts or to
narrower rooms, and changes of request that keep the ordinary functions.
Source: 04-calculus.tex:49–52. -/
theorem OrdinaryRoomDrift.of_sub_rooms {R R' : PacketRequest m n k b} {ι ι' : Type}
    {test : ι → PacketTest F n b R} (h : OrdinaryRoomDrift test)
    (test' : ι' → PacketTest F n b R') (index : ι' → ι)
    (hvalue : ∀ i, (test' i).ordinary.value = (test (index i)).ordinary.value)
    (hreference : ∀ i,
      (test' i).ordinary.real_reference = (test (index i)).ordinary.real_reference)
    (hroom : ∀ i sign (j : Fin m) z, z ∈ ((test' i).geometry.room sign j).domain →
      z ∈ ((test (index i)).geometry.room sign j).domain)
    (hcut : ∀ i, (test (index i)).workingAnchor - R.backstep ≤
      (test' i).workingAnchor - R'.backstep) :
    OrdinaryRoomDrift test' := by
  unfold OrdinaryRoomDrift at h ⊢
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun i sign j z hz hf him => ?_⟩
  have hbound := hC (index i) sign j z (hroom i sign j z hz) ((hcut i).trans hf) him
  rw [hvalue i, hreference i]
  exact hbound

end Hilbert16.Blueprint

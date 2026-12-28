import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Vertical drift of tests with the same path, geometry and ordinary functions -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Equal paths and heterogeneously equal angular geometries have equal room domains. -/
private theorem roomDomain_eq_of_heq {P Q : FreePath F} (hPQ : P = Q)
    {G : AngularGeometry P} {H : AngularGeometry Q} (hGH : HEq G H) (sign : Bool) (j : Fin m) :
    (G.room sign j).domain = (H.room sign j).domain := by
  subst hPQ
  exact congrArg (fun X : AngularGeometry P => (X.room sign j).domain) (eq_of_heq hGH)

/- Proof sketch. Obtain `⟨C, hC⟩ := h` and keep `C`. Fix `i sign j z` with `z` in the room of
`test' i` and `|z.im| ≤ 1`. The geometries are equal after `hpath i` (`AngularGeometry` depends on
the path: rewrite the path, then `eq_of_heq (hgeom i)`), so the rooms agree and `z` lies in the room
of `test i`; the ordinary value and the real reference agree (`hvalue i`, `hreference i`). Rewrite
them into `hC i sign j z`.
source: 04-calculus.tex:49–52.
constants: the same `C`. -/
/-- Vertical drift passes to tests with the same paths, geometries, ordinary values and real
references, under any change of request that keeps each cut at or after the old one.
Source: 04-calculus.tex:49–52. -/
theorem OrdinaryRoomDrift.of_sameGeometry {R R' : PacketRequest m n k b} {ι : Type}
    {test : ι → PacketTest F n b R} (h : OrdinaryRoomDrift test)
    (test' : ι → PacketTest F n b R')
    (hpath : ∀ i, (test' i).path = (test i).path)
    (hvalue : ∀ i, (test' i).ordinary.value = (test i).ordinary.value)
    (hreference : ∀ i, (test' i).ordinary.real_reference = (test i).ordinary.real_reference)
    (hgeom : ∀ i, HEq (test' i).geometry (test i).geometry)
    (hcut : ∀ i, (test i).workingAnchor - R.backstep ≤ (test' i).workingAnchor - R'.backstep) :
    OrdinaryRoomDrift test' := by
  unfold OrdinaryRoomDrift at h ⊢
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun i sign j z hz hf him => ?_⟩
  rw [roomDomain_eq_of_heq (hpath i) (hgeom i) sign j] at hz
  rw [hvalue i, hreference i]
  exact hC i sign j z hz ((hcut i).trans hf) him

end Hilbert16.Blueprint

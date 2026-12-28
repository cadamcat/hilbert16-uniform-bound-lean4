import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Room growth of tests with the same path, ordinary value and angular geometry -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The angular room of a band depends only on the free path, once the geometries over two
equal paths are related by a heterogeneous equality. -/
private lemma room_eq_of_path_heq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2)
    (sign : Bool) (j : Fin m) :
    G1.room sign j = G2.room sign j := by
  subst hp
  cases hg
  rfl

/-- The band scale of the determination depends only on the free path, once the geometries over
two equal paths are related by a heterogeneous equality. -/
private lemma scale_eq_of_path_heq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2)
    (sign : Bool) (j : Fin m) (z : ℂ) :
    (G1.determination sign j).scale j z = (G2.determination sign j).scale j z := by
  subst hp
  cases hg
  rfl

/- Proof sketch. Obtain `⟨K, hK⟩ := h` and keep `K`. For each `i`, `hpath i` and `hgeom i` give
(after `subst` of the path and `cases` of the `HEq`, as in `geometry_room_eq`,
Blueprint/Pending/BackstepFamilyBounds.lean:6) the same rooms and the same band determinations, so
room membership, the room's own scale at `z` and `enteringExceptional` are those of `test i`;
readiness reads only the path; the derivative of the ordinary value is the same (`hvalue i`).
Rewrite these into `hK i sign j z`.
source: 04-calculus.tex:46–62.
constants: the same `K`. -/
/-- Room growth passes to tests on the same paths with the same ordinary values and the same
angular geometry; the threshold is kept. This serves the families re-read at another request
(another backstep, an enlarged request) with unchanged tests, when each cut is at or after the
old one.
Source: 04-calculus.tex:46–62. -/
theorem OrdinaryRoomGrowth.of_sameGeometry {R R' : PacketRequest m n k b} {ι : Type}
    {test : ι → PacketTest F n b R} {threshold : RateThreshold m}
    (h : OrdinaryRoomGrowth test threshold) (test' : ι → PacketTest F n b R')
    (hpath : ∀ i, (test' i).path = (test i).path)
    (hvalue : ∀ i, (test' i).ordinary.value = (test i).ordinary.value)
    (hgeom : ∀ i, HEq (test' i).geometry (test i).geometry)
    (hcut : ∀ i, (test i).workingAnchor - R.backstep ≤ (test' i).workingAnchor - R'.backstep) :
    OrdinaryRoomGrowth test' threshold := by
  unfold OrdinaryRoomGrowth at h ⊢
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun i sign j z hz hf hready => ?_⟩
  have hroom : (test' i).geometry.room sign j = (test i).geometry.room sign j :=
    room_eq_of_path_heq (hpath i) (hgeom i) sign j
  have hscale : ((test' i).geometry.determination sign j).scale j z =
      ((test i).geometry.determination sign j).scale j z :=
    scale_eq_of_path_heq (hpath i) (hgeom i) sign j z
  have hentry : (test' i).path.enteringExceptional j = (test i).path.enteringExceptional j := by
    rw [hpath i]
  have hder : deriv (test' i).ordinary.value z = deriv (test i).ordinary.value z := by
    rw [hvalue i]
  have hready' : threshold.Ready (test i).path z.re := by
    rw [← hpath i]
    exact hready
  rw [hroom] at hz
  have key := hK i sign j z hz ((hcut i).trans hf) hready'
  rw [hder, hscale, hentry]
  exact key

end Hilbert16.Blueprint

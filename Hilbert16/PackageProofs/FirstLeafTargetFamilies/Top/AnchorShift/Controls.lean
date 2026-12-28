import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AnchorShift.Geometry
/-!
# Retaining common controls on unchanged paths and rooms

Source: 03-separation.tex:91–112,799–817,1211–1287.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift

open Set Filter Hilbert16.Blueprint
open scoped Topology

section

variable {m k : ℕ} {F : FlagSignature m k} {n n' : ℕ} {b : Space n} {b' : Space n'}
  {R : PacketRequest m n k b} {R' : PacketRequest m n' k b'} {ι : Type}

/-- Non-dependent angular room fields agree under a heterogeneous equality of
geometry data indexed by equal free paths. -/
private theorem room_eq_of_heq {P Q : FreePath F} {G : AngularGeometry P}
    {G' : AngularGeometry Q} (hp : Q = P) (hg : HEq G' G) (sign : Bool) (j : Fin m) :
    G'.room sign j = G.room sign j := by
  subst hp
  cases hg
  rfl

/-- The logarithmic exponent of the geometry is likewise path independent. -/
private theorem polylogPower_eq_of_heq {P Q : FreePath F} {G : AngularGeometry P}
    {G' : AngularGeometry Q} (hp : Q = P) (hg : HEq G' G) :
    G'.polylogPower = G.polylogPower := by
  subst hp
  cases hg
  rfl

/-- The buffer exponent of the geometry is likewise path independent. -/
private theorem bufferPower_eq_of_heq {P Q : FreePath F} {G : AngularGeometry P}
    {G' : AngularGeometry Q} (hp : Q = P) (hg : HEq G' G) :
    G'.bufferPower = G.bufferPower := by
  subst hp
  cases hg
  rfl

/-- Exact path and geometry transport retains both common angular bounds.
Use equality of paths to transport the heterogeneous geometry equality.
Each start, anchor and logarithmic exponent is then the old one.
Source: 02-flags.tex:793–805,824–834; 04-calculus.tex:46–70. -/
theorem angularControls_sameGeometry
    (tests : ι → PacketTest F n b R) (tests' : ι → PacketTest F n' b' R')
    (control : PacketFamilyAngularControls tests)
    (path : ∀ i, (tests' i).path = (tests i).path)
    (geometry : ∀ i, HEq (tests' i).geometry (tests i).geometry) :
    Nonempty (PacketFamilyAngularControls tests') := by
  obtain ⟨startFloor, start_floor, polylogBound, polylog_bound,
    bufferBound, buffer_bound⟩ := control
  refine ⟨startFloor, ?_, polylogBound, ?_, bufferBound, ?_⟩
  · intro i sign j hj
    have hpath := path i
    have hgeom := geometry i
    have hroom := room_eq_of_heq hpath hgeom sign j
    have hanchor : (tests' i).path.anchor = (tests i).path.anchor := by rw [hpath]
    rw [hanchor, hroom]
    exact start_floor i sign j hj
  · intro i
    exact (polylogPower_eq_of_heq (path i) (geometry i)).trans_le (polylog_bound i)
  · intro i
    exact (bufferPower_eq_of_heq (path i) (geometry i)).trans_le (buffer_bound i)


end

section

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


/-- Room growth passes to tests on the same paths with the same ordinary values and the same
angular geometry; the threshold is kept. This serves the families re-read at another request
(another backstep, an enlarged request) with unchanged tests.
Source: 04-calculus.tex:46–62. -/
theorem ordinaryRoomGrowth_sameGeometry {R R' : PacketRequest m n k b} {ι : Type}
    {test : ι → PacketTest F n b R} {threshold : RateThreshold m}
    (h : OrdinaryRoomGrowth test threshold) (test' : ι → PacketTest F n b R')
    (hpath : ∀ i, (test' i).path = (test i).path)
    (hvalue : ∀ i, (test' i).ordinary.value = (test i).ordinary.value)
    (hgeom : ∀ i, HEq (test' i).geometry (test i).geometry) :
    OrdinaryRoomGrowth test' threshold := by
  unfold OrdinaryRoomGrowth at h ⊢
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun i sign j z hz _ hready => ?_⟩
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
  have key := hK i sign j z hz ((test i).cut_le_re_of_mem_room hz) hready'
  rw [hder, hscale, hentry]
  exact key


end

section

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Equal paths and heterogeneously equal angular geometries have equal room domains. -/
private theorem roomDomain_eq_of_heq {P Q : FreePath F} (hPQ : P = Q)
    {G : AngularGeometry P} {H : AngularGeometry Q} (hGH : HEq G H) (sign : Bool) (j : Fin m) :
    (G.room sign j).domain = (H.room sign j).domain := by
  subst hPQ
  exact congrArg (fun X : AngularGeometry P => (X.room sign j).domain) (eq_of_heq hGH)


/-- Vertical drift passes to tests with the same paths, geometries, ordinary values and real
references, under any change of request.
Source: 04-calculus.tex:49–52. -/
theorem ordinaryRoomDrift_sameGeometry {R R' : PacketRequest m n k b} {ι : Type}
    {test : ι → PacketTest F n b R} (h : OrdinaryRoomDrift test)
    (test' : ι → PacketTest F n b R')
    (hpath : ∀ i, (test' i).path = (test i).path)
    (hvalue : ∀ i, (test' i).ordinary.value = (test i).ordinary.value)
    (hreference : ∀ i, (test' i).ordinary.real_reference = (test i).ordinary.real_reference)
    (hgeom : ∀ i, HEq (test' i).geometry (test i).geometry) :
    OrdinaryRoomDrift test' := by
  unfold OrdinaryRoomDrift at h ⊢
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun i sign j z hz _ him => ?_⟩
  rw [roomDomain_eq_of_heq (hpath i) (hgeom i) sign j] at hz
  rw [hvalue i, hreference i]
  exact hC i sign j z hz ((test i).cut_le_re_of_mem_room hz) him


end

def sameGeometryAngularControls
    {m k n n' : ℕ} {F : FlagSignature m k} {b : Space n} {b' : Space n'}
    {R : PacketRequest m n k b} {R' : PacketRequest m n' k b'} {ι : Type}
    (tests : ι → PacketTest F n b R) (tests' : ι → PacketTest F n' b' R')
    (control : PacketFamilyAngularControls tests)
    (path : ∀ i, (tests' i).path = (tests i).path)
    (geometry : ∀ i, HEq (tests' i).geometry (tests i).geometry) :
    PacketFamilyAngularControls tests' :=
  Classical.choice (angularControls_sameGeometry tests tests' control path geometry)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.AnchorShift

import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Common angular controls under family transport -/

noncomputable section

namespace Hilbert16.Blueprint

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

end Hilbert16.Blueprint

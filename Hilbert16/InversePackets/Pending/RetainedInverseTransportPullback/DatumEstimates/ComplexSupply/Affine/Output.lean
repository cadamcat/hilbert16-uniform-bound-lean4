import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Tests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Affine.Coherence
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Data
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-!
# Complex-point lifts carried to the transported datum

A complete-path lift of the old datum, returned at the push of a new request
for the pushed family, is carried to the transported core: the same returned
family, evaluations, selected histories and complex points, at the new request
itself. The common quantitative controls are rescaled by fixed constants of the
affine change, chosen before the samples. The rooms of the transported datum
are those of the old datum at the pushed request and pushed test, and real
affine ordinary subspaces through the new germ point are images of subspaces
through the old one.
Source: 04-calculus.tex:34–41,185–241,663–794.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.AffineSupply

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The rooms of the transported continuation, test by test: a new test is in the
rooms when its push is in the old rooms at the pushed request; an angular family with its
evaluations is pushed to one.
Source: 04-calculus.tex:46–52,185–241,663–668. -/
def affineRooms (c : Space n) (L : Space n ≃L[ℝ] Space n) (P : AffineDatumSource Tag F n b)
    (W : SupplyRooms P.core P.data) :
    SupplyRooms (affineCore b c L P.core) (pullDatum b c L P) where
  holds R ι tests := W.holds (pushRequest b c L R) ι
    (fun i => pushPacketTest b c L (tests i))
  family_of R ι A h := W.family_of (pushRequest b c L R) ι (pushControlled b c L A) h
  selected_angular R ι A admission E :=
    W.selected_angular (pushRequest b c L R) ι (pushControlled b c L A)
      (pushFamilyAdmission b c L admission)
      (fun i => pushFlagEvaluation b c L (E i))

/-- The lift controls of the transported core: the constant and the small-jet
modulus are rescaled as the ordinary controls of carried families are.
Source: 04-calculus.tex:46–62,185–241. -/
def pullLiftControl (b c : Space n) (L : Space n ≃L[ℝ] Space n) (K : ComplexPathLiftControl) :
    ComplexPathLiftControl where
  constant := ‖c - L.symm b‖ + inverseBound L * K.constant
  constant_positive := by
    have := inverseBound_pos L
    have := K.constant_positive
    positivity
  smallJets := fun w => scaleModulus (K.smallJets w) (inverseBound L) (inverseBound_pos L).le
  geometryError := K.geometryError
  polylogPower := K.polylogPower
  bufferPower := K.bufferPower

/-- A representative at one lift is a representative at an equal lift. -/
def relift {s : ℕ} {g : LiftedFunction Tag s} {l l' : Tag} {x : ComplexSpace s}
    (r : RepresentativeAt g l x) (h : l = l') : RepresentativeAt g l' x :=
  ⟨r.representative, r.contains, r.same_lift.trans h⟩

/-- The tests carried to the new germ point stay in every real affine ordinary
subspace through the new germ point containing the new test, in their complex
values and in their real references, when the old returned tests stay in every
such subspace through the old germ point in both.
Source: 04-calculus.tex:185–241,715–745,751–786. -/
theorem pull_constraints (c : Space n) (L : Space n ≃L[ℝ] Space n)
    {W W' : PacketRequest m n k b} (S : PacketTest F n c (pullRequest b c L W))
    (U : PacketTest F n b W')
    (h : ∀ (p : ℕ) (M : Fin p → Fin n → ℝ),
      (∀ z, OrdinaryConstraint b M ((pushPacketTest b c L S).ordinary.value z)) →
        (∀ z, OrdinaryConstraint b M (U.ordinary.value z)) ∧
          ∀ u, OrdinaryConstraint b M (fun j => (U.ordinary.real_reference u j : ℂ)))
    (p : ℕ) (M : Fin p → Fin n → ℝ) (hS : ∀ z, OrdinaryConstraint c M (S.ordinary.value z)) :
    (∀ z, OrdinaryConstraint c M ((pullPacketTest b c L U).ordinary.value z)) ∧
      ∀ u, OrdinaryConstraint c M
        (fun j => ((pullPacketTest b c L U).ordinary.real_reference u j : ℂ)) := by
  have hold := h p (oldConstraint L M) (fun z' => by
    rw [← constraint_affine_iff b c L M]
    change OrdinaryConstraint c M (complexAffineOrdinary c b L.symm
      (complexAffineOrdinary b c L.symm.symm (S.ordinary.value z')))
    rw [complexAffineOrdinary_right_inv c b L.symm]
    exact hS z')
  refine ⟨fun z => ?_, fun u => ?_⟩
  · change OrdinaryConstraint c M (complexAffineOrdinary c b L.symm (U.ordinary.value z))
    rw [constraint_affine_iff b c L M]
    exact hold.1 z
  · change OrdinaryConstraint c M
      (fun j => (affineOrdinaryMap c b L.symm (U.ordinary.real_reference u) j : ℂ))
    rw [← complexAffineOrdinary_real, constraint_affine_iff b c L M]
    exact hold.2 u

/-- An identically zero coordinate of a new test is a coordinate of the new
germ point, which is therefore zero; it is an affine equation through the new
germ point, so it vanishes identically on the complex values and on the real
references. Source: 04-calculus.tex:185–241,715–745,751–786. -/
theorem pull_zero_of_constraints {c : Space n} {N N' : ℕ} (S : OrdinaryTest n c N)
    (U : OrdinaryTest n c N')
    (h : ∀ (p : ℕ) (M : Fin p → Fin n → ℝ),
      (∀ z, OrdinaryConstraint c M (S.value z)) →
        (∀ z, OrdinaryConstraint c M (U.value z)) ∧
          ∀ u, OrdinaryConstraint c M (fun j => (U.real_reference u j : ℂ)))
    (j : Fin n) (hS : ∀ z, S.value z j = 0) :
    (∀ z, U.value z j = 0) ∧ ∀ u, U.real_reference u j = 0 := by
  have hcj : ((c j : ℝ) : ℂ) = 0 := by
    have hlim := ((continuous_apply j).tendsto _).comp S.return_to_germ
    have hzero : Tendsto (fun u : ℝ => S.value (u : ℂ) j) atTop (𝓝 0) := by
      simp only [hS]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hzero
  let M : Fin 1 → Fin n → ℝ := fun _ => Pi.single j 1
  have hrow : ∀ v : ComplexSpace n, OrdinaryConstraint c M v ↔ v j = 0 := by
    intro v
    simp only [OrdinaryConstraint, M, Pi.single_apply, apply_ite, Complex.ofReal_one,
      Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, hcj, sub_zero, forall_const]
  have hU := h 1 M (fun z' => (hrow _).mpr (hS z'))
  exact ⟨fun z => (hrow _).mp (hU.1 z),
    fun u => Complex.ofReal_eq_zero.mp ((hrow _).mp (hU.2 u))⟩

end Hilbert16.InversePackets.DatumEstimates.AffineSupply

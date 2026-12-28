import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Geometry errors read from the common start

Every clause of an angular geometry reads its error at a point past a room start, hence past the
common start. Setting the error to zero before the common start changes no clause, no room and no
determination, and a bound on the error from the common start on becomes a bound everywhere. -/

noncomputable section

namespace Hilbert16.Blueprint

open Filter Topology

/-- A vanishing modulus set to zero before `s`. -/
def VanishingModulus.fromStart (e : VanishingModulus) (s : ℝ) : VanishingModulus where
  value u := if s ≤ u then e.value u else 0
  nonnegative u := by
    by_cases h : s ≤ u
    · simp only [if_pos h]; exact e.nonnegative u
    · simp only [if_neg h]; exact le_rfl
  tends_zero := by
    refine e.tends_zero.congr' ?_
    filter_upwards [eventually_ge_atTop s] with u hu
    simp only [if_pos hu]

theorem VanishingModulus.fromStart_of_le (e : VanishingModulus) {s u : ℝ} (h : s ≤ u) :
    (e.fromStart s).value u = e.value u := if_pos h

/-- A bound from `s` on becomes a bound everywhere once the modulus is set to zero before `s`. -/
theorem VanishingModulus.fromStart_le (e ε : VanishingModulus) (s : ℝ)
    (h : ∀ u, s ≤ u → e.value u ≤ ε.value u) (u : ℝ) : (e.fromStart s).value u ≤ ε.value u := by
  by_cases hu : s ≤ u
  · rw [e.fromStart_of_le hu]; exact h u hu
  · show (if s ≤ u then e.value u else 0) ≤ ε.value u
    rw [if_neg hu]; exact ε.nonnegative u

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

theorem AngularGeometry.commonStart_le_of_room_start_lt (G : AngularGeometry P) {sign : Bool}
    {j : Fin m} {u : ℝ} (hu : (G.room sign j).start < u) : G.commonStart ≤ u := by
  rw [← G.common_start sign j]; exact hu.le

theorem AngularGeometry.commonStart_le_of_mem_room (G : AngularGeometry P) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).domain) : G.commonStart ≤ z.re :=
  G.commonStart_le_of_room_start_lt hz.1

/-- The geometry whose error is set to zero before the common start; every other datum is
retained. -/
def AngularGeometry.errorFromStart (G : AngularGeometry P) : AngularGeometry P :=
  { G with
    error := G.error.fromStart G.commonStart
    second_rate_small := fun sign j i u hu => by
      rw [G.error.fromStart_of_le (G.commonStart_le_of_room_start_lt hu)]
      exact G.second_rate_small sign j i u hu
    angular_real := fun sign j i z hji hz => by
      rw [G.error.fromStart_of_le (G.commonStart_le_of_mem_room hz)]
      exact G.angular_real sign j i z hji hz
    angular_imaginary := fun sign j i z hji hz => by
      rw [G.error.fromStart_of_le (G.commonStart_le_of_mem_room hz)]
      exact G.angular_imaginary sign j i z hji hz
    angular_gap := fun sign j i l z hji hil hz => by
      rw [G.error.fromStart_of_le (G.commonStart_le_of_mem_room hz)]
      exact G.angular_gap sign j i l z hji hil hz
    angular_speed := fun sign j i z hji hz => by
      rw [G.error.fromStart_of_le (G.commonStart_le_of_mem_room hz)]
      exact G.angular_speed sign j i z hji hz
    vertical_real_speed := fun sign j i z hji hz => by
      rw [G.error.fromStart_of_le (G.commonStart_le_of_mem_room hz)]
      exact G.vertical_real_speed sign j i z hji hz
    side_approximation := fun sign j z hz => by
      rw [G.error.fromStart_of_le (G.commonStart_le_of_mem_room hz)]
      exact G.side_approximation sign j z hz
    later_ratio := fun sign j i l z hji hil hz => by
      rw [G.error.fromStart_of_le (G.commonStart_le_of_mem_room hz.1)]
      exact G.later_ratio sign j i l z hji hil hz
    later_join_cost := fun sign j i z hji hz => by
      rw [G.error.fromStart_of_le (G.commonStart_le_of_mem_room hz.1)]
      exact G.later_join_cost sign j i z hji hz
    exceptional_speed_bound := fun sign j h z hz => by
      rw [G.error.fromStart_of_le (G.commonStart_le_of_mem_room hz)]
      exact G.exceptional_speed_bound sign j h z hz }

theorem AngularGeometry.errorFromStart_room (G : AngularGeometry P) :
    G.errorFromStart.room = G.room := rfl

theorem AngularGeometry.errorFromStart_commonStart (G : AngularGeometry P) :
    G.errorFromStart.commonStart = G.commonStart := rfl

theorem AngularGeometry.errorFromStart_determination (G : AngularGeometry P) :
    G.errorFromStart.determination = G.determination := rfl

theorem AngularGeometry.errorFromStart_constant (G : AngularGeometry P) :
    G.errorFromStart.constant = G.constant := rfl

theorem AngularGeometry.errorFromStart_bufferPower (G : AngularGeometry P) :
    G.errorFromStart.bufferPower = G.bufferPower := rfl

theorem AngularGeometry.errorFromStart_polylogPower (G : AngularGeometry P) :
    G.errorFromStart.polylogPower = G.polylogPower := rfl

theorem AngularGeometry.errorFromStart_error_le (G : AngularGeometry P) (ε : VanishingModulus)
    (h : ∀ u, G.commonStart ≤ u → G.error.value u ≤ ε.value u) (u : ℝ) :
    G.errorFromStart.error.value u ≤ ε.value u :=
  G.error.fromStart_le ε G.commonStart h u

variable {n : ℕ} {b : Space n} {R : PacketRequest m n k b}

/-- The same test with its geometry error set to zero before the common start. Path, ordinary
test, working anchor, rooms and determinations are retained. -/
def PacketTest.errorFromStart (T : PacketTest F n b R) : PacketTest F n b R :=
  { T with geometry := T.geometry.errorFromStart }

theorem PacketTest.errorFromStart_path (T : PacketTest F n b R) :
    T.errorFromStart.path = T.path := rfl

theorem PacketTest.errorFromStart_ordinary (T : PacketTest F n b R) :
    T.errorFromStart.ordinary = T.ordinary := rfl

theorem PacketTest.errorFromStart_workingAnchor (T : PacketTest F n b R) :
    T.errorFromStart.workingAnchor = T.workingAnchor := rfl

theorem PacketTest.errorFromStart_input (T : PacketTest F n b R) :
    T.errorFromStart.input = T.input := rfl

theorem PacketTest.errorFromStart_room (T : PacketTest F n b R) :
    T.errorFromStart.geometry.room = T.geometry.room := rfl

/-- An error bound from the common start on is, for the same test with its error set to zero
before that start, an error bound everywhere. -/
theorem PacketTest.errorFromStart_error_le (T : PacketTest F n b R) (ε : VanishingModulus)
    (h : ∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ ε.value u) (u : ℝ) :
    T.errorFromStart.geometry.error.value u ≤ ε.value u :=
  T.geometry.errorFromStart_error_le ε h u

/-- Control (positive): the bound transfers for a test whose error is only bounded from the
common start, and the error is unchanged there. -/
theorem PacketTest.errorFromStart_error_of_le (T : PacketTest F n b R) {u : ℝ}
    (hu : T.geometry.commonStart ≤ u) :
    T.errorFromStart.geometry.error.value u = T.geometry.error.value u :=
  T.geometry.error.fromStart_of_le hu

/-- For a controlled family, the members with their errors set to zero before the common start
have errors bounded everywhere by the common modulus. -/
theorem ControlledPacketTests.errorFromStart_error_le {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (u : ℝ) :
    (A.test i).errorFromStart.geometry.error.value u ≤ A.geometry_error.value u :=
  (A.test i).errorFromStart_error_le A.geometry_error
    (fun v hv => A.geometry_error_bound i v (by rw [← (A.test i).geometry_backstep]; exact hv)) u

#print axioms VanishingModulus.fromStart_le
#print axioms AngularGeometry.errorFromStart
#print axioms PacketTest.errorFromStart_error_le
#print axioms PacketTest.errorFromStart_error_of_le
#print axioms ControlledPacketTests.errorFromStart_error_le

end Hilbert16.Blueprint

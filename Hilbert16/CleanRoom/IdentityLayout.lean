import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The square and records of an unchanged chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (X : Endpoint source)

namespace Layout

/-- The empty recipe retains just the active block and the old
free coordinates. Source: `05-elimination.tex:84–98,676–689`. -/
def identity : Layout (Segment.identity X) 0 0 where
  perm := Equiv.refl _
  old _ := rfl
  records := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  exogenous := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  added j := by
    have mem : j ∈ range (Retention.identity X).position :=
      ⟨j, Retention.identity_position _ _⟩
    constructor
    · rintro (⟨i,_⟩ | ⟨i,_⟩) <;> exact Fin.elim0 i
    · exact fun h => (h mem).elim
  disjoint := disjoint_left.mpr fun _ h _ => h.elim fun i _ => Fin.elim0 i
  passive i := Fin.elim0 i
  free_records i := Fin.elim0 i
  bounded_records i := Fin.elim0 i

theorem identity_assemble (a : ℕ) (z : Space X.n) :
    (identity X).assemble a z = Fin.append z (X.field.freeInput (X.anchors.point a)) := by
  unfold assemble
  rw [Segment.identity_index]
  rfl

theorem identity_square (a : ℕ) : (identity X).square a = id := by
  funext z i
  unfold square physical
  rw [Segment.identity_input, identity_assemble]
  change Fin.append (fun j => Fin.append z (X.field.freeInput (X.anchors.point a))
    (Fin.castAdd X.k j)) (unknownBlock z) i = z i
  have eq : Fin.castAdd 0 i = i := rfl
  conv_lhs => arg 3; rw [← eq]
  rw [Fin.append_left, Fin.append_left]

theorem identity_output (a : ℕ) : (identity X).output a = 0 := by
  funext z i
  exact Fin.elim0 i

theorem identity_anchor (a : ℕ) :
    (identity X).anchor a = X.field.ordinaryInput (X.anchors.point a) := rfl

theorem identity_domain (a : ℕ) :
    (identity X).domain a = X.field.core.ordinaryDomain := by
  ext z
  change (identity X).assemble a z ∈ X.field.core.realDomain ↔ z ∈ X.field.core.ordinaryDomain
  rw [identity_assemble, X.field.core.real_domain_product]
  have hw : X.field.freeInput (X.anchors.point a) ∈ X.field.core.freeDomain :=
    ((X.field.core.real_domain_product _).mp (X.anchors.admissible a)).2
  simp only [Fin.append_left, Fin.append_right, hw, and_true]

/-- At fixed free coordinates the unchanged chart contains one
ordinary ball around every sufficiently late reference point.
Source: `05-elimination.tex:60–67,676–689`. -/
theorem identity_room :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in atTop,
      ball ((identity X).anchor a) c ⊆ (identity X).domain a := by
  obtain ⟨r, hr, hroom⟩ :=
    Metric.isOpen_iff.mp X.field.core.ordinaryDomain_open X.b X.field.core.ordinary_contains
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [X.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hr))]
    with a ha
  rw [identity_domain, identity_anchor]
  intro y hy
  exact hroom (mem_ball.mpr ((dist_triangle _ _ _).trans_lt
    ((add_lt_add (mem_ball.mp hy) (mem_ball.mp ha)).trans_eq (add_halves r))))

#print axioms identity_square
#print axioms identity_room

end Layout
end Hilbert16.CleanRoom

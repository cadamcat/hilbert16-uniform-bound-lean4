import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ModerateOutput
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.WidthLowerOrder
/-! # Monomial bounds on the selected center sequence

The fixed scale coordinates identify exponents before and
after each operation. Inversion exchanges the two bounds.
Source: `05-elimination.tex:69–82,283–306,419–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Factors.moderate.neg {m : ℕ} {a : ℕ → Space m} {ρ : ℕ → ℝ} {ν : Space m}
    (h : moderate ν a ρ) : moderate (-ν) a ρ := by
  obtain ⟨N, both⟩ := h
  refine ⟨N, ?_⟩
  filter_upwards [both] with i hi
  change ρ i ^ N ≤ exponential (-ν) (a i) ∧ ρ i ^ N ≤ (exponential (-ν) (a i))⁻¹
  rw [exponential_neg, inv_inv]
  exact ⟨hi.2, hi.1⟩

namespace LiftRequest

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

/-- The two-sided estimate uses the original scale indices, even
for an operand at a later point of the calculation. -/
def centerCharge (R : LiftRequest X I L) {M : ℕ} (a : Space M) : Prop :=
  ∀ eq : M = J.m, Factors.moderate (a ∘ Fin.cast eq.symm)
    (fun i => J.field.scale (R.hit i)) R.referenceTransverse

theorem centerCharge.of_hit {M : ℕ} {a : Space M}
    (eq : M = J.m) (h : Factors.moderate (a ∘ Fin.cast eq.symm)
      (fun i => J.field.scale (R.hit i)) R.referenceTransverse) :
    R.centerCharge a := fun _ => h

theorem centerCharge.neg {M : ℕ} {a : Space M}
    (h : R.centerCharge a) : R.centerCharge (-a) :=
  fun eq => (h eq).neg

theorem centerCharge.cast {M N : ℕ} {a : Space M} {b : Space N}
    (h : R.centerCharge a) (eq : M = N) (same : HEq b a) : R.centerCharge b := by
  subst N
  obtain rfl := eq_of_heq same
  exact h

theorem centerCharge.reindex {M N : ℕ} {a : Space M}
    (h : R.centerCharge a) (eq : N = M) : R.centerCharge (a ∘ Fin.cast eq) := by
  subst N
  exact h

#print axioms centerCharge.neg
#print axioms centerCharge.cast

end LiftRequest
end Hilbert16.CleanRoom

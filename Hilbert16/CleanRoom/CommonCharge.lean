import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseExponents
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # A common lower power for the finite list of charged divisors

All charge estimates are at the same corrected center hits.
Taking the maximum of their powers precedes both the estimate
of the losses and the choice of Taylor depth.
Source: `05-elimination.tex:233–239,283–317`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

theorem Factors.common_charge {w : ℕ → ℝ} {scales : ℕ → Space m}
    (units : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1) (xs : List (Space m))
    (bounds : ∀ γ ∈ xs, Factors.moderate γ scales w) :
    ∃ B : ℕ, ∀ γ ∈ xs, ∀ᶠ i in atTop,
      w i ^ B ≤ Real.exp (-(∑ j, γ j * scales i j)) := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨b, hb⟩ := bounds a List.mem_cons_self
    obtain ⟨c, hc⟩ := ih (fun γ hγ => bounds γ (List.mem_cons_of_mem _ hγ))
    refine ⟨max b c, fun γ hγ => ?_⟩
    rcases List.mem_cons.mp hγ with rfl | h
    · filter_upwards [units, hb] with i hi hp
      exact (pow_le_pow_of_le_one hi.1.le hi.2 (le_max_left _ _)).trans hp.1
    · filter_upwards [units, hc γ h] with i hi hp
      exact (pow_le_pow_of_le_one hi.1.le hi.2 (le_max_right _ _)).trans hp

theorem LiftRequest.Moderate.common_charge {powers : Powers} (moderate : R.Moderate powers order)
    (units : ∀ᶠ i in atTop, 0 < R.referenceTransverse i ∧ R.referenceTransverse i ≤ 1) :
    ∃ B : ℕ, ∀ γ ∈ Factors.inventory J.F J.instructions C.changes, ∀ᶠ i in atTop,
      R.referenceTransverse i ^ B ≤ monomialValue J.field γ (R.hit i) :=
  Factors.common_charge units _ moderate.2.2

#print axioms Factors.common_charge
#print axioms LiftRequest.Moderate.common_charge

end Hilbert16.CleanRoom

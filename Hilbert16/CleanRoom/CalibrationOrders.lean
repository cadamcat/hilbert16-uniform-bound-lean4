import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CalibratedPowers
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectedEstimates
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedEstimates
import Hilbert16.CleanRoom.SelectedWidthLimit
/-! # The finite choice of calibration order

For a fixed comparison request there is a largest calibrated order
among the orders it asks for, provided the initial threshold is
met. One correction at this order suffices for all of them. The
additional power needed for each increase of precision is at most
one, independently of the size of the finite request.
Source: `05-elimination.tex:184–200,245–252,383–400,847–864,1009–1012`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem comparisonPower.mono (old initial out : Powers) (pw : ℕ) {j precision : ℕ}
    (le : j ≤ precision) :
    comparisonPower old initial out pw j ≤ comparisonPower old initial out pw precision :=
  max_le (comparisonPower.source _ _ _ _ _) (comparisonPower.image _ _ _ _ le)

theorem comparisonPower.add (old initial out : Powers) (pw j : ℕ) :
    comparisonPower old initial out pw j ≤ comparisonPower old initial out pw 0 + j := by
  have join {a b c d : ℕ} (left : a ≤ c + j) (right : b ≤ d + j) :
      max a b ≤ max c d + j :=
    max_le (left.trans (Nat.add_le_add_right (le_max_left _ _) _))
      (right.trans (Nat.add_le_add_right (le_max_right _ _) _))
  have step : correctionPower old out j ≤ correctionPower old out 0 + j := by
    unfold correctionPower
    exact join (join (Nat.le_add_right _ _)
      (join (Nat.le_add_right _ _) (by rw [zero_add, Nat.add_comm j])))
      (Nat.le_add_right _ _)
  unfold comparisonPower imagePower
  refine join (Nat.le_add_right _ _) (join (join (Nat.le_add_right _ _) (by simp)) ?_)
  rw [Nat.add_right_comm (correctionPower _ _ 0)]
  exact Nat.add_le_add_right step _

variable {T : Type} {m n k e r precision threshold : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}

theorem CalibratedAt.largest (initial : R.CalibratedAt threshold) (precision : ℕ) :
    ∃ j ≤ precision, R.CalibratedAt (threshold + j) ∧
      ∀ k ≤ precision, R.CalibratedAt (threshold + k) → k ≤ j := by
  classical
  let s := (Finset.range (precision + 1)).filter fun k => R.CalibratedAt (threshold + k)
  have mem (k : ℕ) : k ∈ s ↔ k ≤ precision ∧ R.CalibratedAt (threshold + k) := by
    simp [s]
  have ne : s.Nonempty := ⟨0, (mem 0).mpr ⟨Nat.zero_le _, initial⟩⟩
  have top := (mem _).mp (s.max'_mem ne)
  exact ⟨_, top.1, top.2, fun k le h => s.le_max' _ ((mem k).mpr ⟨le, h⟩)⟩

theorem CalibratedAt.lower (calculus : Packages.FormulaPacketClosure source)
    (paid : R.CalibratedAt precision) (le : threshold ≤ precision) : R.CalibratedAt threshold := by
  unfold CalibratedAt at paid ⊢
  cases h : R.mode with
  | thickness => trivial
  | promotion =>
    rw [h] at paid
    obtain ⟨K, hK, bound⟩ := paid
    obtain ⟨pos, lim⟩ := R.hitScale_limits calculus
    refine ⟨K, hK, ?_⟩
    filter_upwards [bound, pos, lim.eventually (ge_mem_nhds one_pos)] with i hi hp hs
    exact hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hs le) hK.le)

#print axioms comparisonPower.mono
#print axioms comparisonPower.add
#print axioms CalibratedAt.largest
#print axioms CalibratedAt.lower

end Hilbert16.CleanRoom.LiftRequest

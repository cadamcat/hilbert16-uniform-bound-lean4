import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.SolvedThresholds
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # A family with rate and gap comparisons only

The threshold of a controlled family may list other comparisons besides the rates and the gaps. The bounds of an answered request
allow every comparison of the family, but the points of trials are ready for the rates and gaps alone. The same tests with the rate
and gap part of the threshold, at one level, are again a controlled family. The bounds of this family use common comparisons.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The tests of a family with the rate and gap part of its threshold at one level. -/
def plainFamily (A : ControlledPacketTests F b R ι) (L : ℝ)
    (growth : OrdinaryRoomGrowth A.test ⟨(rateGapPart A.threshold).comparisons ++ (farThreshold m L).comparisons⟩) :
    ControlledPacketTests F b R ι :=
  { A with
    threshold := ⟨(rateGapPart A.threshold).comparisons ++ (farThreshold m L).comparisons⟩
    logarithm_comparisons := fun j => by
      obtain ⟨e, he, same⟩ := A.logarithm_comparisons j
      exact ⟨e, List.mem_append_left _ (List.mem_filter.mpr ⟨he, @decide_eq_true _ (Classical.propDecidable _) (Or.inl ⟨j, same⟩)⟩), same⟩
    speed_comparisons := fun j => by
      obtain ⟨e, he, same⟩ := A.speed_comparisons j
      exact ⟨e, List.mem_append_left _ (List.mem_filter.mpr ⟨he, @decide_eq_true _ (Classical.propDecidable _)
        (Or.inr (Or.inl ⟨j, same⟩))⟩), same⟩
    gap_comparisons := fun i j ij => by
      obtain ⟨e, he, same⟩ := A.gap_comparisons i j ij
      exact ⟨e, List.mem_append_left _ (List.mem_filter.mpr ⟨he, @decide_eq_true _ (Classical.propDecidable _)
        (Or.inr (Or.inr (Or.inl ⟨i, j, ij, same⟩)))⟩), same⟩
    speed_gap_comparisons := fun i j ij => by
      obtain ⟨e, he, same⟩ := A.speed_gap_comparisons i j ij
      exact ⟨e, List.mem_append_left _ (List.mem_filter.mpr ⟨he, @decide_eq_true _ (Classical.propDecidable _)
        (Or.inr (Or.inr (Or.inr ⟨i, j, ij, same⟩)))⟩), same⟩
    comparisons_diverge := fun i e he => by
      have shape : RateGapExpression e.1 :=
        ((commonFar_rateGapPart A A.threshold).append (farThreshold_common A L)) e he
      obtain ⟨d, hd, same⟩ := shape.mem_threshold A
      rw [same]
      exact A.comparisons_diverge i d hd
    ordinary_room_growth := growth }

/-- Every controlled family in angular rooms has the same tests with common comparisons only. -/
theorem exists_plain (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) :
    ∃ (L : ℝ) (growth : OrdinaryRoomGrowth A.test ⟨(rateGapPart A.threshold).comparisons ++ (farThreshold m L).comparisons⟩),
      CommonFar (plainFamily A L growth) (plainFamily A L growth).threshold := by
  obtain ⟨L, large⟩ := exists_ownSize_large A rooms 1
  obtain ⟨D, deriv⟩ := RateFamily.exists_derivative_bound A
  refine ⟨L, ⟨Real.log (max 1 D), fun i sign j z hz _ ready => ?_⟩,
    (commonFar_rateGapPart A A.threshold).append (farThreshold_common A L)⟩
  have far := farThreshold_ready ((RateThreshold.ready_append (rateGapPart A.threshold) (farThreshold m L)).mp ready).2
  have scale := (large i sign j z hz far).1
  have exc := enteringExceptional_nonneg (A.test i).path j
  have log0 : 0 ≤ Real.log (max 1 D) := Real.log_nonneg (le_max_left _ _)
  refine (Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (max_le_max le_rfl (deriv i sign j z hz))).trans ?_
  exact le_mul_of_one_le_right log0 (by linarith)

variable {A : ControlledPacketTests F b R ι} {L : ℝ}
  {growth : OrdinaryRoomGrowth A.test ⟨(rateGapPart A.threshold).comparisons ++ (farThreshold m L).comparisons⟩}

theorem plain_ready {P : FreePath F} {u : ℝ} (rate : RateReady A.threshold P u) (far : (farThreshold m L).Ready P u) :
    RateReady (plainFamily A L growth).threshold P u := by
  intro e he shape
  rcases List.mem_append.mp he with h | h
  · exact rate e (List.mem_filter.mp h).1 shape
  · exact far e h

theorem plain_rooms (rooms : A.InAngularRooms) : (plainFamily A L growth).InAngularRooms := rooms

theorem plain_taylor {N : ℕ} (taylor : Nonempty (OrdinaryTaylorControl A N)) :
    Nonempty (OrdinaryTaylorControl (plainFamily A L growth) N) := taylor

theorem plain_carries {Tag : Type} {C : PacketCore Tag F n b} {V : ServedChart C} (carried : V.carrier.Carries A) :
    V.carrier.Carries (plainFamily A L growth) :=
  ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩

/-- Comparisons which a family lists are common when all comparisons of the family are. -/
theorem commonFar_of_listed {H : RateThreshold m} (common : CommonFar A A.threshold)
    (listed : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) : CommonFar A H := fun e he => by
  obtain ⟨t, ht, same⟩ := listed e he
  rw [same]
  exact common t ht

#print axioms exists_plain
#print axioms plain_carries

end Hilbert16.CleanRoom.ScaleLoss

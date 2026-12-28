import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.TerminalModels.StableRealField
/-! # Auxiliary requests of the solve step

A plain request asks only for a room, join ceilings, two orders and a backstep. The provisional request of a request
has four times its join ceilings and a smaller room. A small concentric room has its real points in a given
neighbourhood of the ordinary point. One least angle serves positive join angles.
Source: `03-separation.tex:36–54,91–112`; `04-calculus.tex:36–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- A request with a room, join ceilings, two orders and a backstep, and nothing else. -/
def plainRequest (room : OrdinaryRoom n b) (join : Fin m → ℝ) (joinPos : ∀ j, 0 < join j) (jetOrder taylorOrder : ℕ)
    (backstep : ℝ) (backPos : 0 < backstep) : PacketRequest m n k b where
  labels := ∅
  retainedJoins := ∅
  domainUses := []
  minimumSideWeight := 1
  minimumSideWeight_positive := one_pos
  maximumJoinEpsilon := join
  maximumJoinEpsilon_positive := joinPos
  derivatives := ∅
  derivatives_sublist := SublistClosed.empty
  transitions := []
  normalizations := ∅
  jetOrder := jetOrder
  taylorOrder := taylorOrder
  backstep := backstep
  backstep_positive := backPos
  angularBufferPowers := []
  safeIntervalLength := 1
  safeIntervalLength_positive := one_pos
  collarWindowConstant := 1
  collarWindowConstant_positive := one_pos
  ordinary := room

/-- The provisional request of a request: four times its join ceilings, a given room, at least a given side weight
and at least given orders. -/
def provisionalRequest (W : PacketRequest m n k b) (room : OrdinaryRoom n b) (side : ℝ) (jetOrder taylorOrder : ℕ) :
    PacketRequest m n k b :=
  { W with
    ordinary := room
    minimumSideWeight := max W.minimumSideWeight side
    minimumSideWeight_positive := W.minimumSideWeight_positive.trans_le (le_max_left _ _)
    maximumJoinEpsilon := fun j => 4 * W.maximumJoinEpsilon j
    maximumJoinEpsilon_positive := fun j => mul_pos four_pos (W.maximumJoinEpsilon_positive j)
    jetOrder := max W.jetOrder jetOrder
    taylorOrder := max W.taylorOrder taylorOrder }

/-- One least angle below given positive join angles. -/
theorem exists_leastAngle (join : Fin m → ℝ) (joinPos : ∀ j, 0 < join j) :
    ∃ least : ℝ, 0 < least ∧ least ≤ 1 / 2 ∧ ∀ j, least ≤ join j ∧ 16 * join j * least ≤ 1 := by
  let D : ℝ := 2 + 16 * ∑ j, (join j + 1 / join j)
  have terms (j : Fin m) : 0 ≤ join j + 1 / join j := by
    have := joinPos j
    positivity
  have each (j : Fin m) : join j + 1 / join j ≤ ∑ l, (join l + 1 / join l) :=
    Finset.single_le_sum (fun l _ => terms l) (Finset.mem_univ j)
  have Dpos : 2 ≤ D := by
    have : 0 ≤ ∑ j, (join j + 1 / join j) := Finset.sum_nonneg fun j _ => terms j
    dsimp only [D]
    linarith
  refine ⟨1 / D, by positivity, ?_, fun j => ⟨?_, ?_⟩⟩
  · rw [div_le_div_iff₀ (by linarith) two_pos]
    linarith
  · have hj := joinPos j
    have big : 16 / join j ≤ D := by
      have h := each j
      have : 16 / join j = 16 * (1 / join j) := by ring
      dsimp only [D]
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    have : 16 ≤ D * join j := by
      have := (div_le_iff₀ hj).mp big
      linarith
    nlinarith
  · have hj := joinPos j
    have big : 16 * join j ≤ D := by
      have h := each j
      have : 0 ≤ 1 / join j := by positivity
      dsimp only [D]
      nlinarith
    rw [mul_one_div, div_le_one (by linarith)]
    exact big

/-- A concentric room about the ordinary point whose larger ball has its real points in a given neighbourhood. -/
theorem exists_room_inside {U : Set (Space n)} (openU : IsOpen U) (hb : b ∈ U) :
    ∃ ρ : ℝ, ∃ positive : 0 < ρ, ∀ x : Space n, complexify x ∈ (concentricRoom b positive).larger → x ∈ U := by
  obtain ⟨ε, ε0, ball⟩ := Metric.isOpen_iff.mp openU b hb
  refine ⟨ε / 2, half_pos ε0, fun x hx => ball ?_⟩
  change complexify x ∈ Metric.ball (complexify b) (2 * (ε / 2)) at hx
  rw [mem_ball, dist_eq_norm, Hilbert16.TerminalModels.norm_complexify_sub] at hx
  rw [mem_ball, dist_eq_norm]
  linarith

end Hilbert16.CleanRoom

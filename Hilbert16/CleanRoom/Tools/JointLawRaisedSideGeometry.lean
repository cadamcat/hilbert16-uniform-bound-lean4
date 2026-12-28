import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # Coupled subrooms at an inward side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A new side and its paid rooms on the original determinations. The
good contours stay fixed, and each next band uses the new collar of
its predecessor. The barrier witnesses are those of the new side.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:91–112,142–147. -/
structure InwardSideRooms (G : AngularGeometry P) (cut weight : ℝ) (power : ℝ := G.sidePower) where
  room : (sign : Bool) → Fin m → BandRoom sign
  cut_later : G.commonStart ≤ cut
  start : ∀ sign j, (room sign j).start = cut
  weight_large : G.sideWeight ≤ weight
  power_lower : 2 ≤ power
  power_upper : power ≤ 4
  lower : ∀ sign j u, cut < u → (G.room sign j).lower u ≤ (room sign j).lower u
  upper : ∀ sign j u, cut < u → (room sign j).upper u ≤ (G.room sign j).upper u
  good : ∀ sign j u, cut < u → (room sign j).good u = (G.room sign j).good u
  collar : ∀ sign j u, cut < u → (room sign j).collarWidth u ≤ (G.room sign j).collarWidth u
  side : ∀ sign j u, cut < u → (room sign j).side u ≤ (G.room sign j).side u
  sideWidth : ∀ sign j u, cut < u → (room sign j).sideWidth u ≤ (G.room sign j).sideWidth u
  collarWidth_lower : ∀ sign j u, cut < u →
    G.epsilon j / (G.constant * (P.rate j u) ^ 2) ≤ (room sign j).collarWidth u
  sideWidth_lower : ∀ sign j u, cut < u →
    1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower) ≤ (room sign j).sideWidth u
  first_edge : ∀ sign j u, cut < u → j.val = 0 → (room sign j).lower u < 0
  entering : ∀ sign (j : Fin m) (hj : 0 < j.val) u, cut < u →
    (room sign j).lower u = (room sign ⟨j.val - 1, by omega⟩).good u -
      (room sign ⟨j.val - 1, by omega⟩).collarWidth u
  defining : Bool → Fin m → ℂ → ℂ
  equation : ∀ sign j u, cut < u → (defining sign j (atHeight sign u ((room sign j).side u))).re = 0
  approximation : ∀ sign j z, z ∈ (room sign j).domain →
    ‖defining sign j z - (G.determination sign j).barrier j weight power z‖ ≤ G.error.value z.re
  inward_positive : ∀ sign j z, z ∈ (room sign j).domain →
    signedHeight sign z < (room sign j).side z.re → 0 < (defining sign j z).re
  inward_buffer : ∀ sign j z, z ∈ (room sign j).belowSide →
    weight * (∑ l ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale l z).re) +
      P.scale j z.re / (G.constant * Real.rpow (P.referenceLog j z.re) (power + 1)) ≤
        ((G.determination sign j).scale j z).re

namespace InwardSideRooms

variable {G : AngularGeometry P} {cut weight power : ℝ} (S : InwardSideRooms G cut weight power)

theorem domain_subset (sign : Bool) (j : Fin m) : (S.room sign j).domain ⊆ (G.room sign j).domain := by
  intro z hz
  have after : cut < z.re := S.start sign j ▸ hz.1
  refine ⟨(G.common_start sign j).trans_le S.cut_later |>.trans_lt after,
    (S.lower sign j _ after).trans_lt hz.2.1, hz.2.2.trans_le (S.upper sign j _ after)⟩

theorem collar_subset (sign : Bool) (j : Fin m) : (S.room sign j).collar ⊆ (G.room sign j).collar := by
  intro z hz
  have after : cut < z.re := S.start sign j ▸ hz.1.1
  refine ⟨S.domain_subset sign j hz.1, ?_⟩
  rw [← S.good sign j _ after]
  exact hz.2.trans_le (S.collar sign j _ after)

theorem fringe_subset (sign : Bool) (j : Fin m) : (S.room sign j).fringe ⊆ (G.room sign j).fringe := by
  intro z hz
  have after : cut < z.re := S.start sign j ▸ hz.1.1
  refine ⟨S.domain_subset sign j hz.1, ?_, hz.2.2.trans (S.side sign j _ after)⟩
  rw [← S.good sign j _ after]
  exact (sub_le_sub_left (S.collar sign j _ after) _).trans_lt hz.2.1

theorem nested (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (u : ℝ) (past : cut < u) :
    (S.room sign j).side u + (S.room sign j).sideWidth u <
      (S.room sign ⟨j.val + 1, hj⟩).good u - (S.room sign ⟨j.val + 1, hj⟩).collarWidth u := by
  rw [S.good sign _ u past]
  exact ((add_le_add (S.side sign j u past) (S.sideWidth sign j u past)).trans_lt
    (G.contours_nested sign j hj u (S.cut_later.trans_lt past))).trans_le
    (sub_le_sub_left (S.collar sign _ u past) _)

private theorem newOverlap (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) (z : ℂ)
    (past : cut < z.re) (above : (S.room sign j).good z.re - (S.room sign j).collarWidth z.re < signedHeight sign z)
    (below : signedHeight sign z ≤ (S.room sign j).side z.re) :
    z ∈ (S.room sign ⟨j.val + 1, hj⟩).domain := by
  let next : Fin m := ⟨j.val + 1, hj⟩
  have hnext : 0 < next.val := Nat.zero_lt_succ _
  have startNext : (S.room sign next).start < z.re := (S.start sign next).trans_lt past
  have pastJ : (S.room sign j).start < z.re := (S.start sign j).trans_lt past
  refine ⟨startNext, ?_, ?_⟩
  · rw [S.entering sign next hnext z.re past]
    exact above
  · have nesting := S.nested sign j hj z.re past
    obtain ⟨_, middle, high⟩ := (S.room sign next).ordered z.re startNext
    have first := (S.room sign j).side_positive z.re pastJ
    have second := (S.room sign next).side_positive z.re startNext
    have third := (S.room sign next).collar_positive z.re startNext
    change signedHeight sign z < (S.room sign next).upper z.re
    linarith only [below, nesting, middle, high, first, second, third]

/-- The paid inward rooms give an actual coupled angular geometry with
the original good contours, determinations, angles and rate controls.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:91–112,142–147. -/
def geometry : AngularGeometry P := by
  have oldStart sign j u (past : (S.room sign j).start < u) : (G.room sign j).start < u :=
    (G.common_start sign j).trans_le S.cut_later |>.trans_lt (S.start sign j ▸ past)
  have after sign j u (past : (S.room sign j).start < u) : cut < u := S.start sign j ▸ past
  refine {
    G with
    room := S.room
    commonStart := cut
    common_start := S.start
    path_start := G.path_start.trans S.cut_later
    domain_inside := fun sign j => (S.domain_subset sign j).trans (G.domain_inside sign j)
    path_domain := fun sign j => (S.domain_subset sign j).trans (G.path_domain sign j)
    sideWeight := weight
    sideWeight_positive := G.sideWeight_positive.trans_le S.weight_large
    sideWeight_large := G.sideWeight_large.trans S.weight_large
    sidePower := power
    sidePower_lower := S.power_lower
    sidePower_upper := S.power_upper
    dependency_dominance := fun r j positive leading => (G.dependency_dominance r j positive leading).trans S.weight_large
    reference_positive := fun sign j l u h => G.reference_positive sign j l u (oldStart sign j u h)
    real_rate_bounds := fun sign j l u h => G.real_rate_bounds sign j l u (oldStart sign j u h)
    real_rate_order := fun sign j i l u h => G.real_rate_order sign j i l u (oldStart sign j u h)
    real_gap_bounds := fun sign j i l u h => G.real_gap_bounds sign j i l u (oldStart sign j u h)
    relative_gap_speed := fun sign j l h u past => G.relative_gap_speed sign j l h u (oldStart sign j u past)
    reference_jet_bounds := fun sign j l r u hr order past => G.reference_jet_bounds sign j l r u hr order (oldStart sign j u past)
    gap_jet_bounds := fun sign j l i r u li hr order past => G.gap_jet_bounds sign j l i r u li hr order (oldStart sign j u past)
    second_rate_small := fun sign j l u h => G.second_rate_small sign j l u (oldStart sign j u h)
    angular_width := fun sign j z h => G.angular_width sign j z (S.domain_subset sign j h)
    angular_real := fun sign j l z jl h => G.angular_real sign j l z jl (S.domain_subset sign j h)
    angular_imaginary := fun sign j l z jl h => G.angular_imaginary sign j l z jl (S.domain_subset sign j h)
    angular_gap := fun sign j i l z ji il h => G.angular_gap sign j i l z ji il (S.domain_subset sign j h)
    angular_speed := fun sign j l z jl h => G.angular_speed sign j l z jl (S.domain_subset sign j h)
    vertical_real_speed := fun sign j l z jl h => G.vertical_real_speed sign j l z jl (S.domain_subset sign j h)
    horizontal_phase := fun sign j => by
      obtain ⟨c, u, old⟩ := G.horizontal_phase sign j
      exact ⟨c, u, fun z inside => old z (S.domain_subset sign j inside)⟩
    free_path_jets := fun sign j l r z jl hr h => G.free_path_jets sign j l r z jl hr (S.domain_subset sign j h)
    collar_width_lower := fun sign j u h => S.collarWidth_lower sign j u (after sign j u h)
    collar_width_upper := fun sign j u h => (S.collar sign j u (after sign j u h)).trans
      (G.collar_width_upper sign j u (oldStart sign j u h))
    collar_width_quarter := fun sign j u h => (S.collar sign j u (after sign j u h)).trans
      (G.collar_width_quarter sign j u (oldStart sign j u h))
    side_width_lower := fun sign j u h => S.sideWidth_lower sign j u (after sign j u h)
    rates_positive := fun sign j u h => G.rates_positive sign j u (oldStart sign j u h)
    good_equation := fun sign j u h => by
      rw [S.good sign j u (after sign j u h)]
      exact G.good_equation sign j u (oldStart sign j u h)
    good_phase := fun sign j u h => by
      rw [S.good sign j u (after sign j u h)]
      exact G.good_phase sign j u (oldStart sign j u h)
    sideDefining := S.defining
    side_equation := fun sign j u h => S.equation sign j u (after sign j u h)
    side_approximation := S.approximation
    good_cost := fun sign j z h => G.good_cost sign j z (S.collar_subset sign j h)
    retained_buffer := fun sign j l z jl h => G.retained_buffer sign j l z jl (S.domain_subset sign j h)
    side_buffer := fun sign j z h => S.inward_buffer sign j z (BandRoom.fringe_subset_belowSide _ h)
    later_ratio := fun sign j i l z ji il h => G.later_ratio sign j i l z ji il (S.fringe_subset sign j h)
    later_join_cost := fun sign j l z jl h => G.later_join_cost sign j l z jl (S.collar_subset sign j h)
    exceptional_speed_bound := fun sign j hj z h => G.exceptional_speed_bound sign j hj z (S.domain_subset sign j h)
    exceptional_large_speed := fun sign j hj u h => G.exceptional_large_speed sign j hj u (oldStart sign j u h)
    entering_boundary := S.entering
    contours_nested := S.nested
    inward_positive := S.inward_positive
    inward_buffer := fun sign j z hz bound => S.inward_buffer sign j z ⟨hz, bound⟩
    entering_overlap := ?_
    fringe_overlap := ?_
    root_ray := ?_
    first_lower := ?_ }
  · intro sign j hj z inside
    let prev : Fin m := ⟨j.val - 1, by omega⟩
    have past := after sign prev z.re inside.1.1
    have next : prev.val + 1 < m := by dsimp [prev]; omega
    have same : (⟨prev.val + 1, next⟩ : Fin m) = j := by apply Fin.ext; dsimp [prev]; omega
    have bounds := abs_lt.mp inside.2
    have below : signedHeight sign z ≤ (S.room sign prev).side z.re := by
      have order := (S.room sign prev).ordered z.re inside.1.1
      linarith [(S.room sign prev).side_positive z.re inside.1.1]
    exact same ▸ S.newOverlap sign prev next z past (by linarith) below
  · intro sign j next z inside
    exact S.newOverlap sign j next z (after sign j z.re inside.1.1) inside.2.1 inside.2.2
  · intro j hj sign u h
    have past := after sign j u h
    have lower := S.first_edge sign j u past hj
    obtain ⟨_, middle, high⟩ := (S.room sign j).ordered u h
    obtain ⟨good, _⟩ := (S.room sign j).collar_small u h
    have width := (S.room sign j).side_positive u h
    have collar := (S.room sign j).collar_positive u h
    refine ⟨by simpa using h, ?_, ?_⟩ <;> simp only [Complex.ofReal_re, signedHeight, Complex.ofReal_im, mul_zero]
    · exact lower
    · linarith
  · intro j hj sign u h
    rw [S.good (!sign) j u h]
    exact (neg_le_neg (S.lower sign j u h)).trans (G.first_lower j hj sign u (S.cut_later.trans_lt h))

#print axioms InwardSideRooms.geometry

end InwardSideRooms
end Hilbert16.CleanRoom.JointGrowth

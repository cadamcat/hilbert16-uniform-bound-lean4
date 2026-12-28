import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
/-! # Rejoining served rooms at their prescribed good contours

Moving a collar outward changes the lower edge of the next band. The
side and the determinations stay fixed. The previous estimates restrict
to the new rooms, apart from the estimates on the moved collars, which
are supplied at their selected phases.
Source: `02-flags.tex:581–619,636–697`; `03-separation.tex:115–118`;
`04-calculus.tex:101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Move the good contours within served rooms and keep the side and the
determinations. The new entering lower edges are the lower edges of the
moved collars. -/
def AngularGeometry.rejoinedRooms (G : AngularGeometry P) (B : (sign : Bool) → Fin m → BandRoom sign)
    (ε : Fin m → ℝ) (positive : ∀ j, 0 < ε j)
    (starts : ∀ sign j, (B sign j).start = G.commonStart)
    (within : ∀ sign j, (B sign j).domain ⊆ (G.room sign j).domain)
    (fringe : ∀ sign j, (B sign j).fringe ⊆ (G.room sign j).fringe)
    (side : ∀ sign j, (B sign j).side = (G.room sign j).side)
    (sideWidth : ∀ sign j, (B sign j).sideWidth = (G.room sign j).sideWidth)
    (first : ∀ sign (j : Fin m), j.val = 0 → (B sign j).lower = (G.room sign j).lower)
    (higher : ∀ sign j u, G.commonStart < u → (G.room sign j).good u ≤ (B sign j).good u)
    (inner : ∀ sign j u, G.commonStart < u →
      (G.room sign j).good u - (G.room sign j).collarWidth u ≤ (B sign j).good u - (B sign j).collarWidth u)
    (entering : ∀ sign (j : Fin m) (hj : 0 < j.val) u, G.commonStart < u →
      (B sign j).lower u = (B sign ⟨j.val - 1, by omega⟩).good u - (B sign ⟨j.val - 1, by omega⟩).collarWidth u)
    (width : ∀ sign j u, G.commonStart < u →
      ε j / (G.constant * (P.rate j u) ^ 2) ≤ (B sign j).collarWidth u ∧
      (B sign j).collarWidth u ≤ G.constant * ε j / (P.rate j u) ^ 2 ∧
      (B sign j).collarWidth u ≤ ε j / (4 * (P.rate j u) ^ 2))
    (angle : ∀ sign j u, G.commonStart < u →
      Real.cos (((G.determination sign j).logarithm j (atHeight sign u ((B sign j).good u))).im) = ε j / P.rate j u)
    (phase : ∀ sign j u, G.commonStart < u →
      0 < lateralSign sign * ((G.determination sign j).logarithm j (atHeight sign u ((B sign j).good u))).im ∧
      lateralSign sign * ((G.determination sign j).logarithm j (atHeight sign u ((B sign j).good u))).im < Real.pi / 2)
    (goodCost : ∀ sign j z, z ∈ (B sign j).collar →
      ((G.determination sign j).scale j z).re ≤ G.constant * ε j * P.joinCost j z.re)
    (laterCost : ∀ sign j i z, j < i → z ∈ (B sign j).collar →
      |((G.determination sign j).scale i z).re| ≤ G.error.value z.re * P.joinCost j z.re) : AngularGeometry P := by
  have oldStart (sign : Bool) (j : Fin m) {u : ℝ} (past : (B sign j).start < u) : (G.room sign j).start < u := by
    rwa [G.common_start, ← starts]
  have nextDomain (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) {z : ℂ}
      (late : G.commonStart < z.re) (low : (B sign j).good z.re - (B sign j).collarWidth z.re < signedHeight sign z)
      (high : signedHeight sign z ≤ (B sign j).side z.re) : z ∈ (B sign ⟨j.val + 1, hj⟩).domain := by
    let next : Fin m := ⟨j.val + 1, hj⟩
    have past : (B sign next).start < z.re := (starts sign next).trans_lt late
    have bound := entering sign next (by dsimp [next]; omega) z.re late
    have prev : (⟨next.val - 1, by have := next.isLt; omega⟩ : Fin m) = j := Fin.ext (by dsimp [next])
    rw [prev] at bound
    refine ⟨past, by change (B sign next).lower z.re < _; rwa [bound], ?_⟩
    have nested := G.contours_nested sign j hj z.re late
    have inner' := inner sign next z.re late
    have order := (B sign next).ordered z.re past
    have c0 := (B sign next).collar_positive z.re past
    have s0 := (B sign next).side_positive z.re past
    have sj0 := (G.room sign j).side_positive z.re ((G.common_start sign j).trans_lt late)
    rw [side] at high
    exact high.trans_lt (by linarith [order.2.1, order.2.2])
  refine { G with
    room := B
    common_start := starts
    domain_inside := fun sign j => (within sign j).trans (G.domain_inside sign j)
    path_domain := fun sign j => (within sign j).trans (G.path_domain sign j)
    epsilon := ε
    epsilon_positive := positive
    reference_positive := fun sign j i u past => G.reference_positive sign j i u (oldStart sign j past)
    real_rate_bounds := fun sign j i u past => G.real_rate_bounds sign j i u (oldStart sign j past)
    real_rate_order := fun sign j i l u past => G.real_rate_order sign j i l u (oldStart sign j past)
    real_gap_bounds := fun sign j i l u past => G.real_gap_bounds sign j i l u (oldStart sign j past)
    relative_gap_speed := fun sign j i h u past => G.relative_gap_speed sign j i h u (oldStart sign j past)
    reference_jet_bounds := fun sign j i r u r0 hr past => G.reference_jet_bounds sign j i r u r0 hr (oldStart sign j past)
    gap_jet_bounds := fun sign j i l r u order r0 hr past => G.gap_jet_bounds sign j i l r u order r0 hr (oldStart sign j past)
    second_rate_small := fun sign j i u past => G.second_rate_small sign j i u (oldStart sign j past)
    angular_width := fun sign j z hz => G.angular_width sign j z (within sign j hz)
    angular_real := fun sign j i z h hz => G.angular_real sign j i z h (within sign j hz)
    angular_imaginary := fun sign j i z h hz => G.angular_imaginary sign j i z h (within sign j hz)
    angular_gap := fun sign j i l z h q hz => G.angular_gap sign j i l z h q (within sign j hz)
    angular_speed := fun sign j i z h hz => G.angular_speed sign j i z h (within sign j hz)
    vertical_real_speed := fun sign j i z h hz => G.vertical_real_speed sign j i z h (within sign j hz)
    horizontal_phase := fun sign j => by
      obtain ⟨c, U, bound⟩ := G.horizontal_phase sign j
      exact ⟨c, U, fun z hz hu => bound z (within sign j hz) hu⟩
    free_path_jets := fun sign j l r z h hr hz => G.free_path_jets sign j l r z h hr (within sign j hz)
    collar_width_lower := fun sign j u h => (width sign j u ((starts sign j).symm.trans_lt h)).1
    collar_width_upper := fun sign j u h => (width sign j u ((starts sign j).symm.trans_lt h)).2.1
    collar_width_quarter := fun sign j u h => (width sign j u ((starts sign j).symm.trans_lt h)).2.2
    side_width_lower := fun sign j u h => by rw [sideWidth]; exact G.side_width_lower sign j u (oldStart sign j h)
    rates_positive := fun sign j u h => G.rates_positive sign j u (oldStart sign j h)
    good_equation := fun sign j u h => angle sign j u ((starts sign j).symm.trans_lt h)
    good_phase := fun sign j u h => phase sign j u ((starts sign j).symm.trans_lt h)
    side_equation := fun sign j u h => by rw [side]; exact G.side_equation sign j u (oldStart sign j h)
    side_approximation := fun sign j z hz => G.side_approximation sign j z (within sign j hz)
    good_cost := goodCost
    retained_buffer := fun sign j i z h hz => G.retained_buffer sign j i z h (within sign j hz)
    side_buffer := fun sign j z hz => G.side_buffer sign j z (fringe sign j hz)
    later_ratio := fun sign j i l z h hl hz => G.later_ratio sign j i l z h hl (fringe sign j hz)
    later_join_cost := laterCost
    exceptional_speed_bound := fun sign j h z hz => G.exceptional_speed_bound sign j h z (within sign j hz)
    exceptional_large_speed := fun sign j h u past large => G.exceptional_large_speed sign j h u (oldStart sign j past) large
    entering_boundary := entering
    contours_nested := fun sign j h u late => by
      rw [side, sideWidth]
      exact (G.contours_nested sign j h u late).trans_le (inner sign ⟨j.val + 1, h⟩ u late)
    inward_positive := fun sign j z hz below => G.inward_positive sign j z (within sign j hz) (by rwa [← side])
    inward_buffer := fun sign j z hz below => G.inward_buffer sign j z (within sign j hz) (by rwa [← side])
    entering_overlap := ?_
    fringe_overlap := fun sign j hj z hz => nextDomain sign j hj ((starts sign j).symm.trans_lt hz.1.1) hz.2.1 hz.2.2
    root_ray := ?_
    first_lower := fun j root sign u late => by
      rw [first sign j root]
      exact (G.first_lower j root sign u late).trans (higher (!sign) j u late) }
  · intro sign j hj z hz
    let prev : Fin m := ⟨j.val - 1, by omega⟩
    have next : (⟨prev.val + 1, by have := j.isLt; dsimp [prev]; omega⟩ : Fin m) = j :=
      Fin.ext (by dsimp [prev]; omega)
    have before := (B sign prev).ordered z.re hz.1.1
    have sw := (B sign prev).side_positive z.re hz.1.1
    have h := abs_lt.mp hz.2
    have hit := nextDomain sign prev (by have := j.isLt; dsimp [prev]; omega)
      ((starts sign prev).symm.trans_lt hz.1.1) (by linarith [h.1]) (by linarith [h.2, before.2.1])
    rwa [next] at hit
  · intro j root sign u late
    have ray := (G.root_ray j root sign u (oldStart sign j late)).2.1
    have order := (B sign j).ordered u late
    have good := (B sign j).collar_small u late
    have c0 := (B sign j).collar_positive u late
    have s0 := (B sign j).side_positive u late
    have height : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
    change (B sign j).start < (u : ℂ).re ∧ (B sign j).lower (u : ℂ).re < signedHeight sign (u : ℂ) ∧
      signedHeight sign (u : ℂ) < (B sign j).upper (u : ℂ).re
    rw [height, Complex.ofReal_re, first sign j root]
    exact ⟨late, by simpa [height] using ray, by linarith [order.2.1, order.2.2, good.1]⟩

#print axioms AngularGeometry.rejoinedRooms

end Hilbert16.CleanRoom

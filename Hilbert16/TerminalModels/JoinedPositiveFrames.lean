import Hilbert16.Blueprint.Controls
import Hilbert16.TerminalModels.ChartClockFloorFrames
import Hilbert16.TerminalModels.ContactChartPieces
import Hilbert16.TerminalModels.ContactChartCovers
import Hilbert16.TerminalModels.TerminalFrameMono
/-! # One frame for a positive chart clock

The original nozero data and one contact room determine the frame before any
later tolerance. The frame keeps the original clock power and profile powers,
and it adds the contact exponent `1`. On the bounded base, state bins of the
lower-ratio band and of the contact charts meet that frame. On the unbounded
base the same frame accepts the original box. Ordinary inputs and profile
coefficients stay hypotheses of the contact branch.
Source: 09-subdivision.tex:113–146,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)
open Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The original nozero frame sits inside the contact frame. Both margins
and the room are the smaller of the two sources, and both exponent lists
are kept. -/
theorem joined_positive_contact_frame {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (c : ℝ) (hc : 0 < c) (hne : 0 < N.profiles.count)
    (width chartRoom : ℝ) (hwidth : 0 < width) (hchartRoom : 0 < chartRoom)
    (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ (F G : TerminalAnalyticFrame),
      N.profiles.FitsFrame F ∧ N.factor.FitsFrame F ∧
        N.clockPower ∈ F.clockPowers ∧ F.regularMargin = c ∧
        F.clockPowers ⊆ G.clockPowers ∧ F.profilePowers ⊆ G.profilePowers ∧
        F.profileCountBound ≤ G.profileCountBound ∧
        F.argumentCountBound ≤ G.argumentCountBound ∧
        F.analyticBound ≤ G.analyticBound ∧
        G.room ≤ F.room ∧ G.regularMargin ≤ F.regularMargin ∧
        (1 : ℚ) ∈ G.clockPowers ∧ 1 ≤ G.profileCountBound ∧
        ((1 : ℚ), (0 : ℚ)) ∈ G.profilePowers ∧
        N.factor.ordinaryCount + N.profiles.count + 2 ≤ G.argumentCountBound ∧
        2 * N.factor.field.bound ≤ G.analyticBound ∧
        G.room ≤ 2 * chartRoom ∧
        G.regularMargin ≤
          c₀ * min 1 ((1 + width) ^ ((N.clockPower : ℝ) - 1)) := by
  let qv : ℝ := (N.clockPower : ℝ) - 1
  let contactMargin : ℝ := c₀ * min 1 ((1 + width) ^ qv)
  let powers := (Finset.univ : Finset (Fin N.profiles.count)).image
    fun j => (N.profiles.clockPower j, N.profiles.statePower j)
  let F : TerminalAnalyticFrame := {
    clockPowers := {N.clockPower}
    statePowers := ∅
    profilePowers := powers
    profileCountBound := N.profiles.count
    argumentCountBound := N.factor.ordinaryCount + N.profiles.count + 1
    analyticBound := N.factor.field.bound
    analyticBound_positive := N.factor.field.bound_positive
    room := N.factor.radius
    room_positive := N.factor.radius_positive
    regularMargin := c
    regularMargin_positive := hc
    rateMargin := 1
    rateMargin_positive := by norm_num }
  let G : TerminalAnalyticFrame := {
    clockPowers := {N.clockPower} ∪ {(1 : ℚ)}
    statePowers := ∅
    profilePowers := powers ∪ {((1 : ℚ), (0 : ℚ))}
    profileCountBound := N.profiles.count
    argumentCountBound := N.factor.ordinaryCount + N.profiles.count + 2
    analyticBound := 2 * N.factor.field.bound
    analyticBound_positive :=
      mul_pos (by norm_num : (0 : ℝ) < 2) N.factor.field.bound_positive
    room := min N.factor.radius (2 * chartRoom)
    room_positive := lt_min N.factor.radius_positive
      (mul_pos (by norm_num : (0 : ℝ) < 2) hchartRoom)
    regularMargin := min c contactMargin
    regularMargin_positive := by
      dsimp only [contactMargin, qv]
      exact lt_min hc
        (mul_pos hc₀ (lt_min one_pos (Real.rpow_pos_of_pos (by linarith) _)))
    rateMargin := 1
    rateMargin_positive := by norm_num }
  have hprofiles : N.profiles.FitsFrame F := by
    refine ⟨le_rfl, ?_⟩
    intro j
    show (N.profiles.clockPower j, N.profiles.statePower j) ∈ powers
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hfactor : N.factor.FitsFrame F := ⟨le_rfl, le_rfl, le_rfl⟩
  have hclockF : N.clockPower ∈ F.clockPowers := Finset.mem_singleton_self _
  have hmarginEq : F.regularMargin = c := rfl
  have hclockSub : F.clockPowers ⊆ G.clockPowers := by
    show ({N.clockPower} : Finset ℚ) ⊆ {N.clockPower} ∪ {(1 : ℚ)}
    intro x hx
    exact Finset.mem_union_left _ hx
  have hprofSub : F.profilePowers ⊆ G.profilePowers := by
    show powers ⊆ powers ∪ {((1 : ℚ), (0 : ℚ))}
    intro x hx
    exact Finset.mem_union_left _ hx
  have hcountSub : F.profileCountBound ≤ G.profileCountBound := le_rfl
  have hargsSub : F.argumentCountBound ≤ G.argumentCountBound := by
    show N.factor.ordinaryCount + N.profiles.count + 1 ≤
      N.factor.ordinaryCount + N.profiles.count + 2
    omega
  have hanalyticSub : F.analyticBound ≤ G.analyticBound := by
    show N.factor.field.bound ≤ 2 * N.factor.field.bound
    exact le_mul_of_one_le_left N.factor.field.bound_positive.le (by norm_num : (1 : ℝ) ≤ 2)
  have hroomSub : G.room ≤ F.room := by
    show min N.factor.radius (2 * chartRoom) ≤ N.factor.radius
    exact min_le_left _ _
  have hmarginSub : G.regularMargin ≤ F.regularMargin := by
    show min c contactMargin ≤ c
    exact min_le_left _ _
  have hclock1 : (1 : ℚ) ∈ G.clockPowers := by
    show (1 : ℚ) ∈ {N.clockPower} ∪ {(1 : ℚ)}
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hprofBound : 1 ≤ G.profileCountBound := by
    show 1 ≤ N.profiles.count
    exact Nat.succ_le_of_lt hne
  have hprofPow : ((1 : ℚ), (0 : ℚ)) ∈ G.profilePowers := by
    show ((1 : ℚ), (0 : ℚ)) ∈ powers ∪ {((1 : ℚ), (0 : ℚ))}
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hargs : N.factor.ordinaryCount + N.profiles.count + 2 ≤
      G.argumentCountBound := le_rfl
  have hanalytic : 2 * N.factor.field.bound ≤ G.analyticBound := le_rfl
  have hroomG : G.room ≤ 2 * chartRoom := by
    show min N.factor.radius (2 * chartRoom) ≤ 2 * chartRoom
    exact min_le_right _ _
  have hmarginG : G.regularMargin ≤
      c₀ * min 1 ((1 + width) ^ ((N.clockPower : ℝ) - 1)) := by
    show min c contactMargin ≤ contactMargin
    exact min_le_right _ _
  exact ⟨F, G, hprofiles, hfactor, hclockF, hmarginEq, hclockSub, hprofSub,
    hcountSub, hargsSub, hanalyticSub, hroomSub, hmarginSub, hclock1, hprofBound,
    hprofPow, hargs, hanalytic, hroomG, hmarginG⟩

end Hilbert16.TerminalModels

import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodSmooth
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
/-! # A signed angular room beginning at the prescribed cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- Continuous extensions of the positive contour levels give a signed room
on the entire open forward range. The lower boundary is assembled from the
good contour and collar of its predecessor.
Source: `02-flags.tex:288–295,581–634`. -/
theorem initialSetup_room_at_start
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H) (compatible : BandCompatible H T.S0)
    (sign : Bool) (good side upper : Fin m → ℝ → ℝ)
    (goodContinuous : ∀ j, Continuous (good j)) (sideContinuous : ∀ j, Continuous (side j))
    (upperContinuous : ∀ j, Continuous (upper j))
    (goodEq : ∀ j u, T.S0 < u → good j u = T.good sign j u)
    (sideEq : ∀ j u, T.S0 < u → side j u = T.side sign j u)
    (upperEq : ∀ j u, T.S0 < u → upper j u = T.upr sign j u)
    (positive : ∀ j u, T.S0 ≤ u → 0 < P.rate j u) (j : Fin m) :
    ∃ B : BandRoom sign, B.start = T.S0 ∧ B.collarWidth = T.cw j ∧ ∀ u, T.S0 < u →
      B.lower u = T.lowerF sign j u ∧ B.good u = T.good sign j u ∧
      B.side u = T.side sign j u ∧ B.upper u = T.upr sign j u ∧
      B.collarWidth u = T.cw j u ∧ B.sideWidth u = T.sw j u := by
  let collar (l : Fin m) (u : ℝ) := T.cw l (max u T.S0)
  have collarContinuous (l : Fin m) : Continuous (collar l) := by
    have continuousOn : ContinuousOn (T.cw l) (Ici T.S0) := by
      unfold Setup.cw
      apply continuousOn_const.div
      · exact continuousOn_const.mul ((rate_continuous P l).continuousOn.pow 2)
      · intro u hu
        have h := positive l u hu
        positivity
    exact continuousOn.comp_continuous (continuous_id.max continuous_const) (fun u => le_max_right u T.S0)
  let lower (u : ℝ) :=
    if h : j.val = 0 then -(good j u / 4)
    else good ⟨j.val - 1, by omega⟩ u - collar ⟨j.val - 1, by omega⟩ u
  have lowerContinuous : Continuous lower := by
    by_cases first : j.val = 0
    · simp only [lower, first, dite_true]
      change Continuous (-(fun u : ℝ => good j u / 4))
      exact ((goodContinuous j).div_const 4).neg
    · simp only [lower, first, dite_false]
      let prev : Fin m := ⟨j.val - 1, by omega⟩
      change Continuous (good prev - collar prev)
      exact (goodContinuous prev).sub (collarContinuous prev)
  have lowerEq (u : ℝ) (late : T.S0 < u) : lower u = T.lowerF sign j u := by
    by_cases first : j.val = 0 <;>
      simp only [lower, Setup.lowerF, first, dite_true, dite_false, goodEq _ u late,
        collar, max_eq_left late.le]
  let B : BandRoom sign := {
    start := T.S0
    lower := lower
    good := good j
    side := side j
    upper := upper j
    collarWidth := T.cw j
    sideWidth := T.sw j
    continuous_lower := lowerContinuous
    continuous_good := goodContinuous j
    continuous_side := sideContinuous j
    continuous_upper := upperContinuous j
    smooth_good := (T.good_contDiffOn sign j).congr (fun u hu => goodEq j u hu)
    collar_positive := fun u hu => T.cw_pos j hu
    side_positive := fun u hu => T.sw_pos j hu
    collar_small := by
      intro u late
      rw [goodEq j u late]
      refine ⟨T.good_pos sign j late, ?_⟩
      have small := T.cw_small sign j late
      linarith only [small, T.good_pos sign j late]
    ordered := by
      intro u late
      rw [lowerEq u late, goodEq j u late, sideEq j u late, upperEq j u late]
      refine ⟨T.lowerF_lt compatible sign j late, ?_, ?_⟩
      · have h₁ := T.v1_sub_good sign j late
        have h₂ := (T.side_spec sign j late).1
        linarith only [h₁, h₂]
      · have h₁ := (T.side_spec sign j late).2.1
        have h₂ := T.v2_add_sw sign j late
        linarith only [h₁, h₂] }
  exact ⟨B, rfl, rfl, fun u late => ⟨lowerEq u late, goodEq j u late, sideEq j u late,
    upperEq j u late, rfl, rfl⟩⟩

#print axioms initialSetup_room_at_start

end Hilbert16.FramePolynomial.ChartRoomAssembly

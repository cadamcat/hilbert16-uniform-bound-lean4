import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.AuxiliaryBandRooms
import Hilbert16.ChartRoomContinuation.AuxiliaryGeometry
import Hilbert16.FlagContours.Geometry
import Hilbert16.FlagContours.Nesting
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Room
import Hilbert16.FlagContours.RoomEst
import Hilbert16.FlagContours.Rooms
import Hilbert16.OneRateLayers.PathSupply.Pending.BandRoomCut
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryWithRooms
/-! # The chart-size upper cut of the auxiliary rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagContours.Setup

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Set
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} (T : Setup H)

private theorem sideWidth_continuousOn (j : Fin m) : ContinuousOn (T.sw j) (Ioi T.S0) := by
  unfold sw
  apply continuousOn_const.div
  · exact (continuousOn_const.mul (rate_continuous P j).continuousOn).mul
      ((continuousOn_const.add (refLog_continuous P j).continuousOn).pow 8)
  · intro u hu
    have := (T.reg hu).rate_pos' j
    have := (T.reg hu).f_ge j
    have := T.Cg_ge.1
    positivity

/-- Trimming the auxiliary rooms to chart size preserves the whole part at
or below each side, all joins, and the original angular controls. -/
theorem exists_auxiliaryChartGeometry (hc : BandCompatible H T.S0) {S : ℝ} (hS : T.S0 < S)
    (hSP : P.start ≤ S)
    (hdom : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w)
    (E : VanishingModulus) (hE : ErrorControl T E) :
    ∃ G : AngularGeometry P,
      G.commonStart = S ∧ G.determination = D ∧ G.sideWeight = T.w ∧ G.sidePower = T.K ∧
      G.epsilon = (fun j => 2 * T.ε j) ∧ G.constant = T.Cg ∧ G.error = E ∧
      G.jetOrder = N ∧ G.polylogPower = T.Pw ∧ G.bufferPower = 8 ∧
      (∀ sign j, (G.room sign j).good = (T.auxiliaryRoom hc hS sign j).good ∧
        (G.room sign j).side = (T.auxiliaryRoom hc hS sign j).side ∧
        (G.room sign j).belowSide = (T.auxiliaryRoom hc hS sign j).belowSide ∧
        (G.room sign j).domain ⊆ (T.auxiliaryRoom hc hS sign j).domain) ∧
      (∀ sign j u, S < u →
        (G.room sign j).upper u ≤ (G.room sign j).side u + 2 * (G.room sign j).sideWidth u ∧
        (G.room sign j).sideWidth u ≤
          2 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower)) ∧
      ∀ sign (j : Fin m), j.val = 0 → ∀ u, S < u →
        -(1 / P.rate j u) ≤ (G.room sign j).lower u := by
  let G := T.auxiliaryGeometry hc hS hSP hdom E hE
  let w (j : Fin m) := frz (T.sw j) S
  have w_eq (j : Fin m) {u : ℝ} (hu : S < u) : w j u = T.sw j u := frz_of_le hu.le
  have cut (sign : Bool) (j : Fin m) :=
    BandRoom.exists_cut (G.room sign j) (w j) (G.room sign j).lower
      (frz_continuous (T.sideWidth_continuousOn j) hS) (G.room sign j).continuous_lower
      (fun u hu => by
        have after : S < u := hu
        rw [w_eq j after]
        exact T.sw_pos j (hS.trans after))
      (fun u hu => by
        have after : S < u := hu
        exact (w_eq j after).le)
      (fun u hu => ((G.room sign j).ordered u hu).1)
  choose R startEq lowerEq goodEq sideEq upperEq collarEq widthEq using cut
  have lower_eq (sign : Bool) (j : Fin m) : (R sign j).lower = (G.room sign j).lower := by
    funext u
    rw [lowerEq sign j]
    exact max_self _
  have subDomain (sign : Bool) (j : Fin m) : (R sign j).domain ⊆ (G.room sign j).domain := by
    intro z hz
    obtain ⟨after, lower, upper⟩ := hz
    rw [startEq sign j] at after
    rw [lower_eq sign j] at lower
    rw [upperEq sign j] at upper
    exact ⟨after, lower, (lt_min_iff.mp upper).1⟩
  have below_eq (sign : Bool) (j : Fin m) :
      (R sign j).belowSide = (G.room sign j).belowSide := by
    ext z
    constructor
    · exact fun hz => ⟨subDomain sign j hz.1, by simpa only [sideEq sign j] using hz.2⟩
    · intro hz
      have after : S < z.re := hz.1.1
      have pos : 0 < w j z.re := by
        rw [w_eq j after]
        exact T.sw_pos j (hS.trans after)
      have side : signedHeight sign z ≤ (G.room sign j).side z.re := hz.2
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [startEq sign j]
        exact hz.1.1
      · rw [lower_eq sign j]
        exact hz.1.2.1
      · rw [upperEq sign j]
        exact lt_min hz.1.2.2 (by linarith only [pos, side])
      · simpa only [sideEq sign j] using side
  have fringe_next (sign : Bool) (i : Fin m) (hi : i.val + 1 < m) :
      (R sign i).fringe ⊆ (R sign ⟨i.val + 1, hi⟩).domain := by
    intro z hz
    let j : Fin m := ⟨i.val + 1, hi⟩
    have fringe : z ∈ (G.room sign i).fringe := ⟨subDomain sign i hz.1,
      by simpa only [goodEq sign i, collarEq sign i] using hz.2.1,
      by simpa only [sideEq sign i] using hz.2.2⟩
    have after : S < z.re := fringe.1.1
    have next : z ∈ (G.room sign j).domain := G.fringe_overlap sign i hi fringe
    have nextSide : signedHeight sign z ≤ (G.room sign j).side z.re := by
      have nest : (G.room sign i).side z.re + (G.room sign i).sideWidth z.re <
          (G.room sign j).good z.re - (G.room sign j).collarWidth z.re :=
        G.contours_nested sign i hi z.re after
      have order := ((G.room sign j).ordered z.re next.1).2.1
      have swI := (G.room sign i).side_positive z.re fringe.1.1
      have swJ := (G.room sign j).side_positive z.re next.1
      have cwJ := (G.room sign j).collar_positive z.re next.1
      have side : signedHeight sign z ≤ (G.room sign i).side z.re := fringe.2.2
      linarith only [nest, order, swI, swJ, cwJ, side]
    have member : z ∈ (G.room sign j).belowSide := ⟨next, nextSide⟩
    rw [← below_eq sign j] at member
    exact member.1
  have entering (sign : Bool) (j : Fin m) (hj : 0 < j.val) :
      (R sign ⟨j.val - 1, by omega⟩).collar ⊆ (R sign j).domain := by
    intro z hz
    let i : Fin m := ⟨j.val - 1, by omega⟩
    have hi : i.val + 1 < m := by dsimp [i]; omega
    have eq : (⟨i.val + 1, hi⟩ : Fin m) = j := by apply Fin.ext; dsimp [i]; omega
    have dist := abs_lt.mp hz.2
    have order := ((R sign i).ordered z.re hz.1.1).2.1
    have pos := (R sign i).side_positive z.re hz.1.1
    have fringe : z ∈ (R sign i).fringe := ⟨hz.1,
      by linarith only [dist.1], by linarith only [dist.2, order, pos]⟩
    have next := fringe_next sign i hi fringe
    rwa [eq] at next
  have root (j : Fin m) (hj : j.val = 0) (sign : Bool) (u : ℝ) (hu : G.commonStart < u) :
      (u : ℂ) ∈ (R sign j).domain := by
    have original := G.root_ray j hj sign u hu
    have after : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    have side : 0 < (G.room sign j).side u := by
      linarith [((G.room sign j).ordered u after).2.1, (G.room sign j).collar_small u after,
        (G.room sign j).collar_positive u after, (G.room sign j).side_positive u after]
    have member : (u : ℂ) ∈ (G.room sign j).belowSide := by
      refine ⟨original, ?_⟩
      simpa only [signedHeight, Complex.ofReal_im, mul_zero, Complex.ofReal_re] using side.le
    rw [← below_eq sign j] at member
    exact member.1
  obtain ⟨G', rooms, common, det, weight, power, angles, constant, error, order, polylog, buffer⟩ :=
    AngularGeometry.exists_withRooms G R G.bufferPower le_rfl
      (fun sign j => (startEq sign j).trans (G.common_start sign j)) goodEq sideEq collarEq subDomain
      (fun sign j u hu => by rw [widthEq sign j]; exact (w_eq j hu).le)
      (fun sign j u hu => by
        rw [widthEq sign j, w_eq j hu]
        exact G.side_width_lower sign j u hu)
      (fun sign j hj u hu => by
        rw [lower_eq sign j, goodEq sign _, collarEq sign _]
        exact G.entering_boundary sign j hj u hu)
      entering fringe_next root
      (fun j hj sign u hu => by
        rw [lower_eq sign j, goodEq (!sign) j]
        exact G.first_lower j hj sign u hu)
  refine ⟨G', common, det, weight, power, angles, constant, error, order, polylog, buffer, ?_, ?_, ?_⟩
  · intro sign j
    rw [rooms]
    exact ⟨goodEq sign j, sideEq sign j, below_eq sign j, subDomain sign j⟩
  · intro sign j u hu
    rw [rooms, upperEq sign j, sideEq sign j, widthEq sign j]
    refine ⟨min_le_right _ _, ?_⟩
    have rate := (T.reg (hS.trans hu)).rate_pos' j
    have large := (T.reg (hS.trans hu)).f_ge j
    have positive := G.constant_positive
    rw [w_eq j hu, constant, buffer]
    change 1 / (T.Cg * P.rate j u * (1 + P.referenceLog j u) ^ 8) ≤
      2 / (T.Cg * P.rate j u * (1 + P.referenceLog j u) ^ 8)
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · intro sign j hj u hu
    rw [rooms, lower_eq sign j]
    change -(1 / P.rate j u) ≤ frz (T.auxiliaryLower sign j) S u
    rw [frz_of_le hu.le, auxiliaryLower, dite_eq_left hj]
    have base := (T.good_bounds sign j (hS.trans hu)).2
    have rate := (T.reg (hS.trans hu)).rate_pos' j
    rw [show 2 / P.rate j u = 2 * (1 / P.rate j u) by ring] at base
    linarith only [base, one_div_pos.mpr rate]

#print axioms exists_auxiliaryChartGeometry

end Hilbert16.FlagContours.Setup

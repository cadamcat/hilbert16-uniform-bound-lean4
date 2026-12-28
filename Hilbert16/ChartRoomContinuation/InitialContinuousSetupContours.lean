import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialPhaseBracketAtCut
import Hilbert16.ChartRoomContinuation.InitialPhaseLevelsAtCut
import Hilbert16.ChartRoomContinuation.InitialShiftedSideAtCut
import Hilbert16.PackageProofs.RetainedContours.Construction.Room
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.SideDeriv
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Continuous phase contours and sides at the prescribed cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- The good contour, uncorrected side, upper contour and corrected side
have continuous extensions to the cut. Only the corrected side uses the
chosen additive error.
Source: `02-flags.tex:288–295,581–634` and `04-calculus.tex:795–812`. -/
theorem initialSetup_contours_at_cut
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) (shift : ℝ → ℝ) (continuousShift : Continuous shift)
    (shiftBounds : ∀ u, T.S0 < u → 0 ≤ shift u ∧ shift u ≤ 1 / 100)
    (cutRate : 0 < P.rate j T.S0) (cutLog : 0 < P.referenceLog j T.S0)
    (cutDomain : ∀ t ∈ Icc (0 : ℝ) (2 / P.rate j T.S0), atHeight sign T.S0 t ∈ (D sign j).domain) :
    ∃ good side upper shifted : ℝ → ℝ,
      Continuous good ∧ Continuous side ∧ Continuous upper ∧ Continuous shifted ∧
      ∀ u, T.S0 < u → good u = T.good sign j u ∧ side u = T.side sign j u ∧
        upper u = T.upr sign j u ∧
        T.lroot sign j 1 u < shifted u ∧ shifted u < T.lroot sign j 2 u ∧
        T.side sign j u ≤ shifted u ∧
        ((D sign j).barrier j T.w T.K (atHeight sign u (shifted u))).re + shift u = 0 := by
  obtain ⟨good, contGood, _, goodEq⟩ :=
    initialSetup_levelRoot_at_cut T sign j 0 cutRate cutLog cutDomain
  obtain ⟨lo, contLo, loFacts, loEq⟩ :=
    initialSetup_levelRoot_at_cut T sign j 1 cutRate cutLog cutDomain
  obtain ⟨hi, contHi, hiFacts, hiEq⟩ :=
    initialSetup_levelRoot_at_cut T sign j 2 cutRate cutLog cutDomain
  obtain ⟨upper, contUpper, _, upperEq⟩ :=
    initialSetup_levelRoot_at_cut T sign j 3 cutRate cutLog cutDomain
  have ordered := initialSetup_cut_contours_ordered T sign j contLo contHi loEq hiEq
    (loFacts T.S0 le_rfl).2 (hiFacts T.S0 le_rfl).2
  have bracket (t : ℝ) (ht : t ∈ Icc (lo T.S0) (hi T.S0)) :
      atHeight sign T.S0 t ∈ (D sign j).domain ∧
        lg (D sign j) sign j T.S0 t ∈ Complex.slitPlane := by
    have height : t ∈ Icc (0 : ℝ) (2 / P.rate j T.S0) :=
      ⟨(loFacts T.S0 le_rfl).1.1.le.trans ht.1, ht.2.trans (hiFacts T.S0 le_rfl).1.2.le⟩
    exact ⟨cutDomain t height, initialSetup_cut_slit T sign j cutRate cutDomain height⟩
  obtain ⟨shifted, contShifted, shiftedEq⟩ := initialSetup_shiftedSide_at_cut T sign j
    shift continuousShift shiftBounds lo hi contLo contHi loEq hiEq ordered cutRate bracket
  obtain ⟨side, contSide, sideFacts⟩ := initialSetup_shiftedSide_at_cut T sign j
    (fun _ => 0) continuous_const (fun _ _ => by norm_num) lo hi contLo contHi loEq hiEq
    ordered cutRate bracket
  have sideEq (u : ℝ) (late : T.S0 < u) : side u = T.side sign j u := by
    have old := T.side_spec sign j late
    have new := sideFacts u late
    have anti := barrier_strictAntiOn (T.reg late) T.hC T.hP T.hw T.hwt (T.hε j).2 T.hεh
      (T.ε_pos j).le sign j T.hK2 T.hK4 (fun t ht => T.window_props sign j late ht)
    by_contra differs
    have strict := lt_of_le_of_ne new.2.2.1 (Ne.symm differs)
    have h := anti ⟨old.1.le, old.2.1.le⟩ ⟨new.1.le, new.2.1.le⟩ strict
    simp only [add_zero] at new
    linarith only [h, old.2.2, new.2.2.2]
  exact ⟨good, side, upper, shifted, contGood, contSide, contUpper, contShifted,
    fun u late => ⟨goodEq u late, sideEq u late, upperEq u late, shiftedEq u late⟩⟩

#print axioms initialSetup_contours_at_cut

end Hilbert16.FramePolynomial.ChartRoomAssembly

import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialRoomBufferPower
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
/-! # The angular room at a corrected polynomial side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- A side between phase levels one and two admits the polynomial width.
The resulting room keeps the earlier lower edge and good collar and lies
inside the room ending at phase level three.
Source `02-flags.tex:581–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialShiftedAdmissiblePowerRoom_exists_from_cut
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (sign : Bool) (j : Fin m) (base : BandRoom sign) {cut c : ℝ}
    {n : ℕ} (buffer : T.K + 2 ≤ (n : ℝ))
    (cutLe : T.S0 ≤ cut)
    (cutRegular : 0 < P.rate j cut ∧ -1 < P.referenceLog j cut) (constant : 4 ≤ c) (startEq : base.start = cut)
    (goodEq : ∀ u, cut < u → base.good u = T.good sign j u)
    (collarEq : base.collarWidth = T.cw j)
    (upperEq : ∀ u, cut < u → base.upper u = T.upr sign j u)
    (side : ℝ → ℝ) (continuousSide : ContinuousOn side (Ici cut))
    (bracket : ∀ u, T.S0 < u → side u ∈ Icc (T.lroot sign j 1 u) (T.lroot sign j 2 u)) :
    ∃ B : BandRoom sign, B.start = cut ∧ B.lower = base.lower ∧ B.good = base.good ∧
      B.collarWidth = base.collarWidth ∧ B.domain ⊆ base.domain ∧
      ∀ u, cut < u → B.side u = side u ∧
        B.sideWidth u = 2 / (c * P.rate j u * (1 + P.referenceLog j u) ^ n) ∧
        B.upper u = side u + 2 * B.sideWidth u ∧ B.upper u < base.upper u := by
  let sw (u : ℝ) := 2 / (c * P.rate j u * (1 + P.referenceLog j u) ^ n)
  have cPositive := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) constant
  have positive (u : ℝ) (late : T.S0 < u) : 0 < sw u := by
    have rate := (T.reg late).rate_pos' j
    have ref : 0 < 1 + P.referenceLog j u := by linarith [(T.reg late).f_ge j]
    dsimp only [sw]
    positivity
  have widthBudget (u : ℝ) (late : T.S0 < u) :
      2 * sw u ≤ 1 / (P.rate j u * (1 + P.referenceLog j u) ^ n) := by
    have rate := (T.reg late).rate_pos' j
    have ref : 0 < 1 + P.referenceLog j u := by linarith [(T.reg late).f_ge j]
    dsimp only [sw]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h := mul_le_mul_of_nonneg_right constant
      (show 0 ≤ P.rate j u * (1 + P.referenceLog j u) ^ n by positivity)
    linarith only [h]
  have upperBound (u : ℝ) (late : T.S0 < u) : side u + 2 * sw u < T.upr sign j u := by
    have h := initialLevelTwo_buffered_upper_allowance T sign j late buffer
    linarith only [h, (bracket u late).2, widthBudget u late]
  have swContinuous : ContinuousOn sw (Ici cut) := by
    apply continuousOn_const.div
    · exact (continuousOn_const.mul (rate_continuous P j).continuousOn).mul
        ((continuousOn_const.add (refLog_continuous P j).continuousOn).pow n)
    · intro u hu
      obtain ⟨rate, ref⟩ : 0 < P.rate j u ∧ -1 < P.referenceLog j u := by
        rcases (show cut ≤ u from hu).eq_or_lt with same | after
        · exact same ▸ cutRegular
        · have regular := T.reg (cutLe.trans_lt after)
          exact ⟨regular.rate_pos' j, by linarith [regular.f_ge j]⟩
      have refPositive : 0 < 1 + P.referenceLog j u := by linarith
      positivity
  have continuousClamp (f : ℝ → ℝ) (hf : ContinuousOn f (Ici cut)) :
      Continuous (frz f cut) :=
    hf.comp_continuous (continuous_id.max continuous_const) (fun u => le_max_right u cut)
  let B : BandRoom sign :=
    { base with
      side := frz side cut
      upper := frz (fun u => side u + 2 * sw u) cut
      sideWidth := sw
      continuous_side := continuousClamp side continuousSide
      continuous_upper := continuousClamp _ (continuousSide.add (continuousOn_const.mul swContinuous))
      side_positive := fun u hu => positive u (cutLe.trans_lt (startEq ▸ hu))
      ordered := fun u hu => by
        have past : cut < u := startEq ▸ hu
        have late := cutLe.trans_lt past
        have hwidth := widthBudget u late
        have hpositive := positive u late
        refine ⟨(base.ordered u hu).1, ?_, ?_⟩
        · change base.good u + base.collarWidth u < frz side cut u - sw u
          rw [goodEq u past, collarEq, frz_of_le past.le]
          have h := initialLevelOne_buffered_inner_allowance T sign j late buffer
          linarith only [h, (bracket u late).1, hwidth, hpositive]
        · change frz side cut u + sw u < frz (fun v => side v + 2 * sw v) cut u
          simp only [frz_of_le past.le]
          linarith only [hpositive] }
  refine ⟨B, startEq, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz
    have past : cut < z.re := startEq ▸ hz.1
    have upperLe : B.upper z.re ≤ base.upper z.re := by
      change frz (fun u => side u + 2 * sw u) cut z.re ≤ base.upper z.re
      rw [frz_of_le past.le, upperEq _ past]
      exact (upperBound _ (cutLe.trans_lt past)).le
    exact ⟨hz.1, hz.2.1, hz.2.2.trans_le upperLe⟩
  · intro u past
    refine ⟨frz_of_le past.le, rfl, ?_, ?_⟩
    · change frz (fun v => side v + 2 * sw v) cut u = side u + 2 * sw u
      rw [frz_of_le past.le]
    · change frz (fun v => side v + 2 * sw v) cut u < base.upper u
      rw [frz_of_le past.le, upperEq u past]
      exact upperBound u (cutLe.trans_lt past)

#print axioms initialShiftedAdmissiblePowerRoom_exists_from_cut

end Hilbert16.FramePolynomial.ChartRoomAssembly

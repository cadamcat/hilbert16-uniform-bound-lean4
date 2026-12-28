import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualLemmas
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyActionRoom
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyDomainOpen
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
/-!
# Residual layer rooms: `ly_larger_room`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalModels
open Hilbert16.BoxKernels (argOrd argProf argOrdC argProfC mkArgC)

variable {k r : ℕ}

/- Proof sketch. Put `w` for the assembled argument; `lyT w = t`, `lyE w = E`, `lyH w = H`,
`lyZ w = z`, `lyEta w = η` (`simp` with `Fin.append_left/right`). Parameter: `‖η - c.2‖ < ρp`
gives `‖lyO w - ω₀‖ < ρO + ρp < ρ₁` (`hc.2.1`, `K.hO`), `‖lyY w‖, ‖lyδ w‖ ≤ Yc + ρp`
(`hc.2.2.1`), `|lyδ w| < 1/16` (`K.hδ`), `‖lyM w - c.2 last‖ < ρp < 1/64` with
`c.2 last ∈ [0, 9]` (`hc.2.2.2`, `K.hp`). Time: `innerTime σ t` is within `ρs < 1/128` of
`[0, 1]` (for `σ = false` use `1 - s`). So `ly_action_room` applies to `lyAct σ w`: profile
domain, `‖lyFactor‖ < 2 < 4`, `‖y‖ ≥ 1/2`, and all anchoring powers `≤ 64^{|a_j|} ≤ lyKa a ≤ Ka`
(`W.Ka_le`; `64^{|a_j|} ≤ 64^{Σ|a|}` by `Real.rpow_le_rpow_of_exponent_le`). Slots: pure
`‖Y_j y^{a_j}‖ ≤ (Yc + ρp) Ka`, fast `‖E_j P‖ + ‖H_j P'‖ ≤ 2 ρm Ka`, ratio
`‖δ / y‖ ≤ 2 (Yc + ρp) ≤ 2 (Yc + ρp) Ka`; all `< min ρ₁ ρ₃ / 2` (`K.hY`, `K.hm`); state
`‖z‖ ≤ |c.1| + 3 ρs ≤ Zc + 3 ρs < min ρ₁ ρ₃` (`hc.1`, `K.hZ`). Hence `lyMap` and `lyMap0` lie in
`polyC (complexify ω₀) 0 ρ₁ ∩ {‖argProfC‖ < ρ₃ ∧ ‖last‖ < ρ₃}` (`ordA_mkArgC`, `profA_mkArgC`,
`lastA_mkArgC`), which `W.Rd.resid_room` puts in `W.Rd.resid.domain`. -/
/-- The complex room of the residual layer specs at a realized center lies in
the domain of the residual layer field. -/
theorem ly_larger_room {f : ComplexSpace (k + r + 1) → ℂ} {a b : Fin r → ℚ} {ω₀ : Space k}
    {K : LyConst} (W : LyRoom f a b ω₀ K) (σ : Bool) (c : ℝ × Space (lyDim k r))
    (hc : c ∈ W.centerSet) (t z : ℂ) (E H : ComplexSpace r) (η : ComplexSpace (lyDim k r))
    (ht : ∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < K.ρs) (hE : ‖E‖ < K.ρm) (hH : ‖H‖ < K.ρm)
    (hz : ‖z - (c.1 : ℂ)‖ < K.ρs + 2 * K.ρs) (hη : ‖η - complexify c.2‖ < K.ρp) :
    Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η ∈ lyDomain W.Rd.resid a b σ := by
  let w : LyArg k r := Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
    (fun _ : Fin 1 => z)) η
  have hwT : lyT w = t := by simp [w, lyT]
  have hwE : lyE w = E := by
    funext j
    simp [w, lyE]
  have hwH : lyH w = H := by
    funext j
    simp [w, lyH]
  have hwZ : lyZ w = z := by simp [w, lyZ]
  have hwEta : lyEta w = η := by
    funext j
    simp [w, lyEta]

  have hOrdDiff : ‖argOrdC η - complexify (argOrd c.2)‖ < K.ρp := by
    refine (pi_norm_lt_iff K.ρp_pos).2 ?_
    intro i
    have hi := lt_of_le_of_lt
      (norm_le_pi_norm (η - complexify c.2) (Fin.castAdd 1 (Fin.castAdd (r + 1) i))) hη
    simpa [Pi.sub_apply, argOrdC, argOrd, complexify] using hi
  have hYDiff : ‖(fun j : Fin r => argProfC η (Fin.castSucc j)) -
      complexify (fun j : Fin r => argProf c.2 (Fin.castSucc j))‖ < K.ρp := by
    refine (pi_norm_lt_iff K.ρp_pos).2 ?_
    intro j
    have hi := lt_of_le_of_lt
      (norm_le_pi_norm (η - complexify c.2)
        (Fin.castAdd 1 (Fin.natAdd k (Fin.castSucc j)))) hη
    simpa [Pi.sub_apply, argProfC, argProf, complexify] using hi
  have hDeltaDiff : ‖argProfC η (Fin.last r) -
      (c.2 (Fin.castAdd 1 (Fin.natAdd k (Fin.last r))) : ℂ)‖ < K.ρp := by
    have hi := lt_of_le_of_lt
      (norm_le_pi_norm (η - complexify c.2)
        (Fin.castAdd 1 (Fin.natAdd k (Fin.last r)))) hη
    simpa [Pi.sub_apply, argProfC, argProf, complexify] using hi
  have hMDiff : ‖η (Fin.last _) - (c.2 (Fin.last _) : ℂ)‖ < K.ρp := by
    have hi := lt_of_le_of_lt (norm_le_pi_norm (η - complexify c.2) (Fin.last _)) hη
    simpa [Pi.sub_apply, complexify] using hi

  have hOrdCenter : ‖complexify (argOrd c.2) - complexify ω₀‖ ≤ K.ρO := by
    calc
      ‖complexify (argOrd c.2) - complexify ω₀‖ =
          ‖complexify (argOrd c.2 - ω₀)‖ := by congr 1; ext i; simp [complexify]
      _ = ‖argOrd c.2 - ω₀‖ := Hilbert16.TerminalAnnuli.norm_complexify _
      _ ≤ K.ρO := hc.2.1
  have hOrd : ‖argOrdC η - complexify ω₀‖ < K.ρ₁ := by
    calc
      ‖argOrdC η - complexify ω₀‖ ≤
          ‖argOrdC η - complexify (argOrd c.2)‖ +
            ‖complexify (argOrd c.2) - complexify ω₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < K.ρp + K.ρO := add_lt_add_of_lt_of_le hOrdDiff hOrdCenter
      _ < K.ρ₁ := by nlinarith [K.hO]

  have hYCenter : ‖complexify (fun j : Fin r => argProf c.2 (Fin.castSucc j))‖ ≤ K.Yc := by
    rw [Hilbert16.TerminalAnnuli.norm_complexify]
    calc
      ‖(fun j : Fin r => argProf c.2 (Fin.castSucc j))‖ ≤ ‖argProf c.2‖ := by
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        intro j
        exact norm_le_pi_norm (argProf c.2) (Fin.castSucc j)
      _ ≤ K.Yc := hc.2.2.1
  have hYNorm : ‖lyY w‖ ≤ K.Yc + K.ρp := by
    have hYProj : lyY w = fun j : Fin r => argProfC η (Fin.castSucc j) := by
      unfold lyY
      rw [hwEta]
    have hdiff : ‖lyY w - complexify (fun j : Fin r => argProf c.2 (Fin.castSucc j))‖ < K.ρp := by
      rw [hYProj]
      exact hYDiff
    calc
      ‖lyY w‖ = ‖(lyY w - complexify (fun j : Fin r => argProf c.2 (Fin.castSucc j))) +
          complexify (fun j : Fin r => argProf c.2 (Fin.castSucc j))‖ := by congr 1 <;> abel
      _ ≤ ‖lyY w - complexify (fun j : Fin r => argProf c.2 (Fin.castSucc j))‖ +
          ‖complexify (fun j : Fin r => argProf c.2 (Fin.castSucc j))‖ := norm_add_le _ _
      _ ≤ K.ρp + K.Yc := add_le_add hdiff.le hYCenter
      _ = K.Yc + K.ρp := by ring

  have hDeltaCenter : ‖(c.2 (Fin.castAdd 1 (Fin.natAdd k (Fin.last r))) : ℂ)‖ ≤ K.Yc := by
    have hcoord : ‖complexify (argProf c.2) (Fin.last r)‖ ≤
        ‖complexify (argProf c.2)‖ := norm_le_pi_norm (complexify (argProf c.2)) (Fin.last r)
    calc
      ‖(c.2 (Fin.castAdd 1 (Fin.natAdd k (Fin.last r))) : ℂ)‖ =
          ‖complexify (argProf c.2) (Fin.last r)‖ := by simp [argProf, complexify]
      _ ≤ ‖complexify (argProf c.2)‖ := hcoord
      _ = ‖argProf c.2‖ := Hilbert16.TerminalAnnuli.norm_complexify _
      _ ≤ K.Yc := hc.2.2.1
  have hDeltaNorm : ‖lyδ w‖ ≤ K.Yc + K.ρp := by
    have hdiff : ‖lyδ w - (c.2 (Fin.castAdd 1 (Fin.natAdd k (Fin.last r))) : ℂ)‖ < K.ρp := by
      simpa [lyδ, hwEta] using hDeltaDiff
    calc
      ‖lyδ w‖ = ‖(lyδ w - (c.2 (Fin.castAdd 1 (Fin.natAdd k (Fin.last r))) : ℂ)) +
          (c.2 (Fin.castAdd 1 (Fin.natAdd k (Fin.last r))) : ℂ)‖ := by congr 1 <;> abel
      _ ≤ ‖lyδ w - (c.2 (Fin.castAdd 1 (Fin.natAdd k (Fin.last r))) : ℂ)‖ +
          ‖(c.2 (Fin.castAdd 1 (Fin.natAdd k (Fin.last r))) : ℂ)‖ := norm_add_le _ _
      _ ≤ K.ρp + K.Yc := add_le_add hdiff.le hDeltaCenter
      _ = K.Yc + K.ρp := by ring

  have hMCenter : c.2 (Fin.last _) ∈ Icc (0 : ℝ) 9 := hc.2.2.2
  have hM : ‖lyM w - (c.2 (Fin.last _) : ℂ)‖ < K.ρp := by
    simpa [lyM, hwEta] using hMDiff
  have hMsmall : ‖lyM w - (c.2 (Fin.last _) : ℂ)‖ < 1 / 64 :=
    lt_of_lt_of_le hM (le_of_lt K.hp)

  have hzNorm : ‖z‖ < min K.ρ₁ K.ρ₃ := by
    have hcenter : ‖(c.1 : ℂ)‖ ≤ K.Zc := by simpa [Complex.norm_real] using hc.1
    calc
      ‖z‖ = ‖(z - (c.1 : ℂ)) + (c.1 : ℂ)‖ := by congr 1 <;> ring
      _ ≤ ‖z - (c.1 : ℂ)‖ + ‖(c.1 : ℂ)‖ := norm_add_le _ _
      _ < (K.ρs + 2 * K.ρs) + K.Zc := add_lt_add_of_lt_of_le hz hcenter
      _ < min K.ρ₁ K.ρ₃ := by nlinarith [K.hZ]
  have hzLy : ‖lyZ w‖ < min K.ρ₁ K.ρ₃ := by simpa [hwZ] using hzNorm

  have hTimeNear : ∃ u ∈ Icc (0 : ℝ) 1, ‖innerTime σ t - (u : ℂ)‖ < 1 / 128 := by
    obtain ⟨s, hs, hts⟩ := ht
    cases σ with
    | false =>
        refine ⟨1 - s, ?_, ?_⟩
        · rcases hs with ⟨hs0, hs1⟩
          constructor
          · nlinarith [hs1]
          · nlinarith [hs0]
        · have heq : (1 : ℂ) - t - ((1 - s : ℝ) : ℂ) = -(t - (s : ℂ)) := by
            push_cast
            ring
          change ‖(1 : ℂ) - t - ((1 - s : ℝ) : ℂ)‖ < 1 / 128
          rw [heq, norm_neg]
          exact lt_trans hts K.hs
    | true =>
        refine ⟨s, hs, ?_⟩
        simpa [innerTime] using lt_trans hts K.hs

  have hDeltaSmall : ‖lyδ w‖ < 1 / 16 := by
    exact lt_of_le_of_lt hDeltaNorm K.hδ
  have hAction := ly_action_room hMCenter hDeltaSmall hMsmall hTimeNear
  have hActionDomain : lyAct σ w ∈ complexActionProfileDomain := by
    simpa [lyAct, hwT, hwEta, lyδ, lyM] using hAction.1
  have hFactorSmall : ‖lyFactor σ w‖ < 2 := by
    have h := hAction.2.2.2.1
    simpa [lyFactor, lyRatio, lyAct, hwT, hwEta, lyδ, lyM] using h
  have hFactor : ‖lyFactor σ w‖ < 4 := lt_trans hFactorSmall (by norm_num)

  have hPowerStart : ∀ j : Fin r, ‖complexActionStartProfile (a j) (lyAct σ w)‖ ≤ K.Ka := by
    intro j
    have hbase := (hAction.2.2.2.2 ((a j : ℚ) : ℝ)).1
    have hexp : |((a j : ℚ) : ℝ)| ≤ ∑ i : Fin r, |((a i : ℚ) : ℝ)| :=
      Finset.single_le_sum (f := fun i : Fin r => |((a i : ℚ) : ℝ)|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have hpow : Real.rpow 64 |((a j : ℚ) : ℝ)| ≤
        Real.rpow 64 (∑ i : Fin r, |((a i : ℚ) : ℝ)|) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    calc
      ‖complexActionStartProfile (a j) (lyAct σ w)‖ ≤ Real.rpow 64 |((a j : ℚ) : ℝ)| := by
        simpa [lyAct, hwT, hwEta, lyδ, lyM] using hbase
      _ ≤ Real.rpow 64 (∑ i : Fin r, |((a i : ℚ) : ℝ)|) := hpow
      _ = lyKa a := rfl
      _ ≤ K.Ka := W.Ka_le
  have hPowerEnd : ∀ j : Fin r, ‖complexActionEndProfile (a j) (lyAct σ w)‖ ≤ K.Ka := by
    intro j
    have hbase := (hAction.2.2.2.2 ((a j : ℚ) : ℝ)).2
    have hexp : |((a j : ℚ) : ℝ)| ≤ ∑ i : Fin r, |((a i : ℚ) : ℝ)| :=
      Finset.single_le_sum (f := fun i : Fin r => |((a i : ℚ) : ℝ)|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have hpow : Real.rpow 64 |((a j : ℚ) : ℝ)| ≤
        Real.rpow 64 (∑ i : Fin r, |((a i : ℚ) : ℝ)|) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    calc
      ‖complexActionEndProfile (a j) (lyAct σ w)‖ ≤ Real.rpow 64 |((a j : ℚ) : ℝ)| := by
        simpa [lyAct, hwT, hwEta, lyδ, lyM] using hbase
      _ ≤ Real.rpow 64 (∑ i : Fin r, |((a i : ℚ) : ℝ)|) := hpow
      _ = lyKa a := rfl
      _ ≤ K.Ka := W.Ka_le

  have hLeftPower : ∀ j : Fin r, ‖lyLeftPow σ (a j) w‖ ≤ K.Ka := by
    intro j
    cases σ with
    | false => simpa [lyLeftPow] using hPowerEnd j
    | true => simpa [lyLeftPow] using hPowerStart j
  have hRightPower : ∀ j : Fin r, ‖lyRightPow σ (a j) w‖ ≤ K.Ka := by
    intro j
    cases σ with
    | false => simpa [lyRightPow] using hPowerStart j
    | true => simpa [lyRightPow] using hPowerEnd j

  have hPureSlot : ∀ j : Fin r,
      ‖lyY w j * complexActionStartProfile (a j) (lyAct σ w)‖ < min K.ρ₁ K.ρ₃ := by
    intro j
    have hYj : ‖lyY w j‖ ≤ K.Yc + K.ρp := le_trans (norm_le_pi_norm (lyY w) j) hYNorm
    have hbase_nonneg : 0 ≤ K.Yc + K.ρp := add_nonneg K.Yc_nonneg (le_of_lt K.ρp_pos)
    calc
      ‖lyY w j * complexActionStartProfile (a j) (lyAct σ w)‖ =
          ‖lyY w j‖ * ‖complexActionStartProfile (a j) (lyAct σ w)‖ := norm_mul _ _
      _ ≤ (K.Yc + K.ρp) * ‖complexActionStartProfile (a j) (lyAct σ w)‖ :=
        mul_le_mul_of_nonneg_right hYj (norm_nonneg _)
      _ ≤ (K.Yc + K.ρp) * K.Ka := mul_le_mul_of_nonneg_left (hPowerStart j) hbase_nonneg
      _ < min K.ρ₁ K.ρ₃ := by nlinarith [K.hY, lt_min K.ρ₁_pos K.ρ₃_pos]
  have hFastSlot : ∀ j : Fin r,
      ‖lyE w j * lyLeftPow σ (a j) w + lyH w j * lyRightPow σ (a j) w‖ <
        min K.ρ₁ K.ρ₃ := by
    intro j
    have hEj : ‖lyE w j‖ ≤ K.ρm := by rw [hwE]; exact le_trans (norm_le_pi_norm E j) hE.le
    have hHj : ‖lyH w j‖ ≤ K.ρm := by rw [hwH]; exact le_trans (norm_le_pi_norm H j) hH.le
    have hLeft : ‖lyE w j * lyLeftPow σ (a j) w‖ ≤ K.ρm * K.Ka := by
      rw [norm_mul]
      calc
        ‖lyE w j‖ * ‖lyLeftPow σ (a j) w‖ ≤ K.ρm * ‖lyLeftPow σ (a j) w‖ :=
          mul_le_mul_of_nonneg_right hEj (norm_nonneg _)
        _ ≤ K.ρm * K.Ka := mul_le_mul_of_nonneg_left (hLeftPower j) (le_of_lt K.ρm_pos)
    have hRight : ‖lyH w j * lyRightPow σ (a j) w‖ ≤ K.ρm * K.Ka := by
      rw [norm_mul]
      calc
        ‖lyH w j‖ * ‖lyRightPow σ (a j) w‖ ≤ K.ρm * ‖lyRightPow σ (a j) w‖ :=
          mul_le_mul_of_nonneg_right hHj (norm_nonneg _)
        _ ≤ K.ρm * K.Ka := mul_le_mul_of_nonneg_left (hRightPower j) (le_of_lt K.ρm_pos)
    calc
      ‖lyE w j * lyLeftPow σ (a j) w + lyH w j * lyRightPow σ (a j) w‖ ≤
          ‖lyE w j * lyLeftPow σ (a j) w‖ +
            ‖lyH w j * lyRightPow σ (a j) w‖ := norm_add_le _ _
      _ ≤ K.ρm * K.Ka + K.ρm * K.Ka := add_le_add hLeft hRight
      _ < min K.ρ₁ K.ρ₃ := by nlinarith [K.hm, lt_min K.ρ₁_pos K.ρ₃_pos]

  have hRatioSmall : ‖lyδ w / lyRatio σ w‖ < min K.ρ₁ K.ρ₃ := by
    have hy : (1 / 2 : ℝ) ≤ ‖lyRatio σ w‖ := by
      simpa [lyRatio, lyAct, hwT, hwEta, lyδ, lyM] using hAction.2.1
    have hypos : 0 < ‖lyRatio σ w‖ := by linarith
    have hquot : ‖lyδ w‖ / ‖lyRatio σ w‖ ≤ 2 * ‖lyδ w‖ := by
      rw [div_le_iff₀ hypos]
      nlinarith [mul_le_mul_of_nonneg_left hy (norm_nonneg (lyδ w))]
    have hbase : 2 * (K.Yc + K.ρp) < min K.ρ₁ K.ρ₃ := by
      have hnonneg : 0 ≤ K.Yc + K.ρp := add_nonneg K.Yc_nonneg (le_of_lt K.ρp_pos)
      have hscale : K.Yc + K.ρp ≤ (K.Yc + K.ρp) * K.Ka := by
        nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr K.Ka_ge)]
      nlinarith [K.hY, lt_min K.ρ₁_pos K.ρ₃_pos]
    calc
      ‖lyδ w / lyRatio σ w‖ = ‖lyδ w‖ / ‖lyRatio σ w‖ := norm_div _ _
      _ ≤ 2 * ‖lyδ w‖ := hquot
      _ ≤ 2 * (K.Yc + K.ρp) := mul_le_mul_of_nonneg_left hDeltaNorm (by norm_num)
      _ < min K.ρ₁ K.ρ₃ := hbase

  have hSlotsCoord : ∀ j : Fin (r + 1), ‖lySlots a b σ w j‖ < min K.ρ₁ K.ρ₃ := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [lySlots, Fin.snoc_last, lyRatio] using hRatioSmall
    · simp only [lySlots, Fin.snoc_castSucc]
      by_cases hb : b j = 0
      · rw [if_pos hb]
        exact hPureSlot j
      · rw [if_neg hb]
        exact hFastSlot j
  have hSlots0Coord : ∀ j : Fin (r + 1), ‖lySlots0 a b σ w j‖ < min K.ρ₁ K.ρ₃ := by
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [lySlots0, Fin.snoc_last, lyRatio] using hRatioSmall
    · simp only [lySlots0, Fin.snoc_castSucc]
      by_cases hb : b j = 0
      · rw [if_pos hb]
        exact hPureSlot j
      · rw [if_neg hb]
        simp only [norm_zero]
        exact lt_min K.ρ₁_pos K.ρ₃_pos
  have hSlotsNorm : ‖lySlots a b σ w‖ < min K.ρ₁ K.ρ₃ :=
    (pi_norm_lt_iff (lt_min K.ρ₁_pos K.ρ₃_pos)).2 hSlotsCoord
  have hSlots0Norm : ‖lySlots0 a b σ w‖ < min K.ρ₁ K.ρ₃ :=
    (pi_norm_lt_iff (lt_min K.ρ₁_pos K.ρ₃_pos)).2 hSlots0Coord

  have hMapRoom (X : ComplexSpace (r + 1)) (hX : ‖X‖ < min K.ρ₁ K.ρ₃) :
      mkArgC (lyO w) X (lyZ w) ∈ Hilbert16.BoxKernels.polyC (complexify ω₀) 0 K.ρ₁ ∩
        {q | ‖argProfC q‖ < K.ρ₃ ∧ ‖q (Fin.last _)‖ < K.ρ₃} := by
    change (‖argOrdC (mkArgC (lyO w) X (lyZ w)) - complexify ω₀‖ < K.ρ₁ ∧
      ‖argProfC (mkArgC (lyO w) X (lyZ w))‖ < K.ρ₁ ∧
      ‖mkArgC (lyO w) X (lyZ w) (Fin.last _) - (0 : ℂ)‖ < K.ρ₁) ∧
      (‖argProfC (mkArgC (lyO w) X (lyZ w))‖ < K.ρ₃ ∧
        ‖mkArgC (lyO w) X (lyZ w) (Fin.last _)‖ < K.ρ₃)
    rw [ordA_mkArgC, profA_mkArgC, lastA_mkArgC]
    simp only [sub_zero]
    exact ⟨⟨by simpa [lyO, hwEta] using hOrd,
        lt_of_lt_of_le hX (min_le_left _ _), lt_of_lt_of_le hzLy (min_le_left _ _)⟩,
      ⟨lt_of_lt_of_le hX (min_le_right _ _), lt_of_lt_of_le hzLy (min_le_right _ _)⟩⟩

  have hMap : lyMap a b σ w ∈ W.Rd.resid.domain := by
    rw [lyMap]
    exact W.Rd.resid_room (hMapRoom (lySlots a b σ w) hSlotsNorm)
  have hMap0 : lyMap0 a b σ w ∈ W.Rd.resid.domain := by
    rw [lyMap0]
    exact W.Rd.resid_room (hMapRoom (lySlots0 a b σ w) hSlots0Norm)

  change w ∈ lyDomain W.Rd.resid a b σ
  change lyAct σ w ∈ complexActionProfileDomain ∧ ‖lyδ w‖ < 1 / 16 ∧
    ‖lyFactor σ w‖ < 4 ∧ lyMap a b σ w ∈ W.Rd.resid.domain ∧
      lyMap0 a b σ w ∈ W.Rd.resid.domain
  exact ⟨hActionDomain, hDeltaSmall, hFactor, hMap, hMap0⟩

end Hilbert16.PowerAnnuli

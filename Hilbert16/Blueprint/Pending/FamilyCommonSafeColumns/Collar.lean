import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns.Bounds
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns.Interval
import Hilbert16.Blueprint.Systems
import Hilbert16.SafeColumns.CollarWindow
import Hilbert16.SafeColumns.Collars
import Hilbert16.SafeColumns.Columns
/-! # Real sweep displacement on entering collar windows -/

noncomputable section

namespace Hilbert16.Blueprint.FamilyCommonSafeColumns

open Set Filter Hilbert16.SafeColumns

/-- A column in the middle half keeps each active collar window inside the
controlled interval, where its sweep moves by at most half the detuning. -/
theorem collar_change {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {σ : Type} (S : FamilyPoleSweeps T σ) (G C δ L F₀ D₀ : ℝ)
    (hG : 0 < G) (hGT : T.commonBound ≤ G) (hGS : S.constant ≤ G)
    (hC : 0 ≤ C) (hF₀7 : ∀ y, F₀ ≤ y → y ^ 7 ≤ Real.exp (y / 2))
    (hF₀D : D₀ ≤ Real.exp (F₀ / 2))
    (hDspec : ∀ D, D₀ ≤ D → 1 ≤ D ∧ G < D ∧
      2 * C * G * Real.exp T.startFloor * D * Real.exp (-D) ≤ L / 4 ∧
      (4 * G ^ 2 * C * Real.exp T.startFloor * 2 ^ (T.polylogBound + 1)) *
        (D ^ (T.polylogBound + 2) * Real.exp (-D)) ≤ 1 ∧
      (4 * G ^ 3 * Real.exp 1 * C * Real.exp T.startFloor * 2 ^ (T.polylogBound + 1)) *
        (D ^ (T.polylogBound + 4) * Real.exp (-D)) ≤ δ / 2)
    (i : ι) (c : σ) (a u : ℝ) (hstart : (T.test i).geometry.commonStart < a)
    (hu : u ∈ Icc (a + L / 4) (a + L / 4 + L / 2)) (hL : 0 < L)
    (hfF₀ : F₀ ≤ (T.test i).path.referenceLog (S.owner c) u)
    (herror : ∀ s ∈ Icc a (a + L), (T.test i).geometry.error.value s ≤ 1)
    (x : ℝ → ℝ) (hx : Differentiable ℝ x)
    (hxpos : ∀ s ∈ Icc a (a + L), 0 < deriv x s)
    (hslope : ∀ s ∈ Icc a (a + L), deriv x s ≤
      S.constant * (T.test i).path.scale (S.owner c) s *
        (T.test i).path.rate (S.owner c) s)
    (hj : 0 < (S.owner c).val)
    (hactive : (T.test i).path.scale (S.owner c) u /
      Real.rpow ((T.test i).path.referenceLog (S.owner c) u)
        ((T.test i).geometry.sidePower + 3) < (T.test i).path.enteringExceptional (S.owner c))
    (t : ℝ) (ht : (T.test i).geometry.commonStart < t)
    (hwin : |(T.test i).path.referenceLog ⟨(S.owner c).val - 1, by omega⟩ t -
      (T.test i).path.referenceLog ⟨(S.owner c).val - 1, by omega⟩ u| ≤
        C * Real.log (2 + (T.test i).path.enteringExceptional (S.owner c))) :
    t ∈ Icc a (a + L) ∧ |x t - x u| ≤ δ / 2 := by
  let P := (T.test i).path
  let geo := (T.test i).geometry
  let j := S.owner c
  let p : Fin m := ⟨j.val - 1, by omega⟩
  let D := P.enteringExceptional j
  let f := P.referenceLog j u
  have huI : u ∈ Icc a (a + L) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hus : geo.commonStart < u := hstart.trans_le huI.1
  have hroom : ∀ s, geo.commonStart < s → (geo.room true j).start < s := by
    intro s hs
    rwa [geo.common_start]
  have hf1 : 1 < f := geo.reference_positive true j j u (hroom u hus)
  have hreal := geo.real_rate_bounds true j j u (hroom u hus)
  have hlog0 : 0 ≤ 1 + Real.log f := by have := Real.log_nonneg hf1.le; linarith
  have hpolylog : (1 + Real.log f) ^ geo.polylogPower ≤
      (1 + Real.log f) ^ T.polylogBound :=
    pow_le_pow_right₀ (by have := Real.log_nonneg hf1.le; linarith) (T.polylog_bound i)
  have hgeoG : geo.constant ≤ G := (T.geometry_bound i).trans hGT
  have hΛf : P.rate j u ≤ G * f * (1 + Real.log f) ^ T.polylogBound := by
    calc P.rate j u ≤ geo.constant * f * (1 + Real.log f) ^ geo.polylogPower := hreal.2
      _ ≤ G * f * (1 + Real.log f) ^ T.polylogBound := by gcongr
  have hK : geo.sidePower + 3 ≤ 7 := by linarith [geo.sidePower_upper]
  have hactive' : Real.exp f / Real.rpow f (geo.sidePower + 3) < D := hactive
  obtain ⟨hDf, hfu, hf2D⟩ := exceptional_controls_owner hf1.le hfF₀ hF₀7 hK hactive'
  have hDD₀ : D₀ ≤ D := hF₀D.trans (le_of_lt (lt_of_le_of_lt
    (Real.exp_le_exp.mpr (by linarith)) hDf))
  obtain ⟨hD1, hGD, hWsmall, hsmall, hmoveSmall⟩ := hDspec D hDD₀
  have hΛu : P.rate j u ≤ G * (2 * D) ^ (T.polylogBound + 1) := by
    have hlog : 1 + Real.log f ≤ f := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < f); linarith
    calc P.rate j u ≤ G * f * (1 + Real.log f) ^ T.polylogBound := hΛf
      _ ≤ G * f * f ^ T.polylogBound := by gcongr
      _ = G * f ^ (T.polylogBound + 1) := by ring
      _ ≤ G * (2 * D) ^ (T.polylogBound + 1) := by gcongr
  have hrefj := differentiable_and_deriv (P.referenceLog_smooth j)
  have hrefp := differentiable_and_deriv (P.referenceLog_smooth p)
  have hspeed : ∀ s, geo.commonStart < s →
      Real.exp D * Real.exp (-T.startFloor) / G ≤ P.rate p s := by
    intro s hs
    have hgc : geo.constant < D := hgeoG.trans_lt hGD
    have h1 := geo.exceptional_large_speed true j hj s (hroom s hs) hgc
    have hfloor := T.start_floor i true j hj
    rw [geo.common_start] at hfloor
    have hexp : Real.exp (-T.startFloor) ≤ Real.exp (s - P.anchor) := by
      apply Real.exp_le_exp.mpr
      linarith
    calc Real.exp D * Real.exp (-T.startFloor) / G
        ≤ Real.exp D * Real.exp (s - P.anchor) / geo.constant := by
          apply div_le_div₀ (by positivity) (by gcongr) geo.constant_positive hgeoG
      _ ≤ P.rate p s := h1
  let W := 2 * C * G * Real.exp T.startFloor * D * Real.exp (-D)
  have htu : |t - u| ≤ W := by
    have hc : 0 < Real.exp D * Real.exp (-T.startFloor) / G := by positivity
    have h1 := mul_abs_sub_le_of_le_deriv hrefp.1 (s0 := min u t)
      (fun s hs => hspeed s (lt_of_lt_of_le (lt_min hus ht) hs)) hc.le
      (min_le_left _ _) (min_le_right _ _)
    have hlog : Real.log (2 + D) ≤ 2 * D := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + D by linarith)
      linarith
    have h2 : Real.exp D * Real.exp (-T.startFloor) / G * |t - u| ≤ C * (2 * D) :=
      h1.trans (hwin.trans (mul_le_mul_of_nonneg_left hlog hC))
    have heq : W = C * (2 * D) / (Real.exp D * Real.exp (-T.startFloor) / G) := by
      dsimp [W]
      rw [Real.exp_neg, Real.exp_neg]
      field_simp
    rw [heq, le_div_iff₀ hc]
    linarith
  have htI : t ∈ Icc a (a + L) := by
    have hb := abs_le.mp (htu.trans hWsmall)
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨htI, ?_⟩
  have hmove := collar_sweep_change_on_Icc (x := x)
    (Fj := P.referenceLog j) (Fp := P.referenceLog p) (s0 := a) (s1 := a + L)
    (G := G) (B := T.startFloor) (Cw := C) (D := D) (u := u) (t := t)
    (P := T.polylogBound) hx hrefj.1 hrefj.2 hrefp.1 hG hC hD1
    (fun s hs => by
      have hrate := geo.rates_positive true j s (hroom s (hstart.trans_le hs.1))
      exact (hslope s hs).trans (by
        change S.constant * Real.exp (P.referenceLog j s) * P.rate j s ≤
          G * Real.exp (P.referenceLog j s) * P.rate j s
        gcongr))
    hxpos
    (fun s hs => geo.rates_positive true j s (hroom s (hstart.trans_le hs.1)))
    (fun s hs => by
      have h1 := geo.second_rate_small true j j s (hroom s (hstart.trans_le hs.1))
      have h2 := herror s hs
      have h3 : 0 ≤ (P.rate j s) ^ 2 := sq_nonneg _
      have h4 : geo.error.value s * (P.rate j s) ^ 2 ≤ (P.rate j s) ^ 2 := by nlinarith
      exact h1.trans h4)
    (fun s hs => hspeed s (hstart.trans_le hs.1)) huI htI hfu hΛu hwin
    (by
      calc 2 * (G * (2 * D) ^ (T.polylogBound + 1)) *
            (2 * C * G * Real.exp T.startFloor * D * Real.exp (-D))
          = (4 * G ^ 2 * C * Real.exp T.startFloor * 2 ^ (T.polylogBound + 1)) *
              (D ^ (T.polylogBound + 2) * Real.exp (-D)) := by ring
        _ ≤ 1 := hsmall)
  refine hmove.trans ?_
  calc G * (Real.exp 1 * D ^ 2) * (2 * (G * (2 * D) ^ (T.polylogBound + 1))) *
        (2 * C * G * Real.exp T.startFloor * D * Real.exp (-D))
      = (4 * G ^ 3 * Real.exp 1 * C * Real.exp T.startFloor * 2 ^ (T.polylogBound + 1)) *
          (D ^ (T.polylogBound + 4) * Real.exp (-D)) := by ring
    _ ≤ δ / 2 := hmoveSmall

end Hilbert16.Blueprint.FamilyCommonSafeColumns

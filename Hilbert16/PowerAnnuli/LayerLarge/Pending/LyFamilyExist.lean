import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.FiniteNet
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualForm
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.LayerLarge.Family
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyCentersExist
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.LayerLarge.Rooms
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MxBOp
/-!
# Finite families of residual layer rooms: `exists_ly_family`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

private theorem polyC_subset_cellCenter_ball {k r : ℕ} (ω : Space k) {δ R : ℝ}
    (hδ : 0 < δ) (hδR : δ ≤ R) :
    Hilbert16.BoxKernels.polyC (r := r) (complexify ω) 0 δ ⊆
      Metric.ball (cellCenter (r := r) ω) R := by
  intro w hw
  have hnorm : ‖w - cellCenter (r := r) ω‖ < δ := by
    apply (pi_norm_lt_iff hδ).2
    intro i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
      · have h := (pi_norm_lt_iff hδ).mp hw.1 j
        simpa [cellCenter, complexify, Hilbert16.BoxKernels.argOrdC] using h
      · have h := (pi_norm_lt_iff hδ).mp hw.2.1 j
        simpa [cellCenter, complexify, Hilbert16.BoxKernels.argProfC] using h
    · have hl : l = 0 := Subsingleton.elim _ _
      subst l
      have hidx : (Fin.natAdd (k + r) (0 : Fin 1) : Fin (k + r + 1)) =
          Fin.last (k + r) := by
        apply Fin.ext
        rfl
      have hcenterLast : cellCenter (r := r) ω (Fin.last (k + r)) = 0 := by
        rw [← hidx]
        simp [cellCenter, complexify]
      simpa [hidx, hcenterLast] using hw.2.2
  rw [Metric.mem_ball, dist_eq_norm]
  exact hnorm.trans_le hδR

/- Proof sketch. Residual constants: `exists_annular_residual F.argumentCountBound
F.profilePowers F.analyticBound (2 * F.room)` gives `ρ₁ ρ₃ Mr Cr` (as in the sketch of
`exists_residual_family`, Additive/Pending/ResidualFamily.lean). Put `m = min ρ₁ ρ₃`,
`Ka = 64 ^ (F.argumentCountBound * Σ_{q ∈ F.profilePowers} |q.1|)` (real `rpow`; `lyKa a ≤ Ka`
because every `(a j, b j) ∈ F.profilePowers` and `r ≤ F.argumentCountBound`, `FitsFrame`),
`ρs = min (m / 8) (1 / 256)`, `Zc = m / 4`, `ρp = min (1 / 128) (min (m / (16 Ka)) (ρ₁ / 4))`,
`ρO = ρ₁ / 4`, `Yc = min (1 / 32) (m / (16 Ka))`, `ρm = m / (16 Ka)`; all `LyConst` inequalities
are then arithmetic. `pS = ρO / 2`. For `N`: the realized ordinary blocks are bounded
(`N.ordinary_bound`); `exists_finite_net` with radius `pS` gives realized centers `ω₀ q`
(each `ω₀ q = N.factor.ordinary p` for a point of `P.region`). At a realized center the
residual data exist exactly as in `exists_residual_family` (`polyC (complexify ω₀) 0 (2 F.room)`
lies in the factor domain by `N.room`, `E.bound ≤ F.analyticBound` and `E.value (center) = 1` by
`N.normalized`); `exists_lyCenters` gives the library rooms. -/
/-- Annulus data fitting a frame have finite families of residual layer rooms
whose constants depend only on the frame. Source: 10-terminal.tex:519-530. -/
theorem exists_ly_family (F : TerminalAnalyticFrame) :
    ∃ (K : LyConst) (pS : ℝ), 0 < pS ∧ pS ≤ K.ρO ∧ 0 < K.Zc ∧ 0 < K.Yc ∧
      ∀ {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
        (N : AnnulusData P ε), N.FitsFrame F → N.clockPower = 1 → N.statePower = 1 →
        0 ≤ ε → Nonempty (LyFamily N K (frameUnit F) pS) := by
  obtain ⟨ρ₁, ρ₃, Mr, Cr, hρ₁, hρ₁room, hρ₃, hMr, hCr, hres⟩ :=
    exists_annular_residual F.argumentCountBound F.profilePowers F.analyticBound
      (2 * F.room) F.analyticBound_positive (mul_pos (by norm_num) F.room_positive)
  let m := min ρ₁ ρ₃
  let Ka := Real.rpow 64
    ((F.argumentCountBound : ℝ) * ∑ q ∈ F.profilePowers, |(q.1 : ℝ)|)
  let ρs := min (m / 8) (1 / 256)
  let Zc := m / 4
  let ρp := min (1 / 128) (min (m / (16 * Ka)) (ρ₁ / 4))
  let ρO := ρ₁ / 4
  let Yc := min (1 / 32) (m / (16 * Ka))
  let ρm := m / (16 * Ka)
  have hm : 0 < m := lt_min hρ₁ hρ₃
  have hsumQ : 0 ≤ ∑ q ∈ F.profilePowers, |(q.1 : ℝ)| :=
    Finset.sum_nonneg fun q hq => abs_nonneg _
  have hKaExponent : 0 ≤ (F.argumentCountBound : ℝ) *
      ∑ q ∈ F.profilePowers, |(q.1 : ℝ)| :=
    mul_nonneg (Nat.cast_nonneg _) hsumQ
  have hKaOne : 1 ≤ Ka := by
    dsimp [Ka]
    exact Real.one_le_rpow (by norm_num) hKaExponent
  have hKaPos : 0 < Ka := lt_of_lt_of_le zero_lt_one hKaOne
  have hZ : Zc + 3 * ρs < m := by
    dsimp [Zc, ρs]
    have hmin := min_le_left (m / 8) (1 / 256 : ℝ)
    nlinarith
  have hρp_pos : 0 < ρp := by
    dsimp [ρp]
    positivity
  have hρp_m : ρp ≤ m / (16 * Ka) := by
    dsimp [ρp]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρp_one : ρp ≤ 1 / 128 := by
    dsimp [ρp]
    exact min_le_left _ _
  have hρp_ρ₁ : ρp ≤ ρ₁ / 4 := by
    dsimp [ρp]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hYc_pos : 0 < Yc := by
    dsimp [Yc]
    positivity
  have hYc_m : Yc ≤ m / (16 * Ka) := by
    dsimp [Yc]
    exact min_le_right _ _
  have hYc_one : Yc ≤ 1 / 32 := by
    dsimp [Yc]
    exact min_le_left _ _
  have hρs_pos : 0 < ρs := by
    dsimp [ρs]
    positivity
  have hρs_one : ρs ≤ 1 / 256 := by
    dsimp [ρs]
    exact min_le_right _ _
  have hρm_pos : 0 < ρm := by
    dsimp [ρm]
    positivity
  have hYsum : Yc + ρp ≤ m / (8 * Ka) := by
    calc
      Yc + ρp ≤ m / (16 * Ka) + m / (16 * Ka) := add_le_add hYc_m hρp_m
      _ = m / (8 * Ka) := by ring
  have hY : (Yc + ρp) * Ka < m / 4 := by
    have hscaled := mul_le_mul_of_nonneg_right hYsum hKaPos.le
    have heq : (m / (8 * Ka)) * Ka = m / 8 := by field_simp
    rw [heq] at hscaled
    have hstrict : m / 8 < m / 4 := by linarith
    exact hscaled.trans_lt hstrict
  have hδ : Yc + ρp < 1 / 16 := by
    have h := add_le_add hYc_one hρp_one
    norm_num at h ⊢
    linarith
  have hp : ρp < 1 / 64 := by
    have := hρp_one
    norm_num at this ⊢
    exact lt_of_le_of_lt this (by norm_num)
  have hm_room : ρm * Ka < m / 8 := by
    dsimp [ρm]
    have heq : (m / (16 * Ka)) * Ka = m / 16 := by field_simp
    rw [heq]
    linarith
  have hs : ρs < 1 / 128 := by
    exact lt_of_le_of_lt hρs_one (by norm_num)
  have hO : ρO + ρp < ρ₁ := by
    dsimp [ρO]
    have h := hρp_ρ₁
    linarith
  have hO2 : 2 * ρO ≤ ρ₁ := by
    dsimp [ρO]
    linarith
  let K : LyConst :=
    { ρ₁ := ρ₁
      ρ₃ := ρ₃
      Mr := Mr
      Cr := Cr
      Ka := Ka
      Zc := Zc
      ρO := ρO
      Yc := Yc
      ρs := ρs
      ρp := ρp
      ρm := ρm
      ρ₁_pos := hρ₁
      ρ₃_pos := hρ₃
      Cr_ge := hCr
      Ka_ge := hKaOne
      Zc_nonneg := by dsimp [Zc]; positivity
      ρO_nonneg := by dsimp [ρO]; positivity
      Yc_nonneg := le_of_lt hYc_pos
      ρs_pos := hρs_pos
      ρp_pos := hρp_pos
      ρm_pos := hρm_pos
      hZ := hZ
      hO := hO
      hY := hY
      hδ := hδ
      hp := hp
      hm := hm_room
      hs := hs
      hO2 := hO2 }
  let pS : ℝ := ρO / 2
  have hpS : 0 < pS := by dsimp [pS, ρO]; positivity
  have hpSO : pS ≤ K.ρO := by
    change ρO / 2 ≤ ρO
    have hρOpos : 0 < ρO := by dsimp [ρO]; positivity
    linarith
  have hZc : 0 < K.Zc := by dsimp [K, Zc]; positivity
  have hYc : 0 < K.Yc := by dsimp [K]; exact hYc_pos
  refine ⟨K, pS, hpS, hpSO, hZc, hYc, ?_⟩
  intro d a A P ε N hfit hclock hstate hε
  rcases hfit with ⟨hprofiles, ⟨hdim, hbound, hroom⟩, hclockFrame, hstateFrame⟩
  have hKaBound : lyKa N.profiles.clockPower ≤ Ka := by
    unfold lyKa
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    let S : ℝ := ∑ q ∈ F.profilePowers, |(q.1 : ℝ)|
    have hSnonneg : 0 ≤ S := by dsimp [S]; exact hsumQ
    have honeTerm : ∀ j : Fin N.profiles.count,
        |(N.profiles.clockPower j : ℝ)| ≤ S := by
      intro j
      have hq : (N.profiles.clockPower j, N.profiles.statePower j) ∈ F.profilePowers :=
        hprofiles.2 j
      dsimp [S]
      exact Finset.single_le_sum (f := fun q : ℚ × ℚ => |(q.1 : ℝ)|)
        (fun q hq => abs_nonneg _) hq
    have hsum : (∑ j : Fin N.profiles.count, |(N.profiles.clockPower j : ℝ)|) ≤
        (F.argumentCountBound : ℝ) * S := by
      have h₁ : (∑ j : Fin N.profiles.count, |(N.profiles.clockPower j : ℝ)|) ≤
          (N.profiles.count : ℝ) * S := by
        calc
          (∑ j : Fin N.profiles.count, |(N.profiles.clockPower j : ℝ)|) ≤
              ∑ _j : Fin N.profiles.count, S := Finset.sum_le_sum fun j hj => honeTerm j
          _ = (N.profiles.count : ℝ) * S := by simp
      have hcount : N.profiles.count ≤ F.argumentCountBound := by omega
      exact h₁.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hSnonneg)
    dsimp [S] at hsum
    exact hsum
  let X : {x : Space (a + 2) // x ∈ P.region} → Space N.factor.ordinaryCount := fun x =>
    N.factor.ordinary (fun j => x.1 (Fin.castAdd 2 j))
  obtain ⟨B, hB⟩ := N.ordinary_bound
  have hbounded : Bornology.IsBounded (X ''
      (Set.univ : Set {x : Space (a + 2) // x ∈ P.region})) := by
    rw [isBounded_iff_subset_closedBall (0 : Space N.factor.ordinaryCount)]
    refine ⟨|B| + 1, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    have hnorm : ‖X x‖ ≤ B := by
      dsimp [X] at *
      exact hB x.1 x.2
    exact hnorm.trans (by linarith [le_abs_self B])
  obtain ⟨n, xs, hxs, hnet⟩ :=
    Hilbert16.BoxKernels.exists_finite_net Set.univ X hbounded (δ := pS) hpS
  let centers : Fin n → Space N.factor.ordinaryCount := fun q => X (xs q)
  have hpolyRadius : 2 * F.room ≤ 2 * N.factor.radius := by nlinarith
  have hresidual : ∀ q : Fin n,
      Nonempty (AnnResidual N (centers q) ρ₁ ρ₃ Mr Cr) := by
    intro q
    let xq : Space (a + 2) := (xs q).1
    have hxq : xq ∈ P.region := (xs q).2
    let param : Space a := fun j => xq (Fin.castAdd 2 j)
    have hcenter : complexify (N.factor.arguments param 0 0) =
        cellCenter (r := N.profiles.count) (centers q) := by
      ext i
      simp [WeakFactor.arguments, cellCenter, centers, X, param, xq, complexify]
    have hzero : complexify (N.factor.arguments param 0 0) ∈ N.factor.field.domain := by
      rw [hcenter]
      apply N.room xq hxq
      apply mem_ball_self
      have := N.factor.radius_positive
      positivity
    have honeReal : N.factor.field.realValue (N.factor.arguments param 0 0) = 1 := by
      simpa [WeakFactor.value] using N.normalized xq hxq
    have hone : N.factor.field.value (Hilbert16.BoxKernels.mkArgC
        (complexify (centers q)) 0 0) = 1 := by
      have hzeroState : complexify (fun _ : Fin 1 => (0 : ℝ)) =
          (0 : ComplexSpace 1) := by
        ext i
        simp [complexify]
      have hzeroComplex : (0 : ComplexSpace 1) =
          (fun _ : Fin 1 => (0 : ℂ)) := by
        ext i
        simp
      have hval : N.factor.field.value (complexify (N.factor.arguments param 0 0)) = 1 := by
        apply Complex.ext
        · change (N.factor.field.value (complexify (N.factor.arguments param 0 0))).re = 1
          exact honeReal
        · exact N.factor.field.real_values _ hzero
      rw [hcenter] at hval
      change N.factor.field.value
        (complexify (Fin.append (Fin.append (centers q) (0 : Space N.profiles.count))
          (fun _ : Fin 1 => (0 : ℝ)))) = 1 at hval
      rw [complexify_append, complexify_append, complexify_zero, hzeroState] at hval
      rw [hzeroComplex] at hval
      simpa [Hilbert16.BoxKernels.mkArgC] using hval
    have hpoly : Hilbert16.BoxKernels.polyC (complexify (centers q)) 0 (2 * F.room) ⊆
        N.factor.field.domain := by
      exact (polyC_subset_cellCenter_ball (centers q)
        (mul_pos (by norm_num) F.room_positive) hpolyRadius).trans
        (N.room xq hxq)
    have hprofilesQ : ∀ j : Fin N.profiles.count,
        (N.profiles.clockPower j, N.profiles.statePower j) ∈ F.profilePowers := hprofiles.2
    exact hres N.factor.ordinaryCount N.profiles.count hdim N.profiles.clockPower
      N.profiles.statePower hprofilesQ N.profiles.nonconstant N.factor.field hbound
      (centers q) hpoly hone
  have W : ∀ q : Fin n,
      LyRoom N.factor.field.value N.profiles.clockPower N.profiles.statePower (centers q) K :=
    fun q =>
      { Rd := Classical.choice (hresidual q)
        Ka_le := by change lyKa N.profiles.clockPower ≤ Ka; exact hKaBound }
  let Cs : ∀ q : Fin n, LyCenters (W q) (frameUnit F) := fun q =>
    Classical.choice (exists_lyCenters (W q) (frameUnit F))
  refine ⟨{ count := n, ω₀ := centers, W := W, Cs := Cs, cover := ?_ }⟩
  intro x hx
  let x' : {x : Space (a + 2) // x ∈ P.region} := ⟨x, hx⟩
  obtain ⟨q, hq⟩ := hnet x' (by simp)
  refine ⟨q, ?_⟩
  simpa [centers, X, pS, dist_eq_norm] using hq

end Hilbert16.PowerAnnuli

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBLibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Pending.AdditiveBExplicitFamily
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.FiniteNet
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.Family
import Hilbert16.PowerAnnuli.Additive.Pending.AddBKernel
import Hilbert16.PowerAnnuli.Additive.Pending.RoomFloor
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualForm
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MxBOp
/-!
# Finite families of residual additive kernels: existence
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB mkArgC polyC)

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

/- Proof sketch. Template: the proof of `exists_ly_family`; its finite net and its residual data at the centers
(`hresidual` there) carry over verbatim.
1. `exists_annular_residual F.argumentCountBound F.profilePowers F.analyticBound (2 * F.room)`
   gives `ρ₁ ρ₃ M C`.
2. `D := frameUnit F`, `ρs := residStateR ρ₁ ρ₃`, `ρp := residProfR ρ₁ ρ₃`,
   `β := ((D : ℝ) + 1) * M / ρs`; `κL` from `additive_b_library_family_explicit`; `budget, thrB`
   from `exists_addB_kernel`; `residual_room_floor (fun R => min (κL R) (budget R)) _
   F.argumentCountBound F.argumentCountBound D F.profilePowers β` gives `c > 0`.
3. `amp := min (1/8) (c * min (min 1 ρp) (min 1 ρs))`,
   `inRad := min (c * min ρ₁ ρs) (ρs / 4)`,
   `pSlack := min (c * min ρ₁ ρs) (ρ₁ / 4)`.
4. For `N`: `exists_finite_net` with radius `pSlack` over the realized ordinary blocks
   (`N.ordinary_bound`) gives realized centers `ω₀ q`; residual data `Rd q` there as in the
   template (`N.room`, `N.normalized`, `FitsFrame`).
5. For `q, σ`: `S := residualSpec (Rd q) hρ₁ hρ₃ N.profiles.nonconstant (sgnB σ) D`. By
   `additiveBRoomData_residualSpec`, `(Rd q).resid_bound` and `|sgnB σ * D| = D`, the room data of
   `S` are the floor's at `κ = sgnB σ`, so `c ≤ κL _` and `c ≤ budget _`. Take `T A P B` from the
   explicit family at `S`, `thr := max 2 (max B.threshold (thrB (additiveBRoomData S))) + 1`, and
   the kernel of `exists_addB_kernel S thr amp inRad pSlack` (`amp ≤ budget · min (min 1 ρp) ρs`,
   `inRad ≤ ρs / 4`, `pSlack < ρ₁`). `B.Compatible C`: `B.threshold ≤ thr`;
   `amp ≤ c · min 1 ρp ≤ B.amplitude`; `inRad, pSlack ≤ c · min ρ₁ ρs ≤ B.inputRadius,
   B.parameterRadius`. The library is the explicit family's last clause. -/
/-- Annulus data fitting a frame have finite families of residual additive
kernels with radii, amplitude, input radius and parameter slack depending only
on the frame. Source: 10-terminal.tex:486-517; 06-additive.tex:11-15,410-430. -/
theorem exists_residual_family (F : TerminalAnalyticFrame) :
    ∃ (ρ₁ ρ₃ M C amp inRad pSlack : ℝ) (hρ₁ : 0 < ρ₁) (hρ₃ : 0 < ρ₃),
      0 < M ∧ 1 ≤ C ∧ 0 < amp ∧ amp ≤ 1 / 8 ∧ 0 < inRad ∧ 0 < pSlack ∧ pSlack ≤ ρ₁ / 2 ∧
      ∀ {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
        (N : AnnulusData P ε), N.FitsFrame F → N.clockPower = 1 → N.statePower = 1 →
        0 ≤ ε → Nonempty (ResidualFamily N ρ₁ ρ₃ M C hρ₁ hρ₃ (frameUnit F) amp inRad pSlack) := by
  obtain ⟨ρ₁, ρ₃, M, C, hρ₁, hρ₁room, hρ₃, hM, hC, hres⟩ :=
    exists_annular_residual F.argumentCountBound F.profilePowers F.analyticBound
      (2 * F.room) F.analyticBound_positive (mul_pos (by norm_num) F.room_positive)
  let D := frameUnit F
  let ρs := residStateR ρ₁ ρ₃
  let ρp := residProfR ρ₁ ρ₃
  let β := ((D : ℝ) + 1) * M / ρs
  obtain ⟨κL, hκLpos, hlib⟩ := additive_b_library_family_explicit
  obtain ⟨budget, thrB, hbudget, hkernel⟩ := exists_addB_kernel
  let g : AdditiveBRoomData → ℝ := fun R => min (κL R) (budget R)
  obtain ⟨c, hc, hfloor⟩ := residual_room_floor g
    (fun R => lt_min (hκLpos R) (hbudget R))
    F.argumentCountBound F.argumentCountBound D F.profilePowers β
  have hρs : 0 < ρs := by
    dsimp [ρs, residStateR]
    positivity
  have hρp : 0 < ρp := by
    dsimp [ρp, residProfR]
    positivity
  let amp := min (1 / 8) (c * min (min 1 ρp) (min 1 ρs))
  let inRad := min (c * min ρ₁ ρs) (ρs / 4)
  let pSlack := min (c * min ρ₁ ρs) (ρ₁ / 4)
  have hamp : 0 < amp := by
    dsimp [amp]
    apply lt_min
    · norm_num
    · apply mul_pos hc
      exact lt_min (lt_min one_pos hρp) (lt_min one_pos hρs)
  have hamp8 : amp ≤ 1 / 8 := by
    dsimp [amp]
    exact min_le_left _ _
  have hampCore : amp ≤ c * min (min 1 ρp) ρs := by
    dsimp [amp]
    calc
      min (1 / 8) (c * min (min 1 ρp) (min 1 ρs)) ≤
          c * min (min 1 ρp) (min 1 ρs) := min_le_right _ _
      _ ≤ c * min (min 1 ρp) ρs := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        exact min_le_min_left _ (min_le_right _ _)
  have hampLibrary : amp ≤ c * min 1 ρp := by
    dsimp [amp]
    calc
      min (1 / 8) (c * min (min 1 ρp) (min 1 ρs)) ≤
          c * min (min 1 ρp) (min 1 ρs) := min_le_right _ _
      _ ≤ c * min 1 ρp := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        exact min_le_left _ _
  have hinRad : 0 < inRad := by
    dsimp [inRad]
    apply lt_min
    · exact mul_pos hc (lt_min hρ₁ hρs)
    · positivity
  have hinRadQuarter : inRad ≤ ρs / 4 := by
    dsimp [inRad]
    exact min_le_right _ _
  have hpSlack : 0 < pSlack := by
    dsimp [pSlack]
    apply lt_min
    · exact mul_pos hc (lt_min hρ₁ hρs)
    · positivity
  have hpSlackQuarter : pSlack ≤ ρ₁ / 4 := by
    dsimp [pSlack]
    exact min_le_right _ _
  have hpSlackHalf : pSlack ≤ ρ₁ / 2 := by
    linarith
  refine ⟨ρ₁, ρ₃, M, C, amp, inRad, pSlack, hρ₁, hρ₃, hM, hC,
    hamp, hamp8, hinRad, hpSlack, hpSlackHalf, ?_⟩
  intro d a A P ε N hfit hclock hstate hε
  rcases hfit with ⟨hprofiles, ⟨hdim, hbound, hroom⟩, -, -⟩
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
    Hilbert16.BoxKernels.exists_finite_net Set.univ X hbounded (δ := pSlack) hpSlack
  let centers : Fin n → Space N.factor.ordinaryCount := fun q => X (xs q)
  have hpolyRadius : 2 * F.room ≤ 2 * N.factor.radius := by
    nlinarith
  have hresidual : ∀ q : Fin n,
      Nonempty (AnnResidual N (centers q) ρ₁ ρ₃ M C) := by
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
  let Rd : ∀ q : Fin n, AnnResidual N (centers q) ρ₁ ρ₃ M C := fun q =>
    Classical.choice (hresidual q)
  let S : ∀ q : Fin n, Bool → AdditiveBSpec := fun q σ =>
    residualSpec (Rd q) hρ₁ hρ₃ N.profiles.nonconstant (sgnB σ) D
  have hroomFloor : ∀ q σ, c ≤ g (additiveBRoomData (S q σ)) := by
    intro q σ
    have hκ : sgnB σ = 1 ∨ sgnB σ = -1 := by
      cases σ <;> simp [sgnB]
    have hfloor' := hfloor N.profiles.count N.factor.ordinaryCount
      (by omega) (by omega) N.profiles.clockPower N.profiles.statePower
      N.profiles.nonconstant hprofiles.2 (sgnB σ) hκ
    have hcharge : |sgnB σ * (D : ℝ)| = (D : ℝ) := by
      cases σ <;> simp [sgnB]
    have hdata : additiveBRoomData (S q σ) =
        ⟨residSlow N.profiles.clockPower N.profiles.statePower N.profiles.nonconstant,
          residCharges (leftSide (sgnB σ) N.profiles.statePower) N.profiles.statePower D,
          residCharges (rightSide (sgnB σ) N.profiles.statePower) N.profiles.statePower D,
          N.profiles.clockPower, N.profiles.clockPower, N.factor.ordinaryCount, β⟩ := by
      dsimp [S]
      rw [additiveBRoomData_residualSpec]
      rw [(Rd q).resid_bound, hcharge]
    rw [hdata]
    exact hfloor'
  have hlibFamily := fun q σ => hlib (S q σ)
  choose T SlowLib CommonLib B hBamp hBinput hBparameter hBcompat using hlibFamily
  let thr : ∀ q : Fin n, Bool → ℝ := fun q σ =>
    max 2 (max (B q σ).threshold (thrB (additiveBRoomData (S q σ)))) + 1
  have hthrLarge : ∀ q σ, 1 < thr q σ := by
    intro q σ
    dsimp [thr]
    have hle : 2 ≤ max 2 (max (B q σ).threshold (thrB (additiveBRoomData (S q σ)))) :=
      le_max_left _ _
    linarith
  have hthrKernel : ∀ q σ,
      max 1 (thrB (additiveBRoomData (S q σ))) < thr q σ := by
    intro q σ
    dsimp [thr]
    calc
      max 1 (thrB (additiveBRoomData (S q σ))) ≤
          max 2 (max (B q σ).threshold (thrB (additiveBRoomData (S q σ)))) := by
        exact max_le_max (by norm_num) (le_max_right _ _)
      _ < max 2 (max (B q σ).threshold (thrB (additiveBRoomData (S q σ)))) + 1 := by
        linarith
  have hbudgetRoom : ∀ q σ, c ≤ budget (additiveBRoomData (S q σ)) := by
    intro q σ
    exact (hroomFloor q σ).trans (min_le_right _ _)
  have hkapRoom : ∀ q σ, c ≤ κL (additiveBRoomData (S q σ)) := by
    intro q σ
    exact (hroomFloor q σ).trans (min_le_left _ _)
  have hampKernel : ∀ q σ,
      amp ≤ budget (additiveBRoomData (S q σ)) *
        min (min 1 (S q σ).profileRadius) (S q σ).stateRadius := by
    intro q σ
    change amp ≤ budget (additiveBRoomData (S q σ)) * min (min 1 ρp) ρs
    calc
      amp ≤ c * min (min 1 ρp) ρs := hampCore
      _ ≤ budget (additiveBRoomData (S q σ)) * min (min 1 ρp) ρs :=
        mul_le_mul_of_nonneg_right (hbudgetRoom q σ) (le_of_lt (lt_min (lt_min one_pos hρp) hρs))
  have hinRadKernel : ∀ q σ, inRad ≤ (S q σ).stateRadius / 4 := by
    intro q σ
    change inRad ≤ ρs / 4
    exact hinRadQuarter
  have hpSlackKernel : ∀ q σ, pSlack < (S q σ).parameterRadius := by
    intro q σ
    change pSlack < ρ₁
    have hquarter := hpSlackQuarter
    linarith
  have hkernelFamily : ∀ q σ,
      ∃ K : ScalarKernel (bDim (S q σ)), ∃ C' : AdditiveBCertificate K (S q σ),
        C'.layout = additiveLayout (S q σ).slow.count (S q σ).left.count
          (S q σ).right.count (S q σ).ordinaryDimension ∧
        C'.threshold = thr q σ ∧ C'.amplitude = amp ∧ C'.inputRadius = inRad ∧
        C'.parameterSlack = pSlack ∧
        K.domain = admitBox (S q σ).slow.count (S q σ).left.count (S q σ).right.count
          (S q σ).ordinaryDimension (thr q σ) amp inRad pSlack 0 (centers q) ∧
        (∀ x ∈ K.domain, ∀ y : ℝ → ℝ,
          y 0 = layState (S q σ).slow.count (S q σ).left.count (S q σ).right.count
            (S q σ).ordinaryDimension x →
          (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (addBFormula (S q σ) x t (y t)) t) →
          (∀ t ∈ Icc (0 : ℝ) 1, |y t - (S q σ).stateCenter| < (S q σ).stateRadius) →
          K.transfer x = y 1) ∧
        (∀ x ∈ K.domain, deriv (fun y => K.transfer (withStateB (S q σ) x y))
          (layState (S q σ).slow.count (S q σ).left.count (S q σ).right.count
            (S q σ).ordinaryDimension x) ≠ 0) ∧ UniformKernelStateRoom K ∧ (PrimitiveCertificate.additiveB _ C').WorkingRoom := by
    intro q σ
    have h := hkernel (S q σ) (thr q σ) amp inRad pSlack
      (hthrKernel q σ) hamp (hampKernel q σ) hinRad
      (hinRadKernel q σ) hpSlack (hpSlackKernel q σ)
    exact h
  choose K cert hLayout hThreshold hAmplitude hInputRadius hParameterSlack hDomain
    hUnique hDeriv hKernelRoom hWorking using hkernelFamily
  have hBThreshold : ∀ q σ, (B q σ).threshold ≤ thr q σ := by
    intro q σ
    dsimp [thr]
    have hle : (B q σ).threshold ≤ max (B q σ).threshold
        (thrB (additiveBRoomData (S q σ))) := le_max_left _ _
    have hle' : max (B q σ).threshold (thrB (additiveBRoomData (S q σ))) ≤
        max 2 (max (B q σ).threshold (thrB (additiveBRoomData (S q σ)))) := le_max_right _ _
    linarith
  have hAmpLibrary : ∀ q σ, amp ≤ (B q σ).amplitude := by
    intro q σ
    have hρs_le_ρ₁ : ρs ≤ ρ₁ := by
      dsimp [ρs, residStateR]
      linarith [min_le_left ρ₁ ρ₃, hρ₁]
    have hmin_ratio : min (1 : ℝ) (ρ₁ / ρs) = 1 :=
      min_eq_left ((one_le_div hρs).mpr hρs_le_ρ₁)
    calc
      amp ≤ c * min 1 ρp := hampLibrary
      _ ≤ κL (additiveBRoomData (S q σ)) * min 1 ρp :=
        mul_le_mul_of_nonneg_right (hkapRoom q σ) (le_of_lt (lt_min one_pos hρp))
      _ ≤ (B q σ).amplitude := by
        have h : κL (additiveBRoomData (S q σ)) * (min 1 (ρ₁ / ρs) * min 1 ρp) ≤
            (B q σ).amplitude := hBamp q σ
        rwa [hmin_ratio, one_mul] at h
  have hInputLibrary : ∀ q σ, inRad ≤ (B q σ).inputRadius := by
    intro q σ
    calc
      inRad ≤ c * min ρ₁ ρs := by
        dsimp [inRad]
        exact min_le_left _ _
      _ ≤ κL (additiveBRoomData (S q σ)) * min ρ₁ ρs :=
        mul_le_mul_of_nonneg_right (hkapRoom q σ)
          (le_of_lt (lt_min hρ₁ hρs))
      _ ≤ (B q σ).inputRadius := by
        simpa [S, residualSpec, ρs, residStateR] using hBinput q σ
  have hParameterLibrary : ∀ q σ, pSlack ≤ (B q σ).parameterRadius := by
    intro q σ
    calc
      pSlack ≤ c * min ρ₁ ρs := by
        dsimp [pSlack]
        exact min_le_left _ _
      _ ≤ κL (additiveBRoomData (S q σ)) * min ρ₁ ρs :=
        mul_le_mul_of_nonneg_right (hkapRoom q σ)
          (le_of_lt (lt_min hρ₁ hρs))
      _ ≤ (B q σ).parameterRadius := by
        simpa [S, residualSpec, ρs, residStateR] using hBparameter q σ
  have hCompatible : ∀ q σ, (B q σ).Compatible (cert q σ) := by
    intro q σ
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hThreshold q σ]
      exact hBThreshold q σ
    · rw [hAmplitude q σ]
      exact hAmpLibrary q σ
    · rw [hInputRadius q σ]
      exact hInputLibrary q σ
    · rw [hParameterSlack q σ]
      exact hParameterLibrary q σ
  have hRetestable : ∀ q σ,
      RetestablePrimitiveLibrary (.additiveB (S q σ) (cert q σ)) := by
    intro q σ
    exact Classical.choice
      (hBcompat q σ (bDim (S q σ)) (K q σ) (cert q σ) (hCompatible q σ))
  refine ⟨{
    count := n
    ω₀ := centers
    Rd := Rd
    thr := thr
    thr_large := hthrLarge
    K := K
    cert := cert
    lib := hRetestable
    dom := ?_
    uniq := ?_
    deriv_ne := ?_
    room := hKernelRoom
    working := hWorking
    cover := ?_ }⟩
  · intro q σ
    simpa [S, residualSpec, residSlow, residCharges] using hDomain q σ
  · intro q σ x hx y hy hODE hstateRoom
    simpa [S, residualSpec, residStateR, residSlow, residCharges] using
      hUnique q σ x hx y hy hODE hstateRoom
  · intro q σ x hx
    simpa [S, residualSpec, residSlow, residCharges] using hDeriv q σ x hx
  · intro x hx
    let x' : {x : Space (a + 2) // x ∈ P.region} := ⟨x, hx⟩
    obtain ⟨q, hq⟩ := hnet x' (by simp)
    refine ⟨q, ?_⟩
    simpa [centers, X, pSlack, dist_eq_norm] using hq

end Hilbert16.PowerAnnuli

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerDomain
import Hilbert16.TerminalAnnuli.MixedField
/-!
# The zero-base one-rate field

For a layer spec whose base field vanishes, the kernel field is the rate
times the bounded layer field on the endpoint layers. Layer profiles with
positive integer weights never leave their amplitude room on the
normalized interval, and the field is real analytic on an open state domain
containing every admitted passage with state in the spec tube.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

/-- Layer profiles at nonnegative rate and time stay in the amplitude room. -/
theorem layerProfiles_norm_le (E : ChargeList) (q t : ℝ) (e : Space E.count)
    (hq : 0 ≤ q) (ht : 0 ≤ t) : ‖layerProfiles E q t e‖ ≤ ‖e‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  have hw : (0 : ℝ) ≤ (E.weight j : ℝ) := Nat.cast_nonneg _
  have hexp : Real.exp (-(E.weight j : ℝ) * q * t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ (E.weight j : ℝ) * q * t := mul_nonneg (mul_nonneg hw hq) ht
    linarith [show -(E.weight j : ℝ) * q * t = -((E.weight j : ℝ) * q * t) by ring]
  calc ‖layerProfiles E q t e j‖ = ‖e j‖ * Real.exp (-(E.weight j : ℝ) * q * t) := by
        simp only [layerProfiles, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ ‖e j‖ * 1 := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ = ‖e j‖ := mul_one _
    _ ≤ ‖e‖ := norm_le_pi_norm _ _

theorem layerProfiles_coord_analytic (E : ChargeList) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {q t e : X → ℝ} {w : X} (j : Fin E.count)
    (hq : AnalyticAt ℝ q w) (ht : AnalyticAt ℝ t w) (he : AnalyticAt ℝ e w) :
    AnalyticAt ℝ (fun v => e v * Real.exp (-(E.weight j : ℝ) * q v * t v)) w :=
  he.mul (AnalyticAt.rexp' ((analyticAt_const.mul hq).mul ht))

section LayerStateDomain

variable (S : LayerSpec) (thr amp inRad pSlack : ℝ)

/-- Argument space of the layer kernel. -/
abbrev LayerPoint (S : LayerSpec) := Space (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))

/-- The admitted domain of a layer room. -/
def layerAdmitted : Set (LayerPoint S) :=
  layerDomain S.left.count S.right.count S.ordinaryDimension thr amp inRad pSlack
    S.base.stateCenter S.base.parameterCenter

/-- The field arguments at a point, time and state. -/
def layerArgs (x : LayerPoint S) (t z : ℝ) :
    Space (1 + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t)
    (layerProfiles S.left (layerRate _ _ _ x) t (layerLeft _ _ _ x)))
    (layerProfiles S.right (layerRate _ _ _ x) (1 - t) (layerRight _ _ _ x)))
    (fun _ : Fin 1 => z)) (layerParam _ _ _ x)

/-- The kernel field: zero base plus the rate times the layer field. -/
def layerField (x : LayerPoint S) (t z : ℝ) : ℝ :=
  S.base.field.realValue (Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => z))
    (layerParam _ _ _ x)) + layerRate _ _ _ x * S.field.realValue (layerArgs S x t z)

/-- The state domain: admitted points, time near the normalized interval,
state in the spec tube, and profiles in their room. -/
def layerStateDomain : Set (LayerPoint S × ℝ × ℝ) :=
  {w | w.1 ∈ layerAdmitted S thr amp inRad pSlack ∧
    w.2.1 ∈ Ioo (-S.base.stateSlack) (1 + S.base.stateSlack) ∧
    |w.2.2 - S.base.stateCenter| < S.base.stateBound ∧
    ‖layerProfiles S.left (layerRate _ _ _ w.1) w.2.1 (layerLeft _ _ _ w.1)‖ < S.profileRadius ∧
    ‖layerProfiles S.right (layerRate _ _ _ w.1) (1 - w.2.1) (layerRight _ _ _ w.1)‖ <
      S.profileRadius}

theorem layerProfiles_cont (E : ChargeList) {X : Type*} [TopologicalSpace X]
    {q t : X → ℝ} {e : X → Space E.count} (hq : Continuous q) (ht : Continuous t)
    (he : Continuous e) : Continuous fun v => layerProfiles E (q v) (t v) (e v) := by
  refine continuous_pi fun j => ?_
  simp only [layerProfiles]
  exact ((continuous_apply j).comp he).mul
    (Real.continuous_exp.comp ((continuous_const.mul hq).mul ht))

theorem layerStateDomain_open :
    IsOpen (layerStateDomain S thr amp inRad pSlack) := by
  have hq : Continuous fun w : LayerPoint S × ℝ × ℝ => layerRate _ _ _ w.1 :=
    (layerRate_cont _ _ _).comp continuous_fst
  have ht : Continuous fun w : LayerPoint S × ℝ × ℝ => w.2.1 := continuous_fst.comp continuous_snd
  refine IsOpen.inter ((layerDomain_open _ _ _ _ _ _ _ _ _).preimage continuous_fst)
    (IsOpen.inter (isOpen_Ioo.preimage ht) (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)))
  · exact isOpen_lt (((continuous_snd.comp continuous_snd).sub continuous_const).abs)
      continuous_const
  · exact isOpen_lt (layerProfiles_cont _ hq ht
      ((layerLeft_cont _ _ _).comp continuous_fst)).norm continuous_const
  · exact isOpen_lt (layerProfiles_cont _ hq (continuous_const.sub ht)
      ((layerRight_cont _ _ _).comp continuous_fst)).norm continuous_const

/-- Admitted points with time in the normalized interval and state in the
tube lie in the state domain. -/
theorem layerStateDomain_mem (hthr : 0 ≤ thr) (hampS : amp < S.profileRadius)
    (x : LayerPoint S) (hx : x ∈ layerAdmitted S thr amp inRad pSlack)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ) (hz : |z - S.base.stateCenter| < S.base.stateBound) :
    (x, t, z) ∈ layerStateDomain S thr amp inRad pSlack := by
  have hq0 : 0 ≤ layerRate _ _ _ x := le_trans hthr hx.1.le
  have hs := S.base.stateSlack_positive
  refine ⟨hx, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hz, ?_, ?_⟩
  · exact lt_of_le_of_lt (layerProfiles_norm_le _ _ _ _ hq0 ht.1) (hx.2.1.trans hampS)
  · exact lt_of_le_of_lt (layerProfiles_norm_le _ _ _ _ hq0 (by linarith [ht.2]))
      (hx.2.2.1.trans hampS)

theorem time_near_interval {t s : ℝ} (hs : 0 < s) (ht : t ∈ Ioo (-s) (1 + s)) :
    ∃ r ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) - (r : ℂ)‖ < s := by
  refine ⟨max 0 (min t 1), ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, ?_⟩
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt t 0 with h0 | h0
  · rw [max_eq_left (le_trans (min_le_left _ _) h0), sub_zero, abs_of_nonpos h0]
    linarith [ht.1]
  · rcases le_or_gt t 1 with h1 | h1
    · rw [min_eq_left h1, max_eq_right h0.le, sub_self, abs_zero]; exact hs
    · rw [min_eq_right h1.le, max_eq_right zero_le_one, abs_of_pos (by linarith)]
      linarith [ht.2]

/-- Field arguments of admitted points lie in the analytic room. -/
theorem layerArgs_mem (hpSlackS : pSlack < S.base.parameterRadius)
    (w : LayerPoint S × ℝ × ℝ) (hw : w ∈ layerStateDomain S thr amp inRad pSlack) :
    complexify (layerArgs S w.1 w.2.1 w.2.2) ∈ S.field.domain := by
  obtain ⟨⟨_, _, _, _, hη⟩, ht, hz, hL, hR⟩ := hw
  have nL : ‖complexify (layerProfiles S.left (layerRate _ _ _ w.1) w.2.1 (layerLeft _ _ _ w.1))‖
      < S.profileRadius := by rw [norm_complexify]; exact hL
  have nR : ‖complexify (layerProfiles S.right (layerRate _ _ _ w.1) (1 - w.2.1)
      (layerRight _ _ _ w.1))‖ < S.profileRadius := by rw [norm_complexify]; exact hR
  have nz : ‖((w.2.2 : ℝ) : ℂ) - (S.base.stateCenter : ℂ)‖ < S.base.stateBound := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hz
  have nP : ‖complexify (layerParam _ _ _ w.1) - complexify S.base.parameterCenter‖ <
      S.base.parameterRadius := by
    have heq : complexify (layerParam _ _ _ w.1) - complexify S.base.parameterCenter =
        complexify (layerParam _ _ _ w.1 - S.base.parameterCenter) := by
      funext j; simp [complexify, Complex.ofReal_sub]
    rw [heq, norm_complexify]; exact hη.trans hpSlackS
  have base := S.larger_room ((w.2.1 : ℝ) : ℂ)
    ((w.2.2 : ℝ) : ℂ) _ _ _ (time_near_interval S.base.stateSlack_positive ht) nL nR nz nP
  have h1 : complexify (fun _ : Fin 1 => w.2.1) = (fun _ : Fin 1 => ((w.2.1 : ℝ) : ℂ)) := rfl
  have h2 : complexify (fun _ : Fin 1 => w.2.2) = (fun _ : Fin 1 => ((w.2.2 : ℝ) : ℂ)) := rfl
  unfold layerArgs
  simpa only [complexify_append, h1, h2] using base

/-- Base field arguments of the state domain lie in the base room. -/
theorem layerBaseArgs_mem (hpSlackS : pSlack < S.base.parameterRadius)
    (w : LayerPoint S × ℝ × ℝ) (hw : w ∈ layerStateDomain S thr amp inRad pSlack) :
    complexify (Fin.append (Fin.append (fun _ : Fin 1 => w.2.1) (fun _ : Fin 1 => w.2.2))
      (layerParam _ _ _ w.1)) ∈ S.base.field.domain := by
  obtain ⟨⟨_, _, _, _, hη⟩, ht, hz, _, _⟩ := hw
  have nz : ‖((w.2.2 : ℝ) : ℂ) - (S.base.stateCenter : ℂ)‖ < S.base.stateBound := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hz
  have nP : ‖complexify (layerParam _ _ _ w.1) - complexify S.base.parameterCenter‖ <
      S.base.parameterRadius := by
    have heq : complexify (layerParam _ _ _ w.1) - complexify S.base.parameterCenter =
        complexify (layerParam _ _ _ w.1 - S.base.parameterCenter) := by
      funext j; simp [complexify, Complex.ofReal_sub]
    rw [heq, norm_complexify]; exact hη.trans hpSlackS
  have base := S.base.field_room ((w.2.1 : ℝ) : ℂ) ((w.2.2 : ℝ) : ℂ) _
    (time_near_interval S.base.stateSlack_positive ht) nz nP
  have h1 : complexify (fun _ : Fin 1 => w.2.1) = (fun _ : Fin 1 => ((w.2.1 : ℝ) : ℂ)) := rfl
  have h2 : complexify (fun _ : Fin 1 => w.2.2) = (fun _ : Fin 1 => ((w.2.2 : ℝ) : ℂ)) := rfl
  simpa only [complexify_append, h1, h2] using base

/-- The layer field is analytic on the state domain. -/
theorem layerField_analytic (hpSlackS : pSlack < S.base.parameterRadius) :
    AnalyticOnNhd ℝ (fun w : LayerPoint S × ℝ × ℝ => layerField S w.1 w.2.1 w.2.2)
      (layerStateDomain S thr amp inRad pSlack) := by
  intro w hw
  have hq : AnalyticAt ℝ (fun w : LayerPoint S × ℝ × ℝ => layerRate _ _ _ w.1) w :=
    (layerRate_analytic _ _ _ _ (mem_univ _)).comp analyticAt_fst
  have ht : AnalyticAt ℝ (fun w : LayerPoint S × ℝ × ℝ => w.2.1) w :=
    analyticAt_fst.comp analyticAt_snd
  have hz : AnalyticAt ℝ (fun w : LayerPoint S × ℝ × ℝ => w.2.2) w :=
    analyticAt_snd.comp analyticAt_snd
  have hbaseArgs : AnalyticAt ℝ (fun w : LayerPoint S × ℝ × ℝ =>
      Fin.append (Fin.append (fun _ : Fin 1 => w.2.1) (fun _ : Fin 1 => w.2.2))
        (layerParam _ _ _ w.1)) w := by
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simpa only [Fin.append_left] using ht
      · simpa only [Fin.append_left, Fin.append_right] using hz
    · simp only [Fin.append_right]
      exact (layerParam_coord_analytic _ _ _ k _ (mem_univ _)).comp analyticAt_fst
  have hargs : AnalyticAt ℝ (fun w : LayerPoint S × ℝ × ℝ => layerArgs S w.1 w.2.1 w.2.2) w := by
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
          · simpa only [layerArgs, Fin.append_left] using ht
          · simp only [layerArgs, Fin.append_left, Fin.append_right, layerProfiles]
            exact layerProfiles_coord_analytic S.left k hq ht
              ((layerLeft_coord_analytic _ _ _ k _ (mem_univ _)).comp analyticAt_fst)
        · simp only [layerArgs, Fin.append_left, Fin.append_right, layerProfiles]
          exact layerProfiles_coord_analytic S.right k hq (analyticAt_const.sub ht)
            ((layerRight_coord_analytic _ _ _ k _ (mem_univ _)).comp analyticAt_fst)
      · simpa only [layerArgs, Fin.append_left, Fin.append_right] using hz
    · simp only [layerArgs, Fin.append_right]
      exact (layerParam_coord_analytic _ _ _ k _ (mem_univ _)).comp analyticAt_fst
  have hG := bounded_field_real_analytic S.field _ (layerArgs_mem S thr amp inRad pSlack
    hpSlackS w hw)
  have hB := bounded_field_real_analytic S.base.field _ (layerBaseArgs_mem S thr amp inRad pSlack
    hpSlackS w hw)
  exact (AnalyticAt.comp (g := S.base.field.realValue) (f := fun w : LayerPoint S × ℝ × ℝ =>
      Fin.append (Fin.append (fun _ : Fin 1 => w.2.1) (fun _ : Fin 1 => w.2.2))
        (layerParam _ _ _ w.1)) hB hbaseArgs).add
    (hq.mul (AnalyticAt.comp (g := S.field.realValue)
      (f := fun w : LayerPoint S × ℝ × ℝ => layerArgs S w.1 w.2.1 w.2.2) hG hargs))

end LayerStateDomain

#print axioms layerProfiles_norm_le
#print axioms layerStateDomain_open
#print axioms layerArgs_mem
#print axioms layerField_analytic

end Hilbert16.TerminalAnnuli

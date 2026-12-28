import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerSchwarz
import Hilbert16.TerminalAnnuli.LayerSolution
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedVariation
/-!
# Bounds for one-rate passages with a small base flow

For admitted arguments of a one-rate spec, the base field is bounded by its
analytic bound and Lipschitz in the state, and the full field (base plus rate
times layer field) is dominated by the base bound plus the rate times the
decaying layers. The total state variation over the normalized interval is
therefore at most the base bound plus the zero-base layer variation bound.
Source: 07-regular.tex:24-40; 10-terminal.tex:159-178.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable (S : LayerSpec) (thr amp inRad pSlack : ℝ)

/-- The base field is Lipschitz in the state on a closed sub-interval of the
state disk. -/
theorem baseField_state_lipschitz (t : ℝ)
    (ht : t ∈ Ioo (-S.base.stateSlack) (1 + S.base.stateSlack))
    (η : Space S.ordinaryDimension)
    (hη : ‖η - S.base.parameterCenter‖ < S.base.parameterRadius)
    (R' : ℝ) (hR' : R' < S.base.stateBound) (z₁ z₂ : ℝ)
    (h₁ : |z₁ - S.base.stateCenter| ≤ R') (h₂ : |z₂ - S.base.stateCenter| ≤ R') :
    |S.base.field.realValue (Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => z₁)) η) -
      S.base.field.realValue (Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => z₂)) η)|
      ≤ (2 * S.base.field.bound / (S.base.stateBound - R')) * |z₁ - z₂| := by
  set δ : ℝ := S.base.stateBound - R' with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hB : 0 ≤ S.base.field.bound := S.base.field.bound_positive.le
  have htC := time_near_interval S.base.stateSlack_positive ht
  set ψ : ℂ → ℂ := fun w => S.base.field.value (Fin.append (Fin.append
    (fun _ : Fin 1 => ((t : ℝ) : ℂ)) (fun _ : Fin 1 => w)) (complexify η)) with hψ
  have hηc : ‖complexify η - complexify S.base.parameterCenter‖ < S.base.parameterRadius := by
    have heq : complexify η - complexify S.base.parameterCenter =
        complexify (η - S.base.parameterCenter) := by
      funext j; simp [complexify, Complex.ofReal_sub]
    rw [heq, norm_complexify]; exact hη
  have hroom : ∀ w ∈ ball ((S.base.stateCenter : ℝ) : ℂ) S.base.stateBound,
      Fin.append (Fin.append (fun _ : Fin 1 => ((t : ℝ) : ℂ)) (fun _ : Fin 1 => w))
        (complexify η) ∈ S.base.field.domain := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    exact S.base.field_room _ _ _ htC hw hηc
  have hARGS : ∀ w : ℂ, AnalyticAt ℂ (fun w : ℂ => Fin.append (Fin.append
      (fun _ : Fin 1 => ((t : ℝ) : ℂ)) (fun _ : Fin 1 => w)) (complexify η)) w := by
    intro w
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp only [Fin.append_left]; exact analyticAt_const
      · simp only [Fin.append_left, Fin.append_right]; exact analyticAt_id
    · simp only [Fin.append_right]; exact analyticAt_const
  have hbounded : ∀ w ∈ ball ((S.base.stateCenter : ℝ) : ℂ) S.base.stateBound,
      ‖ψ w‖ ≤ S.base.field.bound := fun w hw => S.base.field.bounded _ (hroom w hw)
  have hsub : ball ((z₁ : ℝ) : ℂ) δ ⊆ ball ((S.base.stateCenter : ℝ) : ℂ) S.base.stateBound := by
    intro w hw
    rw [mem_ball] at hw ⊢
    have hc : dist ((z₁ : ℝ) : ℂ) ((S.base.stateCenter : ℝ) : ℂ) ≤ R' := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact h₁
    calc dist w ((S.base.stateCenter : ℝ) : ℂ)
        ≤ dist w ((z₁ : ℝ) : ℂ) + dist ((z₁ : ℝ) : ℂ) ((S.base.stateCenter : ℝ) : ℂ) :=
          dist_triangle _ _ _
      _ < δ + R' := add_lt_add_of_lt_of_le hw hc
      _ = S.base.stateBound := by rw [hδ]; ring
  have hz₁mem := hsub (mem_ball_self hδpos)
  have hz₂mem : ((z₂ : ℝ) : ℂ) ∈ ball ((S.base.stateCenter : ℝ) : ℂ) S.base.stateBound := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hreal : ∀ z : ℝ, S.base.field.realValue (Fin.append (Fin.append (fun _ : Fin 1 => t)
      (fun _ : Fin 1 => z)) η) = (ψ (z : ℂ)).re := by
    intro z
    show (S.base.field.value (complexify _)).re = _
    rw [complexify_append, complexify_append]
    rfl
  rw [hreal, hreal, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hdist : ‖ψ ((z₁ : ℝ) : ℂ) - ψ ((z₂ : ℝ) : ℂ)‖ =
      dist (ψ ((z₂ : ℝ) : ℂ)) (ψ ((z₁ : ℝ) : ℂ)) := by
    rw [dist_eq_norm, ← norm_neg, neg_sub]
  have hzdist : dist ((z₂ : ℝ) : ℂ) ((z₁ : ℝ) : ℂ) = |z₁ - z₂| := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  rw [hdist]
  by_cases hnear : |z₁ - z₂| < δ
  · have hdiff : DifferentiableOn ℂ ψ (ball ((z₁ : ℝ) : ℂ) δ) := fun w hw =>
      (AnalyticAt.comp (g := S.base.field.value) (f := fun w : ℂ => Fin.append (Fin.append
        (fun _ : Fin 1 => ((t : ℝ) : ℂ)) (fun _ : Fin 1 => w)) (complexify η))
        (S.base.field.analytic _ (hroom w (hsub hw))) (hARGS w)).differentiableAt.differentiableWithinAt
    have hmaps : MapsTo ψ (ball ((z₁ : ℝ) : ℂ) δ)
        (closedBall (ψ ((z₁ : ℝ) : ℂ)) (2 * S.base.field.bound)) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      calc ‖ψ w - ψ ((z₁ : ℝ) : ℂ)‖ ≤ ‖ψ w‖ + ‖ψ ((z₁ : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ S.base.field.bound + S.base.field.bound :=
            add_le_add (hbounded w (hsub hw)) (hbounded _ hz₁mem)
        _ = 2 * S.base.field.bound := by ring
    have hz₂ball : ((z₂ : ℝ) : ℂ) ∈ ball ((z₁ : ℝ) : ℂ) δ := by
      rw [mem_ball, hzdist]; exact hnear
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps hz₂ball
    rwa [hzdist] at h
  · rw [not_lt] at hnear
    have h2B : dist (ψ ((z₂ : ℝ) : ℂ)) (ψ ((z₁ : ℝ) : ℂ)) ≤ 2 * S.base.field.bound := by
      rw [dist_eq_norm]
      calc ‖ψ ((z₂ : ℝ) : ℂ) - ψ ((z₁ : ℝ) : ℂ)‖ ≤
            ‖ψ ((z₂ : ℝ) : ℂ)‖ + ‖ψ ((z₁ : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ S.base.field.bound + S.base.field.bound :=
            add_le_add (hbounded _ hz₂mem) (hbounded _ hz₁mem)
        _ = 2 * S.base.field.bound := by ring
    refine h2B.trans ?_
    have h1 : 1 ≤ |z₁ - z₂| / δ := by rw [le_div_iff₀ hδpos]; linarith
    calc 2 * S.base.field.bound = 2 * S.base.field.bound * 1 := by ring
      _ ≤ 2 * S.base.field.bound * (|z₁ - z₂| / δ) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 2 * S.base.field.bound / δ * |z₁ - z₂| := by ring

/-- The base term of the field is bounded by the base bound. -/
theorem baseTerm_abs_le (hpS : pSlack < S.base.parameterRadius) (hthr : 0 ≤ thr)
    (hampS : amp < S.profileRadius) (x : LayerPoint S)
    (hx : x ∈ layerAdmitted S thr amp inRad pSlack) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ)
    (hz : |z - S.base.stateCenter| < S.base.stateBound) :
    |S.base.field.realValue (Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => z))
      (layerParam _ _ _ x))| ≤ S.base.field.bound := by
  have hmem := layerBaseArgs_mem S thr amp inRad pSlack hpS _
    (layerStateDomain_mem S thr amp inRad pSlack hthr hampS x hx t ht z hz)
  exact (Complex.abs_re_le_norm _).trans (S.base.field.bounded _ hmem)

/-- The field is bounded by the base bound plus the rate times the field bound. -/
theorem layerField_abs_le_bound_base
    (hthr : 0 ≤ thr) (hampS : amp < S.profileRadius) (hpS : pSlack < S.base.parameterRadius)
    (x : LayerPoint S) (hx : x ∈ layerAdmitted S thr amp inRad pSlack)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ)
    (hz : |z - S.base.stateCenter| < S.base.stateBound) :
    |layerField S x t z| ≤ S.base.field.bound + layerRate _ _ _ x * S.field.bound := by
  have hq0 : 0 ≤ layerRate _ _ _ x := le_trans hthr hx.1.le
  have hmem := layerArgs_mem S thr amp inRad pSlack hpS _
    (layerStateDomain_mem S thr amp inRad pSlack hthr hampS x hx t ht z hz)
  have h1 := baseTerm_abs_le S thr amp inRad pSlack hpS hthr hampS x hx t ht z hz
  unfold layerField
  calc |S.base.field.realValue _ + layerRate _ _ _ x * S.field.realValue (layerArgs S x t z)|
      ≤ |S.base.field.realValue _| + |layerRate _ _ _ x * S.field.realValue (layerArgs S x t z)| :=
        abs_add_le _ _
    _ ≤ S.base.field.bound + layerRate _ _ _ x * S.field.bound := by
      rw [abs_mul, abs_of_nonneg hq0]
      exact add_le_add h1 (mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans (S.field.bounded _ hmem)) hq0)

/-- Pointwise bound by the base bound plus the decaying layers. -/
theorem layerField_abs_le_fast_base
    (hthr : 0 ≤ thr) (hamp2 : amp < S.profileRadius / 2) (hpS : pSlack < S.base.parameterRadius)
    (x : LayerPoint S) (hx : x ∈ layerAdmitted S thr amp inRad pSlack)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ)
    (hz : |z - S.base.stateCenter| < S.base.stateBound) :
    |layerField S x t z| ≤ S.base.field.bound + (2 * S.field.bound / S.profileRadius) *
      (layerRate _ _ _ x * (fastSum (chargeRates S.left) 0 (layerRate _ _ _ x)
          (layerLeft _ _ _ x) t +
        fastSum (chargeRates S.right) 0 (layerRate _ _ _ x) (layerRight _ _ _ x) (1 - t))) := by
  have hq0 : 0 ≤ layerRate _ _ _ x := le_trans hthr hx.1.le
  have hampS : amp < S.profileRadius := by linarith [S.profileRadius_positive]
  obtain ⟨hPL, hPR⟩ := layerProfiles_admitted S thr amp inRad pSlack hthr x hx t ht
  have hs := S.base.stateSlack_positive
  have hsch := layerSchwarz_bound S t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ _ z _
    (lt_of_le_of_lt hPL hamp2) (lt_of_le_of_lt hPR hamp2) hz (hx.2.2.2.2.trans hpS)
  have hmax := max_le_add_of_nonneg
    (norm_nonneg (layerProfiles S.left (layerRate _ _ _ x) t (layerLeft _ _ _ x)))
    (norm_nonneg (layerProfiles S.right (layerRate _ _ _ x) (1 - t) (layerRight _ _ _ x)))
  have hK : 0 ≤ 2 * S.field.bound / S.profileRadius :=
    div_nonneg (by linarith [S.field.bound_positive]) S.profileRadius_positive.le
  have h1 := hsch.trans (mul_le_mul_of_nonneg_left (hmax.trans
    (add_le_add (layerProfiles_fastSum _ _ _ _) (layerProfiles_fastSum _ _ _ _))) hK)
  have hbase := baseTerm_abs_le S thr amp inRad pSlack hpS hthr hampS x hx t ht z hz
  unfold layerField
  calc |S.base.field.realValue _ + layerRate _ _ _ x * S.field.realValue (layerArgs S x t z)|
      ≤ |S.base.field.realValue _| + |layerRate _ _ _ x * S.field.realValue (layerArgs S x t z)| :=
        abs_add_le _ _
    _ ≤ S.base.field.bound + layerRate _ _ _ x * ((2 * S.field.bound / S.profileRadius) *
        (fastSum (chargeRates S.left) 0 (layerRate _ _ _ x) (layerLeft _ _ _ x) t +
          fastSum (chargeRates S.right) 0 (layerRate _ _ _ x) (layerRight _ _ _ x) (1 - t))) := by
      rw [abs_mul, abs_of_nonneg hq0]
      refine add_le_add hbase (mul_le_mul_of_nonneg_left ?_ hq0)
      exact h1
    _ = _ := by ring

/-- Uniform variation bound of solutions dominated by the field with a base. -/
theorem layer_solution_variation_base
    (hthr : 0 ≤ thr) (hamp2 : amp < S.profileRadius / 2) (hpS : pSlack < S.base.parameterRadius)
    (x : LayerPoint S) (hx : x ∈ layerAdmitted S thr amp inRad pSlack)
    (b : ℝ) (hb1 : b ≤ 1) (y y' : ℝ → ℝ) (hy : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Icc (0 : ℝ) b, ∃ w, |w - S.base.stateCenter| < S.base.stateBound ∧
      |y' t| ≤ |layerField S x t w|) :
    ∀ t ∈ Icc (0 : ℝ) b, |y t - y 0| ≤ S.base.field.bound +
      (2 * S.field.bound / S.profileRadius) *
        ((S.left.count + S.right.count) * (2 * amp / 1)) := by
  have hq0 : 0 ≤ layerRate _ _ _ x := le_trans hthr hx.1.le
  have hK : 0 ≤ 2 * S.field.bound / S.profileRadius :=
    div_nonneg (by linarith [S.field.bound_positive]) S.profileRadius_positive.le
  have hBb := S.base.field.bound_positive
  set q := layerRate _ _ _ x
  set e := layerLeft _ _ _ x
  set d := layerRight _ _ _ x
  have hposL : ∀ j ∈ (chargeRates S.left).fast, 0 < (chargeRates S.left).rate 0 j :=
    fun j _ => lt_of_lt_of_le one_pos (chargeRates_rate_ge _ _ _)
  have hposR : ∀ j ∈ (chargeRates S.right).fast, 0 < (chargeRates S.right).rate 0 j :=
    fun j _ => lt_of_lt_of_le one_pos (chargeRates_rate_ge _ _ _)
  set Ψ : ℝ → ℝ := fun t => S.base.field.bound * t + (2 * S.field.bound / S.profileRadius) *
    (fastPsiLeft (chargeRates S.left) 0 q e t + fastPsiRight (chargeRates S.right) 0 q d t) with hΨ
  have hΨd : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt Ψ (S.base.field.bound +
      (2 * S.field.bound / S.profileRadius) *
      (q * fastSum (chargeRates S.left) 0 q e t +
        q * fastSum (chargeRates S.right) 0 q d (1 - t))) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => S.base.field.bound * t) S.base.field.bound t := by
      simpa using (hasDerivAt_id t).const_mul S.base.field.bound
    exact h1.add (((fastPsiLeft_hasDerivAt _ 0 q e (fun j hj => (hposL j hj).ne') t).add
      (fastPsiRight_hasDerivAt _ 0 q d (fun j hj => (hposR j hj).ne') t)).const_mul _)
  have hmain := displacement_le_of_deriv_le b y y' Ψ _ hy hΨd (fun t ht => by
    obtain ⟨w, hw, hle⟩ := hy' t ht
    have := layerField_abs_le_fast_base S thr amp inRad pSlack hthr hamp2 hpS x hx t
      ⟨ht.1, ht.2.trans hb1⟩ w hw
    rw [← mul_add]
    exact hle.trans this)
  intro t ht
  refine (hmain t ht).trans ?_
  have hl := fastPsiLeft_le _ 0 q e hq0 hposL t ht.1
  have hr := fastPsiRight_le _ 0 q d hq0 hposR t (ht.2.trans hb1)
  have hr0 := fastPsiRight_nonneg _ 0 q d hposR 0
  have hrL : ∀ j ∈ (chargeRates S.left).fast, (1 : ℝ) / 2 < (chargeRates S.left).rate 0 j :=
    fun j _ => lt_of_lt_of_le (by norm_num) (chargeRates_rate_ge _ _ _)
  have hrR : ∀ j ∈ (chargeRates S.right).fast, (1 : ℝ) / 2 < (chargeRates S.right).rate 0 j :=
    fun j _ => lt_of_lt_of_le (by norm_num) (chargeRates_rate_ge _ _ _)
  have hbl := fast_layer_bound _ 0 amp 1 e one_pos hrL hx.2.1
  have hbr := fast_layer_bound _ 0 amp 1 d one_pos hrR hx.2.2.1
  have hcL : ((chargeRates S.left).fast.card : ℝ) = S.left.count := by
    simp [chargeRates]
  have hcR : ((chargeRates S.right).fast.card : ℝ) = S.right.count := by
    simp [chargeRates]
  rw [hcL] at hbl
  rw [hcR] at hbr
  have h0 := fastPsiLeft_zero (chargeRates S.left) 0 q e
  show Ψ t - Ψ 0 ≤ _
  simp only [hΨ]
  set A1 := fastPsiLeft (chargeRates S.left) 0 q e t
  set A0 := fastPsiLeft (chargeRates S.left) 0 q e 0
  set B1 := fastPsiRight (chargeRates S.right) 0 q d t
  set B0 := fastPsiRight (chargeRates S.right) 0 q d 0
  set SL := ∑ j ∈ (chargeRates S.left).fast, |e j| / (chargeRates S.left).rate 0 j
  set SR := ∑ j ∈ (chargeRates S.right).fast, |d j| / (chargeRates S.right).rate 0 j
  have hAB : A1 + B1 - (A0 + B0) ≤ SL + SR := by linarith
  have hSS : SL + SR ≤ (S.left.count : ℝ) * (2 * amp / 1) + (S.right.count : ℝ) * (2 * amp / 1) :=
    add_le_add hbl hbr
  have hbt : S.base.field.bound * t ≤ S.base.field.bound :=
    by nlinarith [ht.1, ht.2.trans hb1]
  have hmul : (2 * S.field.bound / S.profileRadius) * (A1 + B1 - (A0 + B0)) ≤
      (2 * S.field.bound / S.profileRadius) *
        ((S.left.count + S.right.count) * (2 * amp / 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  nlinarith

/-- The full field with base is Lipschitz in the state on a closed sub-interval
of the state disk. -/
theorem layerField_lipschitz_base (hthr : 0 ≤ thr) (hampS : amp < S.profileRadius)
    (hpS : pSlack < S.base.parameterRadius) (x : LayerPoint S)
    (hx : x ∈ layerAdmitted S thr amp inRad pSlack) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (R' : ℝ) (hR' : R' < S.base.stateBound) (z₁ z₂ : ℝ)
    (h₁ : |z₁ - S.base.stateCenter| ≤ R') (h₂ : |z₂ - S.base.stateCenter| ≤ R') :
    |layerField S x t z₁ - layerField S x t z₂| ≤
      (layerRate _ _ _ x * (2 * S.field.bound / (S.base.stateBound - R')) +
        2 * S.base.field.bound / (S.base.stateBound - R')) * |z₁ - z₂| := by
  have hq0 : 0 ≤ layerRate _ _ _ x := le_trans hthr hx.1.le
  have hs := S.base.stateSlack_positive
  have ht' : t ∈ Ioo (-S.base.stateSlack) (1 + S.base.stateSlack) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hP1, hP2⟩ := layerProfiles_admitted S thr amp inRad pSlack hthr x hx t ht
  have h := layerField_state_lipschitz S t ht' _ _ _ (lt_of_le_of_lt hP1 hampS)
    (lt_of_le_of_lt hP2 hampS) (hx.2.2.2.2.trans hpS) R' hR' z₁ z₂ h₁ h₂
  have hb := baseField_state_lipschitz S t ht' _ (hx.2.2.2.2.trans hpS) R' hR' z₁ z₂ h₁ h₂
  unfold layerField layerArgs
  generalize S.base.field.realValue (Fin.append (Fin.append (fun _ : Fin 1 => t)
    (fun _ : Fin 1 => z₁)) (layerParam _ _ _ x)) = a1 at hb ⊢
  generalize S.base.field.realValue (Fin.append (Fin.append (fun _ : Fin 1 => t)
    (fun _ : Fin 1 => z₂)) (layerParam _ _ _ x)) = a2 at hb ⊢
  generalize S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append
    (fun _ : Fin 1 => t) (layerProfiles S.left (layerRate _ _ _ x) t (layerLeft _ _ _ x)))
    (layerProfiles S.right (layerRate _ _ _ x) (1 - t) (layerRight _ _ _ x)))
    (fun _ : Fin 1 => z₁)) (layerParam _ _ _ x)) = b1 at h ⊢
  generalize S.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append
    (fun _ : Fin 1 => t) (layerProfiles S.left (layerRate _ _ _ x) t (layerLeft _ _ _ x)))
    (layerProfiles S.right (layerRate _ _ _ x) (1 - t) (layerRight _ _ _ x)))
    (fun _ : Fin 1 => z₂)) (layerParam _ _ _ x)) = b2 at h ⊢
  have key : |a1 + layerRate _ _ _ x * b1 - (a2 + layerRate _ _ _ x * b2)| ≤
      |a1 - a2| + layerRate _ _ _ x * |b1 - b2| := by
    rw [show a1 + layerRate _ _ _ x * b1 - (a2 + layerRate _ _ _ x * b2) =
      (a1 - a2) + layerRate _ _ _ x * (b1 - b2) by ring]
    calc _ ≤ |a1 - a2| + |layerRate _ _ _ x * (b1 - b2)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_of_nonneg hq0]
  have h3 := mul_le_mul_of_nonneg_left h hq0
  nlinarith

#print axioms baseField_state_lipschitz
#print axioms layer_solution_variation_base

end Hilbert16.BoxKernels

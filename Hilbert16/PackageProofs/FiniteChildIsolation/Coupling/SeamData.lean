import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.Coupling.ContourInputs
import Hilbert16.PackageProofs.FiniteChildIsolation.Coupling.SeamDerivatives
import Hilbert16.PackageProofs.FiniteChildIsolation.Coupling.SeamLoss
import Hilbert16.PackageProofs.FiniteChildIsolation.Coupling.SeamValues
/-!
# Cutoff values and a common vanishing loss on the actual state

Choose each transition in the upper half-collar. Its two exact pins and
coordinate derivative estimates hold on the original collar. The same
finite sum of losses serves every later threshold.
Source: 03-separation.tex:270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.Coupling

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  norm_num at h
  exact h

private lemma two_mul_exp_le {c L : ℝ} (hL : 1 ≤ L) :
    2 * Real.exp (c * L) ≤ Real.exp ((c + 1) * L) := by
  have h2 : (2 : ℝ) ≤ Real.exp L := by
    have h1 : Real.exp 1 ≤ Real.exp L := Real.exp_le_exp.mpr hL
    exact two_le_exp_one.trans h1
  have hpos : 0 ≤ Real.exp (c * L) := (Real.exp_pos _).le
  have hprod : 2 * Real.exp (c * L) ≤ Real.exp L * Real.exp (c * L) :=
    mul_le_mul_of_nonneg_right h2 hpos
  rw [← Real.exp_add] at hprod
  have heq : L + c * L = (c + 1) * L := by ring
  rwa [heq] at hprod

private lemma exp_add_exp_le {c_g c_w L : ℝ} (hL : 1 ≤ L) :
    Real.exp (c_g * L) + Real.exp (c_w * L) ≤ Real.exp ((max c_g c_w + 1) * L) := by
  have hL0 : 0 ≤ L := by linarith
  have hg : c_g * L ≤ max c_g c_w * L :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hL0
  have hw : c_w * L ≤ max c_g c_w * L :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hL0
  have hg_exp : Real.exp (c_g * L) ≤ Real.exp (max c_g c_w * L) := Real.exp_le_exp.mpr hg
  have hw_exp : Real.exp (c_w * L) ≤ Real.exp (max c_g c_w * L) := Real.exp_le_exp.mpr hw
  have hsum : Real.exp (c_g * L) + Real.exp (c_w * L) ≤ 2 * Real.exp (max c_g c_w * L) := by
    linarith
  exact hsum.trans (two_mul_exp_le hL)

private lemma seamCutoffRatio_comparison {M : ℝ} (hM0 : 0 ≤ M)
    {g' dw cw w' : ℝ} (hg' : 0 ≤ g') (hw_pos : 0 < w') :
    M * (1 + g' + 2 * cw * dw / w') / w' ≤
      (2 * M) * (1 + g' + cw * dw / w') / w' := by
  have hpos : 0 < w' := hw_pos
  have hle : M * (1 + g' + 2 * cw * dw / w') ≤ (2 * M) * (1 + g' + cw * dw / w') := by
    calc M * (1 + g' + 2 * cw * dw / w')
        = M * (1 + g') + M * (2 * cw * dw / w') := by ring
      _ ≤ (2 * M) * (1 + g') + M * (2 * cw * dw / w') := by
          have h1 : M ≤ 2 * M := by linarith
          have h2 : 0 ≤ 1 + g' := by linarith
          have := mul_le_mul_of_nonneg_right h1 h2
          linarith
      _ = (2 * M) * (1 + g') + (2 * M) * (cw * dw / w') := by ring
      _ = (2 * M) * (1 + g' + cw * dw / w') := by ring
  exact div_le_div_of_nonneg_right hle hpos.le

theorem exists_seam_data_of_inputs (S : PacketPathState C) (p : Fin m)
    (hslope : ∀ sign (j : Fin m), j < p → ∃ c U : ℝ, ∀ u, U < u →
      |deriv ((S.family.test ()).geometry.room sign j).good u| ≤
        Real.exp (c * (S.family.test ()).path.referenceLog j u))
    (hwidth : ∀ sign (j : Fin m), j < p → ∃ (w : ℝ → ℝ) (c : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi ((S.family.test ()).geometry.room sign j).start) ∧
      ∀ u, ((S.family.test ()).geometry.room sign j).start < u →
        0 < w u ∧ w u ≤ ((S.family.test ()).geometry.room sign j).collarWidth u ∧
        |deriv w u| ≤ Real.exp (c * (S.family.test ()).path.referenceLog j u) ∧
        1 / w u ≤ Real.exp (c * (S.family.test ()).path.referenceLog j u)) :
    ∃ (L : VanishingModulus)
      (rule : ∀ sign (j : Fin m), j < p →
        SeamCutoff ((S.family.test ()).geometry.room sign j).collar),
      (∀ sign j (hj : j < p) z, z ∈ ((S.family.test ()).geometry.room sign j).collar →
        signedHeight sign z ≤ ((S.family.test ()).geometry.room sign j).good z.re →
          (rule sign j hj).value z = 0) ∧
      (∀ sign j (hj : j < p) z, z ∈ ((S.family.test ()).geometry.room sign j).collar →
        ((S.family.test ()).geometry.room sign j).good z.re +
          ((S.family.test ()).geometry.room sign j).collarWidth z.re / 2 ≤ signedHeight sign z →
            (rule sign j hj).value z = 1) ∧
      (∀ sign j (hj : j < p) z, z ∈ ((S.family.test ()).geometry.room sign j).collar →
        ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
          logPlusNorm (fderiv ℝ (rule sign j hj).value z direction) ≤
            L.value z.re * (S.family.test ()).path.joinCost j z.re) := by
  let T := S.family.test ()
  obtain ⟨M, hM_nonneg, hM_bound⟩ := smoothTransition_deriv_bounded
  let rule (sign : Bool) (j : Fin m) (hj : j < p) : SeamCutoff (T.geometry.room sign j).collar :=
    let B := T.geometry.room sign j
    let w := Classical.choose (hwidth sign j hj)
    let hw_spec := Classical.choose_spec (Classical.choose_spec (hwidth sign j hj))
    let w1 := fun u => w u / 2
    let g1 := fun u => B.good u + w u / 4
    have hw1_diff : ContDiffOn ℝ (⊤ : ℕ∞) w1 (Set.Ioi B.start) := hw_spec.1.div_const 2
    have hg1_diff : ContDiffOn ℝ (⊤ : ℕ∞) g1 (Set.Ioi B.start) :=
      B.smooth_good.add (hw_spec.1.div_const 4)
    have hw1_pos : ∀ u, B.start < u → 0 < w1 u :=
      fun u hu => half_pos (hw_spec.2 u hu).1
    {
      value := seamCutoffValue sign g1 w1
      smooth := (seamCutoffValue_contDiffOn hg1_diff hw1_diff hw1_pos).mono (fun _ hz => hz.1.1)
      real_range := fun z _ => seamCutoffValue_mem_real_Icc sign g1 w1 z
    }
  have hleft : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0 := by
    intro sign j hj z hz hle
    have hu : (T.geometry.room sign j).start < z.re := hz.1.1
    have hw_spec := Classical.choose_spec (Classical.choose_spec (hwidth sign j hj))
    have hw_pos : 0 < (Classical.choose (hwidth sign j hj)) z.re := (hw_spec.2 z.re hu).1
    have hw1_pos : 0 < (Classical.choose (hwidth sign j hj)) z.re / 2 := half_pos hw_pos
    dsimp [rule]
    refine seamCutoffValue_eq_zero_of_le hw1_pos ?_
    linarith
  have hright : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1 := by
    intro sign j hj z hz hle
    have hu : (T.geometry.room sign j).start < z.re := hz.1.1
    have hw_spec := Classical.choose_spec (Classical.choose_spec (hwidth sign j hj))
    have hw_pos : 0 < (Classical.choose (hwidth sign j hj)) z.re := (hw_spec.2 z.re hu).1
    have hw_cw : (Classical.choose (hwidth sign j hj)) z.re ≤ (T.geometry.room sign j).collarWidth z.re :=
      (hw_spec.2 z.re hu).2.1
    have hw1_pos : 0 < (Classical.choose (hwidth sign j hj)) z.re / 2 := half_pos hw_pos
    dsimp [rule]
    refine seamCutoffValue_eq_one_of_le hw1_pos ?_
    linarith
  let ratio (sign : Bool) (j : Fin m) : ℝ → ℝ :=
    if hj : j < p then
      let B := T.geometry.room sign j
      let w := Classical.choose (hwidth sign j hj)
      let w1 := fun u => w u / 2
      let g1 := fun u => B.good u + w u / 4
      seamCutoffRatio T sign j (2 * M) g1 w1
    else
      fun _ => 0
  have hratio_nonneg : ∀ sign j u, 0 ≤ ratio sign j u := by
    intro sign j u
    dsimp [ratio]
    by_cases hj : j < p
    · rw [dif_pos hj]
      have hw_prop := Classical.choose_spec (Classical.choose_spec (hwidth sign j hj))
      exact seamCutoffRatio_nonneg T sign j (2 * M) (by linarith [hM_nonneg]) _ _
        (fun v hv => half_pos (hw_prop.2 v hv).1) u
    · rw [dif_neg hj]
  have hratio_tendsto : ∀ sign j, Tendsto (ratio sign j) atTop (𝓝 0) := by
    intro sign j
    dsimp [ratio]
    by_cases hj : j < p
    · rw [dif_pos hj]
      obtain ⟨c_w, hw_diff, hw_prop⟩ := Classical.choose_spec (hwidth sign j hj)
      obtain ⟨c_g, U_g, hs_bound⟩ := hslope sign j hj
      let B := T.geometry.room sign j
      let w := Classical.choose (hwidth sign j hj)
      let w1 := fun u => w u / 2
      let g1 := fun u => B.good u + w u / 4
      let c_g1 := max c_g c_w + 1
      let c_w1 := c_w + 1
      let U_g1 := max U_g B.start
      have hslope1 : ∀ u, U_g1 < u → |deriv g1 u| ≤ Real.exp (c_g1 * T.path.referenceLog j u) := by
        intro u hu_max
        have huB : B.start < u := (le_max_right U_g B.start).trans_lt hu_max
        have huUg : U_g < u := (le_max_left U_g B.start).trans_lt hu_max
        have hL : 1 ≤ T.path.referenceLog j u := (T.geometry.reference_positive sign j j u huB).le
        have hg_diff : DifferentiableAt ℝ B.good u :=
          (B.smooth_good.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds huB)
        have hw_diff_u : DifferentiableAt ℝ w u :=
          (hw_diff.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds huB)
        have hw4_diff : DifferentiableAt ℝ (fun v => w v / 4) u := hw_diff_u.div_const 4
        have hder : deriv g1 u = deriv B.good u + deriv w u / 4 :=
          (hg_diff.hasDerivAt.add (hw_diff_u.hasDerivAt.div_const 4)).deriv
        rw [hder]
        have htri : |deriv B.good u + deriv w u / 4| ≤ |deriv B.good u| + |deriv w u / 4| :=
          abs_add_le _ _
        have habs4 : |deriv w u / 4| = |deriv w u| / 4 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        rw [habs4] at htri
        have hbg : |deriv B.good u| ≤ Real.exp (c_g * T.path.referenceLog j u) := hs_bound u huUg
        have hbw : |deriv w u| ≤ Real.exp (c_w * T.path.referenceLog j u) := (hw_prop u huB).2.2.1
        have hbw4 : |deriv w u| / 4 ≤ Real.exp (c_w * T.path.referenceLog j u) := by
          have : 0 ≤ |deriv w u| := abs_nonneg _
          linarith [hbw]
        have htri_le : |deriv B.good u| + |deriv w u| / 4 ≤
            Real.exp (c_g * T.path.referenceLog j u) + Real.exp (c_w * T.path.referenceLog j u) := by
          linarith [hbg, hbw4]
        exact (htri.trans htri_le).trans (exp_add_exp_le hL)
      have hw1_pos : ∀ u, B.start < u → 0 < w1 u :=
        fun u hu => half_pos (hw_prop u hu).1
      have hw1_cw : ∀ u, B.start < u → w1 u ≤ B.collarWidth u := by
        intro u hu
        dsimp [w1]
        have hpos := (hw_prop u hu).1
        have hcw := (hw_prop u hu).2.1
        linarith
      have hw1_deriv : ∀ u, B.start < u → |deriv w1 u| ≤ Real.exp (c_w1 * T.path.referenceLog j u) := by
        intro u hu
        have hder : deriv w1 u = deriv w u / 2 := by
          dsimp [w1]
          rw [deriv_div_const]
        rw [hder, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : |deriv w u| / 2 ≤ |deriv w u| := by linarith [abs_nonneg (deriv w u)]
        have h2 : |deriv w u| ≤ Real.exp (c_w * T.path.referenceLog j u) := (hw_prop u hu).2.2.1
        have hL : 1 ≤ T.path.referenceLog j u := (T.geometry.reference_positive sign j j u hu).le
        have h3 : Real.exp (c_w * T.path.referenceLog j u) ≤ Real.exp (c_w1 * T.path.referenceLog j u) := by
          dsimp [c_w1]
          have hle : c_w * T.path.referenceLog j u ≤ (c_w + 1) * T.path.referenceLog j u := by
            nlinarith
          exact Real.exp_le_exp.mpr hle
        exact (h1.trans h2).trans h3
      have hw1_inv : ∀ u, B.start < u → 1 / w1 u ≤ Real.exp (c_w1 * T.path.referenceLog j u) := by
        intro u hu
        have hL : 1 ≤ T.path.referenceLog j u := (T.geometry.reference_positive sign j j u hu).le
        have hpos : w u ≠ 0 := (hw_prop u hu).1.ne'
        have hdiv : 1 / w1 u = 2 * (1 / w u) := by
          dsimp [w1]
          field_simp
        rw [hdiv]
        have hbound : 2 * (1 / w u) ≤ 2 * Real.exp (c_w * T.path.referenceLog j u) :=
          mul_le_mul_of_nonneg_left (hw_prop u hu).2.2.2 (by norm_num)
        exact hbound.trans (two_mul_exp_le hL)
      exact seamCutoffRatio_tendsto_zero T sign j (2 * M) (by linarith [hM_nonneg])
        g1 w1 c_g1 c_w1 U_g1 hslope1 hw1_pos hw1_cw hw1_deriv hw1_inv
    · rw [dif_neg hj]
      exact tendsto_const_nhds
  let loss : VanishingModulus := {
    value := fun u => ∑ sign : Bool, ∑ j : Fin m, ratio sign j u
    nonnegative := fun u =>
      Finset.sum_nonneg (fun sign _ => Finset.sum_nonneg (fun j _ => hratio_nonneg sign j u))
    tends_zero := by
      have h1 : Tendsto (fun u => ∑ sign : Bool, ∑ j : Fin m, ratio sign j u) atTop
          (𝓝 (∑ sign : Bool, (0 : ℝ))) :=
        tendsto_finset_sum Finset.univ (fun sign _ => by
          have h2 : Tendsto (fun u => ∑ j : Fin m, ratio sign j u) atTop (𝓝 (∑ j : Fin m, (0 : ℝ))) :=
            tendsto_finset_sum Finset.univ (fun j _ => hratio_tendsto sign j)
          simpa using h2)
      simpa using h1
  }
  have hloss_bound : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
        logPlusNorm (fderiv ℝ (rule sign j hj).value z direction) ≤
          loss.value z.re * T.path.joinCost j z.re := by
    intro sign j hj z hz dir hdir
    let B := T.geometry.room sign j
    have hu : B.start < z.re := hz.1.1
    have hw_spec := Classical.choose_spec (Classical.choose_spec (hwidth sign j hj))
    have hw_diff := hw_spec.1
    let w := Classical.choose (hwidth sign j hj)
    let w1 := fun u => w u / 2
    let g1 := fun u => B.good u + w u / 4
    have hw1_diff : ContDiffOn ℝ (⊤ : ℕ∞) w1 (Set.Ioi B.start) := hw_diff.div_const 2
    have hg1_diff : ContDiffOn ℝ (⊤ : ℕ∞) g1 (Set.Ioi B.start) :=
      B.smooth_good.add (hw_diff.div_const 4)
    have hw1_pos : ∀ u, B.start < u → 0 < w1 u :=
      fun u hu => half_pos (hw_spec.2 u hu).1
    let cw_fn : ℝ → ℝ := fun u => 2 * B.collarWidth u
    have hcw_nonneg : 0 ≤ cw_fn z.re := by
      dsimp [cw_fn]
      linarith [(B.collar_positive z.re hu).le]
    have hw_pos_z : 0 < w z.re := (hw_spec.2 z.re hu).1
    have hw_cw_z : w z.re ≤ B.collarWidth z.re := (hw_spec.2 z.re hu).2.1
    have hB : |signedHeight sign z - g1 z.re| ≤ cw_fn z.re := by
      dsimp [g1, cw_fn]
      have heq : signedHeight sign z - (B.good z.re + w z.re / 4) =
          (signedHeight sign z - B.good z.re) + (- (w z.re / 4)) := by ring
      rw [heq]
      have htri : |(signedHeight sign z - B.good z.re) + (- (w z.re / 4))| ≤
          |signedHeight sign z - B.good z.re| + |- (w z.re / 4)| := abs_add_le _ _
      have habs : |- (w z.re / 4)| = w z.re / 4 := by
        rw [abs_neg, abs_of_pos (by linarith [hw_pos_z])]
      rw [habs] at htri
      have hz_le : |signedHeight sign z - B.good z.re| ≤ B.collarWidth z.re := hz.2.le
      linarith
    have hfderiv_bound := fderiv_seamCutoffValue_bound (cw := cw_fn) hM_nonneg hM_bound
      hg1_diff hw1_diff hw1_pos hu hcw_nonneg hB hdir
    have hcomp := seamCutoffRatio_comparison hM_nonneg
      (abs_nonneg (deriv g1 z.re)) (hw1_pos z.re hu) (dw := |deriv w1 z.re|) (cw := B.collarWidth z.re)
    have heq_cw : cw_fn z.re = 2 * B.collarWidth z.re := rfl
    have hmax_le : max 1 (M * (1 + |deriv g1 z.re| + cw_fn z.re * |deriv w1 z.re| / w1 z.re) / w1 z.re) ≤
        max 1 ((2 * M) * (1 + |deriv g1 z.re| + B.collarWidth z.re * |deriv w1 z.re| / w1 z.re) / w1 z.re) := by
      rw [heq_cw]
      exact max_le_max le_rfl hcomp
    have hlog_le : Real.log (max 1 (M * (1 + |deriv g1 z.re| + cw_fn z.re * |deriv w1 z.re| / w1 z.re) / w1 z.re)) ≤
        Real.log (max 1 ((2 * M) * (1 + |deriv g1 z.re| + B.collarWidth z.re * |deriv w1 z.re| / w1 z.re) / w1 z.re)) :=
      Real.log_le_log (by positivity) hmax_le
    have hstep1 := hfderiv_bound.trans hlog_le
    have hratio_eq : ratio sign j z.re =
        Real.log (max 1 ((2 * M) * (1 + |deriv g1 z.re| + B.collarWidth z.re * |deriv w1 z.re| / w1 z.re) / w1 z.re)) /
          T.path.joinCost j z.re := by
      dsimp [ratio]
      rw [dif_pos hj]
      unfold seamCutoffRatio
      rw [if_pos hu]
    have hrate_pos : 0 < T.path.rate j z.re := T.geometry.rates_positive sign j z.re hu
    have hscale_pos : 0 < T.path.scale j z.re := Real.exp_pos _
    have hjoin_pos : 0 < T.path.joinCost j z.re := div_pos hscale_pos hrate_pos
    have hK_eq : Real.log (max 1 ((2 * M) * (1 + |deriv g1 z.re| + B.collarWidth z.re * |deriv w1 z.re| / w1 z.re) / w1 z.re)) =
        ratio sign j z.re * T.path.joinCost j z.re := by
      rw [hratio_eq, div_mul_cancel₀ _ hjoin_pos.ne']
    have hratio_le_sum_j : ratio sign j z.re ≤ ∑ i : Fin m, ratio sign i z.re :=
      Finset.single_le_sum (fun i _ => hratio_nonneg sign i z.re) (Finset.mem_univ j)
    have hsum_j_nonneg : ∀ s : Bool, 0 ≤ ∑ i : Fin m, ratio s i z.re :=
      fun s => Finset.sum_nonneg (fun i _ => hratio_nonneg s i z.re)
    have hratio_le_sum_sign : (∑ i : Fin m, ratio sign i z.re) ≤ ∑ s : Bool, ∑ i : Fin m, ratio s i z.re :=
      Finset.single_le_sum (fun s _ => hsum_j_nonneg s) (Finset.mem_univ sign)
    have hratio_le_loss : ratio sign j z.re ≤ loss.value z.re :=
      hratio_le_sum_j.trans hratio_le_sum_sign
    have hbound_le : ratio sign j z.re * T.path.joinCost j z.re ≤ loss.value z.re * T.path.joinCost j z.re :=
      mul_le_mul_of_nonneg_right hratio_le_loss hjoin_pos.le
    calc logPlusNorm (fderiv ℝ (rule sign j hj).value z dir)
        ≤ Real.log (max 1 ((2 * M) * (1 + |deriv g1 z.re| + B.collarWidth z.re * |deriv w1 z.re| / w1 z.re) / w1 z.re)) := hstep1
      _ = ratio sign j z.re * T.path.joinCost j z.re := hK_eq
      _ ≤ loss.value z.re * T.path.joinCost j z.re := hbound_le
  exact ⟨loss, rule, hleft, hright, hloss_bound⟩

/-- Construct the cutoff values, pins and common vanishing loss from the
actual state's geometry, before selecting any threshold. -/
theorem exists_state_seam_data (S : PacketPathState C) (p : Fin m) :
    ∃ (L : VanishingModulus)
      (rule : ∀ sign (j : Fin m), j < p →
        SeamCutoff ((S.family.test ()).geometry.room sign j).collar),
      (∀ sign j (hj : j < p) z, z ∈ ((S.family.test ()).geometry.room sign j).collar →
        signedHeight sign z ≤ ((S.family.test ()).geometry.room sign j).good z.re →
          (rule sign j hj).value z = 0) ∧
      (∀ sign j (hj : j < p) z, z ∈ ((S.family.test ()).geometry.room sign j).collar →
        ((S.family.test ()).geometry.room sign j).good z.re +
          ((S.family.test ()).geometry.room sign j).collarWidth z.re / 2 ≤ signedHeight sign z →
            (rule sign j hj).value z = 1) ∧
      (∀ sign j (hj : j < p) z, z ∈ ((S.family.test ()).geometry.room sign j).collar →
        ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
          logPlusNorm (fderiv ℝ (rule sign j hj).value z direction) ≤
            L.value z.re * (S.family.test ()).path.joinCost j z.re) := by
  have hin := exists_state_seam_inputs S p
  exact exists_seam_data_of_inputs S p hin.1 hin.2

end Hilbert16.PackageProofs.FiniteChildIsolation.Coupling

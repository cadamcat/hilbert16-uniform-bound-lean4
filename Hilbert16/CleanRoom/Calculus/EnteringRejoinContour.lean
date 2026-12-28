import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.AuxiliaryGoodSmooth
import Hilbert16.FlagContours.MonoRoot
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.FlagContours.Slice
import Hilbert16.Separation.BandPhaseStrip
import Hilbert16.Separation.GoodPhase
/-! # A good contour at a smaller angle inside a served room

The phase increases between the old good contour and the side. When the
side's rate times cosine is below the prescribed angle, the new contour
is the unique phase level between them. The canonical collar is separated
from both ends by the angular speed bounds.
Source: `02-flags.tex:581–619,636–655,672–690`;
`03-separation.tex:115–118`; `04-calculus.tex:101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.FlagContours
open scoped Topology

open private phase_contDiffAt contDiffAt_of_continuous_level from
  Hilbert16.ChartRoomContinuation.AuxiliaryGoodSmooth

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A smaller prescribed angle gives a smooth good contour. Its canonical
collar lies strictly between the former upper collar edge and the side. -/
theorem exists_rejoined_good_contour (G : AngularGeometry P) (sign : Bool) (j : Fin m) {S ε : ℝ}
    (start : G.commonStart ≤ S) (ε0 : 0 < ε) (small : 4 * ε ≤ G.epsilon j)
    (error : ∀ u > S, G.error.value u ≤ 1 / 2)
    (side : ∀ u > S, P.rate j u * Real.cos (signedPhase G sign j j u ((G.room sign j).side u)) ≤ ε / 4) :
    ∃ good : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) good (Ioi S) ∧
      ∀ u > S,
        (G.room sign j).good u + (G.room sign j).collarWidth u < good u - ε / (4 * (P.rate j u) ^ 2) ∧
        good u + ε / (4 * (P.rate j u) ^ 2) + ε / (8 * (P.rate j u) ^ 2) < (G.room sign j).side u ∧
        0 < signedPhase G sign j j u (good u) ∧ signedPhase G sign j j u (good u) < Real.pi / 2 ∧
        Real.cos (signedPhase G sign j j u (good u)) = ε / P.rate j u := by
  let B := G.room sign j
  let phase := signedPhase G sign j j
  let level (u : ℝ) := ε / P.rate j u
  let target (u : ℝ) := Real.arccos (level u)
  have past (u : ℝ) (hu : S < u) : B.start < u := (G.common_start sign j).trans_lt (start.trans_lt hu)
  have rate (u : ℝ) (hu : S < u) : 0 < P.rate j u := G.rates_positive sign j u (past u hu)
  have err (u : ℝ) (hu : S < u) : G.error.value u < 1 := (error u hu).trans_lt (by norm_num)
  have inRoom (u : ℝ) (hu : S < u) (t : ℝ) (low : B.good u ≤ t) (high : t ≤ B.side u) :
      atHeight sign u t ∈ B.domain := by
    have order := B.ordered u (past u hu)
    have c0 := B.collar_positive u (past u hu)
    have s0 := B.side_positive u (past u hu)
    exact (atHeight_mem_band_iff _ _ _).mpr ⟨past u hu, by linarith [order.1], by linarith [order.2.2]⟩
  have bracket (u : ℝ) (hu : S < u) : B.good u < B.side u := by
    linarith [(B.ordered u (past u hu)).2.1, B.collar_positive u (past u hu), B.side_positive u (past u hu)]
  have mono (u : ℝ) (hu : S < u) : StrictMonoOn (phase u) (Icc (B.good u) (B.side u)) :=
    (signedPhase_strictMonoOn G (l := j) (past u hu) le_rfl (err u hu)).mono
      (fun t ht => ((atHeight_mem_band_iff _ _ _).mp (inRoom u hu t ht.1 ht.2)).2)
  have goodCos (u : ℝ) (hu : S < u) : Real.cos (phase u (B.good u)) = G.epsilon j / P.rate j u := by
    cases sign <;> simpa [phase, B, signedPhase, lateralSign, Real.cos_neg] using G.good_equation _ j u (past u hu)
  have levelRange (u : ℝ) (hu : S < u) : 0 < level u ∧ level u < 1 := by
    have old : G.epsilon j / P.rate j u ≤ 1 := (goodCos u hu) ▸ Real.cos_le_one _
    have lower : level u < G.epsilon j / P.rate j u :=
      div_lt_div_of_pos_right (by linarith) (rate u hu)
    exact ⟨div_pos ε0 (rate u hu), lower.trans_le old⟩
  have targetCont : ContinuousOn target (Ioi S) := Real.continuous_arccos.comp_continuousOn
    (continuousOn_const.div (rate_continuous P j).continuousOn (fun u hu => (rate u hu).ne'))
  have signs (u : ℝ) (hu : S < u) : phase u (B.good u) - target u < 0 ∧ 0 < phase u (B.side u) - target u := by
    have gpos : 0 < phase u (B.good u) := (G.good_phase sign j u (past u hu)).1
    have gpi : phase u (B.good u) < Real.pi / 2 := (G.good_phase sign j u (past u hu)).2
    have spos : 0 ≤ phase u (B.side u) :=
      gpos.le.trans ((mono u hu).monotoneOn (left_mem_Icc.mpr (bracket u hu).le)
        (right_mem_Icc.mpr (bracket u hu).le) (bracket u hu).le)
    have smem := inRoom u hu (B.side u) (bracket u hu).le le_rfl
    have spi : phase u (B.side u) < Real.pi / 2 := by
      have bound := abs_logarithm_im_lt_pi_div_two_on_band G (r := j) le_rfl smem
        (by rw [Separation.atHeight_re]; exact (err u hu).le)
      have habs : |phase u (B.side u)| < Real.pi / 2 := by
        cases sign <;> simpa [phase, signedPhase, lateralSign] using bound
      exact (le_abs_self _).trans_lt habs
    have levelLt : level u < Real.cos (phase u (B.good u)) := by
      rw [goodCos u hu]
      exact div_lt_div_of_pos_right (by linarith) (rate u hu)
    have sideLt : Real.cos (phase u (B.side u)) < level u := by
      apply (lt_div_iff₀ (rate u hu)).mpr
      have hs := side u hu
      rw [mul_comm] at hs
      exact hs.trans_lt (by linarith)
    refine ⟨sub_neg.mpr ?_, sub_pos.mpr ?_⟩
    · change phase u (B.good u) < Real.arccos (level u)
      rw [← Real.arccos_cos gpos.le (by linarith [Real.pi_pos] : phase u (B.good u) ≤ Real.pi)]
      exact Real.arccos_lt_arccos (by linarith [(levelRange u hu).1]) levelLt (Real.cos_le_one _)
    · change Real.arccos (level u) < phase u (B.side u)
      rw [← Real.arccos_cos spos (by linarith [Real.pi_pos] : phase u (B.side u) ≤ Real.pi)]
      exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) sideLt (levelRange u hu).2.le
  obtain ⟨good, root, continuous⟩ := continuous_root (S := S) (lo := B.good) (hi := B.side)
    (F := fun u t => phase u t - target u) bracket B.continuous_good.continuousOn B.continuous_side.continuousOn
    (fun u t hu low high => by
      have phaseAt : ContinuousAt (fun p : ℝ × ℝ => phase p.1 p.2) (u, t) :=
        th_continuousAt₂ (G.determination sign j) sign j (G.domain_inside sign j (inRoom u hu t low high))
      have targetAt : ContinuousAt target u := targetCont.continuousAt (isOpen_Ioi.mem_nhds hu)
      have liftedTarget : ContinuousAt (fun p : ℝ × ℝ => target p.1) (u, t) := by
        simpa only [Function.comp_def] using targetAt.comp (show ContinuousAt Prod.fst (u, t) from continuousAt_fst)
      exact phaseAt.sub liftedTarget)
    (fun u hu _ ha _ hb ab => sub_lt_sub_right (mono u hu ha hb ab) _)
    (fun u hu => Or.inl (signs u hu))
  have rootCos (u : ℝ) (hu : S < u) : Real.cos (phase u (good u)) = level u := by
    rw [sub_eq_zero.mp (root u hu).2]
    exact Real.cos_arccos (by linarith [(levelRange u hu).1]) (levelRange u hu).2.le
  have rateSmooth : ContDiff ℝ (⊤ : ℕ∞) (P.rate j) := by
    change ContDiff ℝ (⊤ : ℕ∞) (deriv (P.referenceLog j))
    simpa [Function.iterate_one] using ContDiff.iterate_deriv 1 (P.referenceLog_smooth j)
  refine ⟨good, ?_, ?_⟩
  · rw [isOpen_Ioi.contDiffOn_iff]
    intro u hu
    let equation : ℝ × ℝ → ℝ := fun p => Real.cos (phase p.1 p.2) - level p.1
    have mem := inRoom u hu (good u) (root u hu).1.1.le (root u hu).1.2.le
    have eqSmooth : ContDiffAt ℝ (⊤ : ℕ∞) equation (u, good u) :=
      (Real.contDiff_cos.contDiffAt.comp (u, good u)
        (phase_contDiffAt (G.determination sign j) sign j (G.domain_inside sign j mem))).sub
        (contDiffAt_const.div (rateSmooth.contDiffAt.comp (u, good u) contDiffAt_fst) (rate u hu).ne')
    let d := fderiv ℝ (fun z => ((G.determination sign j).logarithm j z).im) (atHeight sign u (good u)) Complex.I
    have vertical : HasDerivAt (phase u) d (good u) := hasDerivAt_signedPhase G mem
    have positive : 0 < d := by
      have speed := G.angular_speed sign j j _ le_rfl mem
      rw [Separation.atHeight_re] at speed
      have pay := mul_le_mul_of_nonneg_right (error u hu) (rate u hu).le
      change |d - P.rate j u| ≤ _ at speed
      linarith [(abs_le.mp speed).1, rate u hu]
    have sinNe : Real.sin (phase u (good u)) ≠ 0 := by
      intro zero
      have identity := Real.sin_sq_add_cos_sq (phase u (good u))
      rw [zero, rootCos u hu] at identity
      obtain ⟨hp, hl⟩ := levelRange u hu
      nlinarith [mul_lt_mul_of_pos_left hl hp]
    have eqVertical : HasDerivAt (fun v => equation (u, v)) (-(Real.sin (phase u (good u))) * d) (good u) :=
      ((Real.hasDerivAt_cos _).comp (good u) vertical).sub_const (level u)
    have eqLevel : ∀ᶠ v in 𝓝 u, equation (v, good v) = equation (u, good u) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
      simp only [equation, rootCos v hv, rootCos u hu, sub_self]
    exact contDiffAt_of_continuous_level eqSmooth eqVertical (mul_ne_zero (neg_ne_zero.mpr sinNe) positive.ne')
      (continuous.continuousAt (isOpen_Ioi.mem_nhds hu)) eqLevel
  · intro u hu
    let Λ := P.rate j u
    have Λ0 : 0 < Λ := rate u hu
    let lo := B.good u
    let mid := good u
    let hi := B.side u
    have lm : lo < mid := (root u hu).1.1
    have mh : mid < hi := (root u hu).1.2
    have displacement (a b : ℝ) (ha : lo ≤ a) (hb : b ≤ hi) (hab : a ≤ b) :
        Λ * (Real.cos (phase u a) - Real.cos (phase u b)) ≤ 3 / 2 * Λ ^ 2 * (b - a) := by
      have domain (t : ℝ) (ht : t ∈ Icc a b) := inRoom u hu t (ha.trans ht.1) (ht.2.trans hb)
      have speed (t : ℝ) (ht : t ∈ Icc a b) :
          ‖fderiv ℝ (fun z => ((G.determination sign j).logarithm j z).im) (atHeight sign u t) Complex.I‖ ≤ 3 / 2 * Λ := by
        have bound := G.angular_speed sign j j _ le_rfl (domain t ht)
        rw [Separation.atHeight_re] at bound
        have pay := mul_le_mul_of_nonneg_right (error u hu) Λ0.le
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(abs_le.mp bound).1], by linarith [(abs_le.mp bound).2]⟩
      have diff := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (hasDerivAt_signedPhase G (l := j) (domain t ht)).hasDerivWithinAt)
        speed (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at diff
      have cos : Real.cos (phase u a) - Real.cos (phase u b) ≤ 3 / 2 * Λ * (b - a) := by
        calc
          _ ≤ |Real.cos (phase u b) - Real.cos (phase u a)| := by
            linarith [neg_le_abs (Real.cos (phase u b) - Real.cos (phase u a))]
          _ ≤ _ := (Real.abs_cos_sub_cos_le _ _).trans diff
      calc
        _ ≤ Λ * (3 / 2 * Λ * (b - a)) := mul_le_mul_of_nonneg_left cos Λ0.le
        _ = _ := by ring
    have liftOld := displacement lo mid le_rfl (mh.le) lm.le
    have liftSide := displacement mid hi lm.le le_rfl mh.le
    have oldEq : Real.cos (phase u lo) = G.epsilon j / Λ := goodCos u hu
    have midEq : Real.cos (phase u mid) = ε / Λ := rootCos u hu
    rw [oldEq, midEq, mul_sub, mul_div_cancel₀ _ Λ0.ne', mul_div_cancel₀ _ Λ0.ne'] at liftOld
    rw [midEq, mul_sub, mul_div_cancel₀ _ Λ0.ne'] at liftSide
    have oldGap : G.epsilon j / (2 * Λ ^ 2) ≤ mid - lo := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [liftOld, small]
    have sideGap : ε / (2 * Λ ^ 2) ≤ hi - mid := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [liftSide, side u hu]
    have oldWidth := G.collar_width_quarter sign j u (past u hu)
    have needLeft : G.epsilon j / (4 * Λ ^ 2) + ε / (4 * Λ ^ 2) < G.epsilon j / (2 * Λ ^ 2) := by
      rw [← add_div, lt_div_iff₀ (by positivity)]
      field_simp [Λ0.ne']
      linarith [G.epsilon_positive j]
    have needRight : ε / (4 * Λ ^ 2) + ε / (8 * Λ ^ 2) < ε / (2 * Λ ^ 2) := by
      field_simp [Λ0.ne']
      linarith
    have angle := sub_eq_zero.mp (root u hu).2
    refine ⟨by linarith [oldWidth, oldGap, needLeft], by linarith [sideGap, needRight], ?_, ?_, rootCos u hu⟩
    · change 0 < phase u (good u)
      rw [angle]
      exact Real.arccos_pos.mpr (levelRange u hu).2
    · change phase u (good u) < Real.pi / 2
      rw [angle]
      exact Real.arccos_lt_pi_div_two.mpr (levelRange u hu).1

#print axioms exists_rejoined_good_contour

end Hilbert16.CleanRoom

import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.BandPhaseStrip
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.OuterPhase
/-! # The scale costs on a moved collar

The owning cosine stays of the prescribed size on a canonical collar.
Moving outward decreases the cosines of all retained phases and changes
their real logarithms by at most twice the angular error. Thus the later
scale costs pass from the old good point to the moved collar.
Source: `02-flags.tex:581–619,636–697`; `03-separation.tex:115–118`;
`04-calculus.tex:101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

private theorem scale_re_eq_signedPhase (G : AngularGeometry P) (sign : Bool) (j l : Fin m) (u v : ℝ) :
    ((G.determination sign j).scale l (atHeight sign u v)).re =
      Real.exp (((G.determination sign j).logarithm l (atHeight sign u v)).re) * Real.cos (signedPhase G sign j l u v) := by
  cases sign <;> simp [BandDetermination.scale, Complex.exp_re, signedPhase, lateralSign, Real.cos_neg]

/-- The buffered values of later scales lose at most a fixed factor when
the good collar moves outward inside the same determination. -/
theorem later_cost_at_rejoined_collar (G : AngularGeometry P) {sign : Bool} {j l : Fin m} {z : ℂ}
    (later : j < l) (inside : z ∈ (G.room sign j).domain)
    (over : (G.room sign j).good z.re ≤ signedHeight sign z) (error : G.error.value z.re ≤ 1 / 2) :
    |((G.determination sign j).scale l z).re| ≤ (Real.exp 2 * G.error.value z.re) * P.joinCost j z.re := by
  let u := z.re
  let B := G.room sign j
  let g := B.good u
  let x := atHeight sign u g
  let v := signedHeight sign z
  let D := G.determination sign j
  let phase := signedPhase G sign j l u
  have atZ : atHeight sign u v = z := atHeight_signedHeight sign z
  have atX : x.re = u := atHeight_re sign u g
  have old := good_height_mem_band B inside.1
  have hereV := ((atHeight_mem_band_iff B u v).mp (by rw [atZ]; exact inside)).2
  have hereG := ((atHeight_mem_band_iff B u g).mp old).2
  have monotone := (signedPhase_strictMonoOn G inside.1 later.le (error.trans_lt (by norm_num))).monotoneOn hereG hereV over
  have oldNonnegative : 0 ≤ phase g := signedPhase_nonnegative G old later.le
    (B.collar_small u inside.1).1.le (error.trans (by norm_num))
  have hereNonnegative : 0 ≤ phase v := oldNonnegative.trans monotone
  have phaseLt : phase v < Real.pi / 2 := by
    have bound := abs_logarithm_im_lt_pi_div_two_on_band G later.le inside (error.trans (by norm_num))
    have phaseAbs : |phase v| < Real.pi / 2 := by
      cases sign <;> simpa [phase, signedPhase, lateralSign, atZ] using bound
    exact (le_abs_self _).trans_lt phaseAbs
  have cos : Real.cos (phase v) ≤ Real.cos (phase g) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨oldNonnegative, (monotone.trans_lt phaseLt).le.trans (by linarith [Real.pi_pos])⟩
      ⟨hereNonnegative, phaseLt.le.trans (by linarith [Real.pi_pos])⟩ monotone
  have scaleZ : (D.scale l z).re = Real.exp (D.logarithm l z).re * Real.cos (phase v) := by
    simpa only [D, phase, atZ] using scale_re_eq_signedPhase G sign j l u v
  have scaleX : (D.scale l x).re = Real.exp (D.logarithm l x).re * Real.cos (phase g) :=
    scale_re_eq_signedPhase G sign j l u g
  have posZ := scale_re_pos_on_band G later.le inside
  have cos0 : 0 ≤ Real.cos (phase v) := by
    rw [scaleZ] at posZ
    exact ((mul_pos_iff_of_pos_left (Real.exp_pos _)).mp posZ).le
  have pos := cos0.trans cos
  have xReal := G.angular_real sign j l x later.le old
  rw [atX] at xReal
  have zReal := G.angular_real sign j l z later.le inside
  have exps : Real.exp (D.logarithm l z).re ≤ Real.exp 2 * Real.exp (D.logarithm l x).re := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp xReal).1, (abs_le.mp zReal).2])
  have oldCollar : x ∈ B.collar := ⟨old, by rw [atX, signedHeight_atHeight, sub_self, abs_zero]; exact B.collar_positive u inside.1⟩
  have oldCost := G.later_join_cost sign j l x later oldCollar
  rw [atX] at oldCost
  calc
    |(D.scale l z).re| = Real.exp (D.logarithm l z).re * Real.cos (phase v) := by rw [abs_of_pos posZ, scaleZ]
    _ ≤ (Real.exp 2 * Real.exp (D.logarithm l x).re) * Real.cos (phase g) :=
      mul_le_mul exps cos cos0 (by positivity)
    _ = Real.exp 2 * (D.scale l x).re := by rw [scaleX]; ring
    _ ≤ Real.exp 2 * (G.error.value u * P.joinCost j u) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans oldCost) (Real.exp_pos _).le
    _ = _ := by ring

/-- The cost of the owning scale on the canonical collar of the new good
height. The interval from the good height to the read point stays inside
the old band. -/
theorem own_cost_at_rejoined_collar (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ} {g ε : ℝ}
    (ε0 : 0 < ε) (inside : z ∈ (G.room sign j).domain)
    (contour : atHeight sign z.re g ∈ (G.room sign j).domain)
    (level : Real.cos (signedPhase G sign j j z.re g) = ε / P.rate j z.re)
    (width : |signedHeight sign z - g| ≤ ε / (4 * (P.rate j z.re) ^ 2))
    (error : G.error.value z.re ≤ 1 / 2) :
    ((G.determination sign j).scale j z).re ≤ (2 * Real.exp 1) * ε * P.joinCost j z.re := by
  let u := z.re
  let v := signedHeight sign z
  let Λ := P.rate j u
  let B := G.room sign j
  let phase := signedPhase G sign j j u
  have Λ0 : 0 < Λ := G.rates_positive sign j u inside.1
  have back : atHeight sign u v = z := atHeight_signedHeight sign z
  have atV := ((atHeight_mem_band_iff B u v).mp (by rw [back]; exact inside)).2
  have atG := ((atHeight_mem_band_iff B u g).mp contour).2
  have mem (t : ℝ) (ht : t ∈ uIcc g v) : atHeight sign u t ∈ B.domain := by
    apply (atHeight_mem_band_iff B u t).mpr
    refine ⟨inside.1, ?_⟩
    rcases le_total g v with h | h
    · rw [uIcc_of_le h] at ht
      exact ⟨atG.1.trans_le ht.1, ht.2.trans_lt atV.2⟩
    · rw [uIcc_of_ge h] at ht
      exact ⟨atV.1.trans_le ht.1, ht.2.trans_lt atG.2⟩
  have slope (t : ℝ) (ht : t ∈ uIcc g v) :
      ‖fderiv ℝ (fun x => ((G.determination sign j).logarithm j x).im) (atHeight sign u t) Complex.I‖ ≤ 3 / 2 * Λ := by
    have bound := G.angular_speed sign j j _ le_rfl (mem t ht)
    rw [atHeight_re] at bound
    have pay := mul_le_mul_of_nonneg_right error Λ0.le
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(abs_le.mp bound).1], by linarith [(abs_le.mp bound).2]⟩
  have phases := (convex_uIcc g v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hasDerivAt_signedPhase G (l := j) (mem t ht)).hasDerivWithinAt)
    slope left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at phases
  have cos := (le_abs_self _).trans ((Real.abs_cos_sub_cos_le (phase v) (phase g)).trans phases)
  change Real.cos (phase v) - Real.cos (phase g) ≤ 3 / 2 * Λ * |v - g| at cos
  have width' : 3 / 2 * Λ * |v - g| ≤ ε / Λ := by
    calc
      _ ≤ 3 / 2 * Λ * (ε / (4 * Λ ^ 2)) := mul_le_mul_of_nonneg_left width (by positivity)
      _ ≤ ε / Λ := by field_simp [Λ0.ne']; nlinarith [mul_nonneg ε0.le Λ0.le]
  have cosBound : Real.cos (phase v) ≤ 2 * ε / Λ := by
    have level' : Real.cos (phase g) = ε / Λ := level
    rw [show 2 * ε / Λ = ε / Λ + ε / Λ by ring]
    linarith only [cos, width', level']
  have scale := scale_re_eq_signedPhase G sign j j u v
  rw [back] at scale
  have logBound := (abs_le.mp (G.angular_real sign j j z le_rfl inside)).2
  have expBound : Real.exp ((G.determination sign j).logarithm j z).re ≤ Real.exp (P.referenceLog j u) * Real.exp 1 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [scale]
  calc
    _ ≤ Real.exp ((G.determination sign j).logarithm j z).re * (2 * ε / Λ) :=
        mul_le_mul_of_nonneg_left cosBound (Real.exp_pos _).le
    _ ≤ (Real.exp (P.referenceLog j u) * Real.exp 1) * (2 * ε / Λ) :=
        mul_le_mul_of_nonneg_right expBound (by positivity)
    _ = _ := by unfold FreePath.joinCost FreePath.scale; ring

#print axioms later_cost_at_rejoined_collar
#print axioms own_cost_at_rejoined_collar

end Hilbert16.CleanRoom

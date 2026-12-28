import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastCentralPassage.RealPoint
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.Weighted.Pending.FastImaginarySegment
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

private def mixedFastOverlapLine (t : ℝ) (z : ℂ) : ℂ := ⟨z.re, t * z.im⟩

private def mixedFastOverlapSpace {n : ℕ} (t : ℝ) (z : ComplexSpace n) : ComplexSpace n :=
  fun j => mixedFastOverlapLine t (z j)

private def mixedFastOverlapPoint {S : MixedSpec} (t : ℝ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) : (ℂ × ℂ) × MixedCoefficientPoint S :=
  ((mixedFastOverlapLine t q.1.1, mixedFastOverlapLine t q.1.2),
    (mixedFastOverlapSpace t q.2.1,
      (mixedFastOverlapSpace t q.2.2.1,
        (mixedFastOverlapLine t q.2.2.2.1, mixedFastOverlapSpace t q.2.2.2.2))))

private def mixedFastOverlapImagPart {S : MixedSpec}
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) : (ℂ × ℂ) × MixedCoefficientPoint S :=
  (((q.1.1.im : ℂ), (q.1.2.im : ℂ)),
    ((fun j => ((q.2.1 j).im : ℂ)),
      ((fun j => ((q.2.2.1 j).im : ℂ)),
        ((q.2.2.2.1.im : ℂ), (fun j => ((q.2.2.2.2 j).im : ℂ))))))

private theorem mixedFastOverlapLine_sq_norm (t : ℝ) (z : ℂ) :
    ‖mixedFastOverlapLine t z‖ ^ 2 = z.re ^ 2 + t ^ 2 * z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [mixedFastOverlapLine]
  ring

private theorem mixedFastOverlapLine_line (t : ℝ) (z : ℂ) :
    mixedFastOverlapLine t z = mixedFastOverlapLine 0 z +
      (((t : ℂ) * Complex.I) * (z.im : ℂ)) := by
  apply Complex.ext <;> simp [mixedFastOverlapLine, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im] <;> ring

private theorem mixedFastOverlapLine_norm_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) :
    ‖mixedFastOverlapLine t z‖ ≤ ‖z‖ := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [mixedFastOverlapLine_sq_norm, hz]
  nlinarith [sq_nonneg z.im]

private theorem mixedFastOverlapLine_norm_lower {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) :
    t * ‖z‖ ≤ ‖mixedFastOverlapLine t z‖ := by
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  apply (sq_le_sq₀ (mul_nonneg ht.1 (norm_nonneg _)) (norm_nonneg _)).mp
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  rw [mul_pow, mixedFastOverlapLine_sq_norm, hz]
  calc
    t ^ 2 * (z.re ^ 2 + z.im ^ 2) = t ^ 2 * z.re ^ 2 + t ^ 2 * z.im ^ 2 := by ring
    _ ≤ z.re ^ 2 + t ^ 2 * z.im ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right ht2 (sq_nonneg z.re)]
    _ = z.re ^ 2 + t ^ 2 * z.im ^ 2 := rfl

private theorem mixedFastOverlapLine_sub_real (t : ℝ) (z : ℂ) (c : ℝ) :
    mixedFastOverlapLine t z - (c : ℂ) = mixedFastOverlapLine t (z - (c : ℂ)) := by
  apply Complex.ext <;> simp [mixedFastOverlapLine] <;> ring

private theorem mixedFastOverlapSpace_norm_le {n : ℕ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (z : ComplexSpace n) :
    ‖mixedFastOverlapSpace t z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2
  intro j
  calc
    ‖mixedFastOverlapSpace t z j‖ = ‖mixedFastOverlapLine t (z j)‖ := by
      rfl
    _ ≤ ‖z j‖ := mixedFastOverlapLine_norm_le ht (z j)
    _ ≤ ‖z‖ := norm_le_pi_norm z j

private theorem mixedFastOverlapSpace_sub_real {n : ℕ} (t : ℝ)
    (z : ComplexSpace n) (c : Space n) :
    mixedFastOverlapSpace t z - complexify c = mixedFastOverlapSpace t (z - complexify c) := by
  funext j
  simpa [mixedFastOverlapSpace, complexify] using
    mixedFastOverlapLine_sub_real t (z j) (c j)

private theorem mixedFastOverlapPoint_line {S : MixedSpec} (t : ℝ)
    (q : (ℂ × ℂ) × MixedCoefficientPoint S) :
    mixedFastOverlapPoint t q = mixedFastOverlapPoint 0 q +
      (((t : ℂ) * Complex.I) • mixedFastOverlapImagPart q) := by
  ext <;> first
    | exact mixedFastOverlapLine_line t _
    | (funext j; exact mixedFastOverlapLine_line t _)

private theorem mixedFastOverlapOpen_ltOn {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) {f g : X → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    IsOpen (U ∩ {x | f x < g x}) := by
  have hdiff : ContinuousOn (fun x => f x - g x) U := hf.sub hg
  have heq : U ∩ (fun x => f x - g x) ⁻¹' Set.Iio 0 = U ∩ {x | f x < g x} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_setOf_eq]
    constructor <;> rintro ⟨hx, hineq⟩ <;> exact ⟨hx, by linarith⟩
  rw [← heq]
  exact hdiff.isOpen_inter_preimage hU isOpen_Iio

private theorem mixedFastOverlapStraightOpen (T δ : ℝ) :
    IsOpen (mixedFastStraightClocks T δ) := by
  have h1 : IsOpen {p : ℂ × ℂ | T < p.1.re} := isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {p : ℂ × ℂ | ‖p.1‖ < (2 + δ) * p.1.re} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h3 : IsOpen {p : ℂ × ℂ | T < p.2.re} := isOpen_lt continuous_const (by fun_prop)
  have heq : mixedFastStraightClocks T δ =
      {p : ℂ × ℂ | T < p.1.re} ∩ {p | ‖p.1‖ < (2 + δ) * p.1.re} ∩
        {p | T < p.2.re} := by
    ext p
    simp only [mixedFastStraightClocks, Set.mem_setOf_eq, Set.mem_inter_iff]
    tauto
  rw [heq]
  exact (h1.inter h2).inter h3

private theorem mixedFastOverlapPolygonOpen {T K δ : ℝ} (hT : 0 < T) :
    IsOpen (mixedFastPolygonClocks T K δ) := by
  let U : Set (ℂ × ℂ) := {p | 0 < p.1.re}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hlog : ContinuousOn (fun p : ℂ × ℂ => Real.log ‖p.1‖) U := by
    refine Real.continuousOn_log.comp
      ((continuous_norm.comp continuous_fst).continuousOn (s := U)) ?_
    intro p hp
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    change ‖p.1‖ ≠ 0
    rw [norm_ne_zero_iff]
    intro hz
    have hp' : 0 < p.1.re := by simpa [U] using hp
    rw [hz, Complex.zero_re] at hp'
    exact lt_irrefl (0 : ℝ) hp'
  have hlog1 : ContinuousOn (fun p : ℂ × ℂ => K * (Real.log ‖p.1‖ + 1)) U :=
    (hlog.add continuousOn_const).const_mul K
  have hre1 : ContinuousOn (fun p : ℂ × ℂ => p.1.re) U :=
    (Complex.continuous_re.comp continuous_fst).continuousOn
  have hre2 : ContinuousOn (fun p : ℂ × ℂ => p.2.re) U :=
    (Complex.continuous_re.comp continuous_snd).continuousOn
  have hTconst : ContinuousOn (fun _ : ℂ × ℂ => T) U := continuousOn_const
  have hconj : ContinuousOn (fun p : ℂ × ℂ => (p.2 * (starRingEnd ℂ) p.1).re) U := by
    have hstar : Continuous (fun z : ℂ => (starRingEnd ℂ) z) := by
      have heq : (fun z : ℂ => (starRingEnd ℂ) z) = (star : ℂ → ℂ) := by
        funext z
        exact starRingEnd_apply z
      exact heq.symm ▸ continuous_star
    exact (Complex.continuous_re.comp
      (continuous_snd.mul (hstar.comp continuous_fst))).continuousOn
  have hleft : ContinuousOn (fun p : ℂ × ℂ => -δ * (‖p.1‖ + ‖p.2‖)) U :=
    (by fun_prop : Continuous fun p : ℂ × ℂ => -δ * (‖p.1‖ + ‖p.2‖)).continuousOn
  have hprod : ContinuousOn (fun p : ℂ × ℂ => K * (Real.log ‖p.1‖ + 1) * ‖p.2‖) U :=
    hlog1.mul ((continuous_norm.comp continuous_snd).continuousOn (s := U))
  have hright : ContinuousOn
      (fun p : ℂ × ℂ => ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)) U :=
    (by fun_prop : Continuous fun p : ℂ × ℂ => ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)).continuousOn
  let S1 : Set (ℂ × ℂ) := U ∩ {p | T < p.1.re}
  let S2 : Set (ℂ × ℂ) := U ∩ {p | T < p.2.re}
  let S3 : Set (ℂ × ℂ) := U ∩ {p | K * (Real.log ‖p.1‖ + 1) < p.1.re}
  let S4 : Set (ℂ × ℂ) := U ∩ {p | -δ * (‖p.1‖ + ‖p.2‖) < (p.2 * (starRingEnd ℂ) p.1).re}
  let S5 : Set (ℂ × ℂ) := U ∩ {p | K * (Real.log ‖p.1‖ + 1) * ‖p.2‖ <
    ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)}
  have h1 : IsOpen S1 := mixedFastOverlapOpen_ltOn hU hTconst hre1
  have h2 : IsOpen S2 := mixedFastOverlapOpen_ltOn hU hTconst hre2
  have h3 : IsOpen S3 := mixedFastOverlapOpen_ltOn hU hlog1 hre1
  have h4 : IsOpen S4 := mixedFastOverlapOpen_ltOn hU hleft hconj
  have h5 : IsOpen S5 := mixedFastOverlapOpen_ltOn hU hprod hright
  have hopen : IsOpen ((((S1 ∩ S2) ∩ S3) ∩ S4) ∩ S5) :=
    (((h1.inter h2).inter h3).inter h4).inter h5
  have heq : mixedFastPolygonClocks T K δ = (((S1 ∩ S2) ∩ S3) ∩ S4) ∩ S5 := by
    ext p
    simp only [mixedFastPolygonClocks, S1, S2, S3, S4, S5, U,
      Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hp1, hp2, hp3, hp4, hp5⟩
      have hpU : 0 < p.1.re := lt_trans hT hp1
      exact ⟨⟨⟨⟨⟨hpU, hp1⟩, ⟨hpU, hp2⟩⟩, ⟨hpU, hp3⟩⟩, ⟨hpU, hp4⟩⟩, ⟨hpU, hp5⟩⟩
    · rintro ⟨⟨⟨⟨⟨_, hp1⟩, ⟨_, hp2⟩⟩, ⟨_, hp3⟩⟩, ⟨_, hp4⟩⟩, ⟨_, hp5⟩⟩
      exact ⟨hp1, hp2, hp3, hp4, hp5⟩
  rw [heq]
  exact hopen

private theorem mixedFastOverlapBoxOpen (S : MixedSpec) : IsOpen (mixedFastOuterBox S) := by
  unfold mixedFastOuterBox mixedCoefficientBox
  have h1 : IsOpen {x : MixedCoefficientPoint S |
      ‖x.1‖ < 2 * mixedFastPassageAmplitude (mixedRoomData S)} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : MixedCoefficientPoint S |
      ‖x.2.1‖ < 2 * mixedFastPassageAmplitude (mixedRoomData S)} :=
    isOpen_lt (by fun_prop) continuous_const
  have h3 : IsOpen {x : MixedCoefficientPoint S |
      ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < S.stateRadius / 4} :=
    isOpen_lt (by fun_prop) continuous_const
  have h4 : IsOpen {x : MixedCoefficientPoint S |
      ‖x.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have heq : {x : MixedCoefficientPoint S |
      ‖x.1‖ < 2 * mixedFastPassageAmplitude (mixedRoomData S) ∧
      ‖x.2.1‖ < 2 * mixedFastPassageAmplitude (mixedRoomData S) ∧
      ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < S.stateRadius / 4 ∧
      ‖x.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2} =
      {x | ‖x.1‖ < 2 * mixedFastPassageAmplitude (mixedRoomData S)} ∩
        {x | ‖x.2.1‖ < 2 * mixedFastPassageAmplitude (mixedRoomData S)} ∩
        {x | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < S.stateRadius / 4} ∩
        {x | ‖x.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    tauto
  rw [heq]
  exact ((h1.inter h2).inter h3).inter h4

set_option maxHeartbeats 1000000
/- Proof sketch. Fix `q` in the overlap `O := (straight ∩ polygon) ×ˢ box` (open: each clock condition is a strict inequality of
functions continuous where `Re L > T > 0`; the box is open). Write `q = x + I • y` with `x`, `y` the coordinatewise real and
imaginary parts (real vectors embedded). (i) `x + (t I) • y ∈ O` for `t ∈ [0, 1]`: with `s = t²`, `Re` parts are fixed, `|L_s| ≤ |L|`,
`|W_s| ≤ |W|`; straight: `|L_s| ≤ |L| < (2 + δ) Re L`; polygon (b): `log |L_s| ≤ log |L|`; (d): `Re (W_s conj L_s) = Re W Re L + s Im W Im L`
is affine in `s` and `δ (|W_s| + |L_s|)` is concave in `s`, positive at `s = 0` (`Re W Re L > 0`) and `s = 1`; (e): with `K' = K (log |L| + 1)`,
it suffices that `(K' - δ) |W_s| < (Re W + δ) |L_s|`, trivial if `K' ≤ δ`, else square both sides: linear in `s`, true at `s = 0` (from (b))
and `s = 1`; the box: coordinatewise `|Re w + t I Im w| ≤ |w|` (real centres). (ii) For real `s` near `0`, `x + s • y` is a real point
of `O` (`O` open, `x ∈ O` by (i) at `t = 0`), so `f = g` there by `hreal`. Conclude by `eq_of_imaginary_segment` on `O`. -/
/-- The straight and polygon continuations agree on the overlap of their clocks once they agree at its real points.
Source: `08-mixed.tex:297–303`. -/
theorem mixedFast_overlap_agree {S : MixedSpec} {T K δ : ℝ} (hT : 0 < T) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    {f g : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ}
    (hf : AnalyticOnNhd ℂ f (mixedFastStraightClocks T δ ×ˢ mixedFastOuterBox S))
    (hg : AnalyticOnNhd ℂ g (mixedFastPolygonClocks T K δ ×ˢ mixedFastOuterBox S))
    (hreal : ∀ q ∈ (mixedFastStraightClocks T δ ∩ mixedFastPolygonClocks T K δ) ×ˢ mixedFastOuterBox S,
      mixedFastRealPoint q → f q = g q) :
    ∀ q ∈ (mixedFastStraightClocks T δ ∩ mixedFastPolygonClocks T K δ) ×ˢ mixedFastOuterBox S, f q = g q := by
  intro q hq
  let O := (mixedFastStraightClocks T δ ∩ mixedFastPolygonClocks T K δ) ×ˢ mixedFastOuterBox S
  let x := mixedFastOverlapPoint 0 q
  let y := mixedFastOverlapImagPart q
  have hparts : q.1 ∈ mixedFastStraightClocks T δ ∩ mixedFastPolygonClocks T K δ ∧
      q.2 ∈ mixedFastOuterBox S := hq
  have hstraight : T < q.1.1.re ∧ ‖q.1.1‖ < (2 + δ) * q.1.1.re ∧ T < q.1.2.re := by
    simpa [mixedFastStraightClocks] using hparts.1.1
  have hpoly : T < q.1.1.re ∧ T < q.1.2.re ∧
      K * (Real.log ‖q.1.1‖ + 1) < q.1.1.re ∧
      -δ * (‖q.1.1‖ + ‖q.1.2‖) < (q.1.2 * (starRingEnd ℂ) q.1.1).re ∧
      K * (Real.log ‖q.1.1‖ + 1) * ‖q.1.2‖ <
        ‖q.1.1‖ * q.1.2.re + δ * (‖q.1.1‖ + ‖q.1.2‖) := by
    simpa [mixedFastPolygonClocks] using hparts.1.2
  have hbox : ‖q.2.1‖ < 2 * mixedFastPassageAmplitude (mixedRoomData S) ∧
      ‖q.2.2.1‖ < 2 * mixedFastPassageAmplitude (mixedRoomData S) ∧
      ‖q.2.2.2.1 - (S.stateCenter : ℂ)‖ < S.stateRadius / 4 ∧
      ‖q.2.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2 := by
    simpa [mixedFastOuterBox, mixedCoefficientBox] using hparts.2
  let L := q.1.1
  let W := q.1.2
  have hLre : T < L.re := by simpa [L] using hstraight.1
  have hWre : T < W.re := by simpa [L, W] using hstraight.2.2
  have hLpos : 0 < L.re := lt_trans hT hLre
  have hWpos : 0 < W.re := lt_trans hT hWre
  have hclock : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      (mixedFastOverlapPoint t q).1 ∈
        mixedFastStraightClocks T δ ∩ mixedFastPolygonClocks T K δ := by
    intro t ht
    let Lt := mixedFastOverlapLine t L
    let Wt := mixedFastOverlapLine t W
    have hLtRe : Lt.re = L.re := by simp [Lt, mixedFastOverlapLine]
    have hWtRe : Wt.re = W.re := by simp [Wt, mixedFastOverlapLine]
    have hLtNorm : ‖Lt‖ ≤ ‖L‖ := by
      exact mixedFastOverlapLine_norm_le ht L
    have hWtNorm : ‖Wt‖ ≤ ‖W‖ := by
      exact mixedFastOverlapLine_norm_le ht W
    have hLtNormLower : t * ‖L‖ ≤ ‖Lt‖ := mixedFastOverlapLine_norm_lower ht L
    have hWtNormLower : t * ‖W‖ ≤ ‖Wt‖ := mixedFastOverlapLine_norm_lower ht W
    have hLtNe : Lt ≠ 0 := by
      intro hz
      have hre : Lt.re = 0 := by simp [hz]
      linarith [hLtRe]
    have hWtNe : Wt ≠ 0 := by
      intro hz
      have hre : Wt.re = 0 := by simp [hz]
      linarith [hWtRe]
    have hLtPos : 0 < ‖Lt‖ := by
      have hn : ‖Lt‖ ≠ 0 := norm_ne_zero_iff.mpr hLtNe
      exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have hLPos : 0 < ‖L‖ := by
      have hLne : L ≠ 0 := by
        intro hz
        have hre : L.re = 0 := by simp [hz]
        linarith
      have hn : ‖L‖ ≠ 0 := norm_ne_zero_iff.mpr hLne
      exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have hlog : Real.log ‖Lt‖ ≤ Real.log ‖L‖ := Real.log_le_log hLtPos hLtNorm
    have hcrossProd :
        (Wt * (starRingEnd ℂ) Lt).re = W.re * L.re + t ^ 2 * (W.im * L.im) := by
      simp only [Wt, Lt, mixedFastOverlapLine, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    have hcrossProdEnd :
        (W * (starRingEnd ℂ) L).re = W.re * L.re + W.im * L.im := by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hcrossPositive :
        0 < (Wt * (starRingEnd ℂ) Lt).re + δ * (‖Lt‖ + ‖Wt‖) := by
      have hStart : 0 < L.re * W.re := mul_pos hLpos hWpos
      have hEnd : 0 < L.re * W.re + W.im * L.im + δ * (‖L‖ + ‖W‖) := by
        have he := hpoly.2.2.2.1
        rw [hcrossProdEnd] at he
        nlinarith
      have hNormLower : t * (‖L‖ + ‖W‖) ≤ ‖Lt‖ + ‖Wt‖ := by
        nlinarith [hLtNormLower, hWtNormLower]
      have hDeltaLower : δ * (t * (‖L‖ + ‖W‖)) ≤ δ * (‖Lt‖ + ‖Wt‖) :=
        mul_le_mul_of_nonneg_left hNormLower hδ
      rw [hcrossProd]
      by_cases hbd : 0 ≤ W.im * L.im
      · have hbdt : 0 ≤ t ^ 2 * (W.im * L.im) := mul_nonneg (sq_nonneg t) hbd
        have hdeltaNorm : 0 ≤ δ * (‖Lt‖ + ‖Wt‖) :=
          mul_nonneg hδ (add_nonneg (norm_nonneg _) (norm_nonneg _))
        linarith
      · have hbdneg : W.im * L.im < 0 := lt_of_not_ge hbd
        have htSq : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
        have hcompare : 0 ≤ (W.im * L.im) * (t ^ 2 - t) :=
          mul_nonneg_of_nonpos_of_nonpos (le_of_lt hbdneg) (by linarith)
        have hconv : 0 < (1 - t) * (L.re * W.re) +
            t * (L.re * W.re + W.im * L.im + δ * (‖L‖ + ‖W‖)) := by
          by_cases htzero : t = 0
          · simp [htzero, hStart]
          · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htzero)
            have hfirst : 0 ≤ (1 - t) * (L.re * W.re) :=
              mul_nonneg (by linarith [ht.2]) hStart.le
            have hsecond : 0 < t *
                (L.re * W.re + W.im * L.im + δ * (‖L‖ + ‖W‖)) := mul_pos htpos hEnd
            linarith
        have hchord :
            (1 - t) * (L.re * W.re) +
              t * (L.re * W.re + W.im * L.im + δ * (‖L‖ + ‖W‖)) ≤
                W.re * L.re + t ^ 2 * (W.im * L.im) + δ * (t * (‖L‖ + ‖W‖)) := by
          calc
            _ = W.re * L.re + t * (W.im * L.im) + δ * (t * (‖L‖ + ‖W‖)) := by ring
            _ ≤ W.re * L.re + t ^ 2 * (W.im * L.im) + δ * (t * (‖L‖ + ‖W‖)) := by
              linear_combination hcompare
        have hscale : W.re * L.re + t ^ 2 * (W.im * L.im) +
            δ * (t * (‖L‖ + ‖W‖)) ≤
              W.re * L.re + t ^ 2 * (W.im * L.im) + δ * (‖Lt‖ + ‖Wt‖) := by
          calc
            _ = δ * (t * (‖L‖ + ‖W‖)) + (W.re * L.re + t ^ 2 * (W.im * L.im)) := by ring
            _ ≤ δ * (‖Lt‖ + ‖Wt‖) + (W.re * L.re + t ^ 2 * (W.im * L.im)) :=
              add_le_add_left hDeltaLower (W.re * L.re + t ^ 2 * (W.im * L.im))
            _ = W.re * L.re + t ^ 2 * (W.im * L.im) + δ * (‖Lt‖ + ‖Wt‖) := by ring
        exact lt_of_lt_of_le hconv (hchord.trans hscale)
    have hRlt : K * (Real.log ‖L‖ + 1) < L.re := by simpa [L] using hpoly.2.2.1
    let R := K * (Real.log ‖L‖ + 1)
    let A := W.re + δ
    let B := R - δ
    have hApos : 0 < A := by dsimp [A]; linarith [hWpos, hδ]
    have hdecayScaled : B * ‖Wt‖ < A * ‖Lt‖ := by
      by_cases hRδ : R ≤ δ
      · have hBnonpos : B ≤ 0 := by dsimp [B]; linarith
        have hLtRePos : 0 < Lt.re := by rw [hLtRe]; exact hLpos
        have hLtPos' : 0 < ‖Lt‖ := hLtPos
        have hAnonneg : 0 < A := hApos
        have hleft : B * ‖Wt‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hBnonpos (norm_nonneg _)
        have hright : 0 < A * ‖Lt‖ := mul_pos hAnonneg hLtPos'
        linarith
      · have hBpos : 0 < B := by dsimp [B]; linarith
        have hRlt' : R < L.re := hRlt
        have hBzero : B * W.re < A * L.re := by
          have hBmul : B * W.re ≤ R * W.re := by
            dsimp [B]
            have hδW : 0 ≤ δ * W.re := mul_nonneg hδ hWpos.le
            nlinarith only [hδW]
          have hRmul : R * W.re < L.re * W.re := mul_lt_mul_of_pos_right hRlt' hWpos
          have hAmul : L.re * W.re ≤ A * L.re := by
            dsimp [A]
            nlinarith [mul_nonneg hδ hLpos.le]
          exact lt_of_le_of_lt hBmul (hRmul.trans_le hAmul)
        have hBend : B * ‖W‖ < A * ‖L‖ := by
          have he := hpoly.2.2.2.2
          have he' : R * ‖W‖ < ‖L‖ * W.re + δ * (‖L‖ + ‖W‖) := by
            simpa [R] using he
          dsimp [A, B]
          linear_combination he'
        have hD0 : (B * W.re) ^ 2 < (A * L.re) ^ 2 :=
          (sq_lt_sq₀ (mul_nonneg hBpos.le hWpos.le) (mul_nonneg hApos.le hLpos.le)).2 hBzero
        have hD1 : (B * ‖W‖) ^ 2 < (A * ‖L‖) ^ 2 :=
          (sq_lt_sq₀ (mul_nonneg hBpos.le (norm_nonneg _))
            (mul_nonneg hApos.le (norm_nonneg _))).2 hBend
        have hLsq : ‖L‖ ^ 2 = L.re ^ 2 + L.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          ring
        have hWsq : ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          ring
        have hD0' : 0 < A ^ 2 * L.re ^ 2 - B ^ 2 * W.re ^ 2 := by
          nlinarith [hD0]
        have hD1' : 0 < A ^ 2 * (L.re ^ 2 + L.im ^ 2) -
            B ^ 2 * (W.re ^ 2 + W.im ^ 2) := by
          rw [← hLsq, ← hWsq]
          nlinarith [hD1]
        have ht2 : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := by
          constructor
          · exact sq_nonneg t
          · nlinarith only [ht.1, ht.2]
        have hDcombo : 0 <
            (1 - t ^ 2) * (A ^ 2 * L.re ^ 2 - B ^ 2 * W.re ^ 2) +
              t ^ 2 * (A ^ 2 * (L.re ^ 2 + L.im ^ 2) -
                B ^ 2 * (W.re ^ 2 + W.im ^ 2)) := by
          by_cases ht2zero : t ^ 2 = 0
          · simpa [ht2zero] using hD0'
          · by_cases ht2one : t ^ 2 = 1
            · simpa [ht2one] using hD1'
            · have ht2pos : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (Ne.symm ht2zero)
              have ht2lt : t ^ 2 < 1 := lt_of_le_of_ne ht2.2 ht2one
              have hleftpos : 0 < 1 - t ^ 2 := sub_pos.mpr ht2lt
              have hterm0 : 0 < (1 - t ^ 2) *
                  (A ^ 2 * L.re ^ 2 - B ^ 2 * W.re ^ 2) := mul_pos hleftpos hD0'
              have hterm1 : 0 ≤ t ^ 2 *
                  (A ^ 2 * (L.re ^ 2 + L.im ^ 2) - B ^ 2 * (W.re ^ 2 + W.im ^ 2)) :=
                mul_nonneg (sq_nonneg t) hD1'.le
              exact add_pos_of_pos_of_nonneg hterm0 hterm1
        have hDpath : 0 < A ^ 2 * (L.re ^ 2 + t ^ 2 * L.im ^ 2) -
            B ^ 2 * (W.re ^ 2 + t ^ 2 * W.im ^ 2) := by
          calc
            0 < (1 - t ^ 2) * (A ^ 2 * L.re ^ 2 - B ^ 2 * W.re ^ 2) +
                t ^ 2 * (A ^ 2 * (L.re ^ 2 + L.im ^ 2) -
                  B ^ 2 * (W.re ^ 2 + W.im ^ 2)) := hDcombo
            _ = A ^ 2 * (L.re ^ 2 + t ^ 2 * L.im ^ 2) -
                B ^ 2 * (W.re ^ 2 + t ^ 2 * W.im ^ 2) := by ring
        have hsqpath : (B * ‖Wt‖) ^ 2 < (A * ‖Lt‖) ^ 2 := by
          rw [mul_pow, mul_pow, mixedFastOverlapLine_sq_norm, mixedFastOverlapLine_sq_norm]
          linear_combination hDpath
        exact (sq_lt_sq₀ (mul_nonneg hBpos.le (norm_nonneg _))
          (mul_nonneg hApos.le (norm_nonneg _))).mp hsqpath
    have hdecay : R * ‖Wt‖ < ‖Lt‖ * W.re + δ * (‖Lt‖ + ‖Wt‖) := by
      have h := hdecayScaled
      dsimp [A, B] at h
      linear_combination h
    have hKlog : K * (Real.log ‖Lt‖ + 1) ≤ R := by
      dsimp [R]
      exact mul_le_mul_of_nonneg_left (by simpa [add_comm] using add_le_add_right hlog 1) hK
    have hdecay' : K * (Real.log ‖Lt‖ + 1) * ‖Wt‖ <
        ‖Lt‖ * W.re + δ * (‖Lt‖ + ‖Wt‖) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hKlog (norm_nonneg _)) hdecay
    change (Lt, Wt) ∈ mixedFastStraightClocks T δ ∩ mixedFastPolygonClocks T K δ
    constructor
    · change T < Lt.re ∧ ‖Lt‖ < (2 + δ) * Lt.re ∧ T < Wt.re
      refine ⟨?_, ?_, ?_⟩
      · rw [hLtRe]
        exact hstraight.1
      · calc
          ‖Lt‖ ≤ ‖L‖ := hLtNorm
          _ < (2 + δ) * L.re := by simpa [L] using hstraight.2.1
          _ = (2 + δ) * Lt.re := by rw [hLtRe]
      · rw [hWtRe]
        exact hstraight.2.2
    · change T < Lt.re ∧ T < Wt.re ∧
        K * (Real.log ‖Lt‖ + 1) < Lt.re ∧
        -δ * (‖Lt‖ + ‖Wt‖) < (Wt * (starRingEnd ℂ) Lt).re ∧
        K * (Real.log ‖Lt‖ + 1) * ‖Wt‖ <
          ‖Lt‖ * Wt.re + δ * (‖Lt‖ + ‖Wt‖)
      refine ⟨?_, ?_, ?_, ?_, hdecay'⟩
      · rw [hLtRe]
        exact hpoly.1
      · rw [hWtRe]
        exact hpoly.2.1
      · have hlog' := Real.log_le_log hLtPos hLtNorm
        have hK' : K * (Real.log ‖Lt‖ + 1) ≤ K * (Real.log ‖L‖ + 1) :=
          mul_le_mul_of_nonneg_left (by simpa [add_comm] using add_le_add_right hlog' 1) hK
        have hR' : K * (Real.log ‖L‖ + 1) < L.re := by simpa [L] using hpoly.2.2.1
        rw [hLtRe]
        exact lt_of_le_of_lt hK' hR'
      · have := hcrossPositive
        linarith
  have hboxAt : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      (mixedFastOverlapPoint t q).2 ∈ mixedFastOuterBox S := by
    intro t ht
    have hleft := mixedFastOverlapSpace_norm_le ht q.2.1
    have hright := mixedFastOverlapSpace_norm_le ht q.2.2.1
    have hstate :
        ‖mixedFastOverlapLine t q.2.2.2.1 - (S.stateCenter : ℂ)‖ ≤
          ‖q.2.2.2.1 - (S.stateCenter : ℂ)‖ := by
      rw [mixedFastOverlapLine_sub_real]
      exact mixedFastOverlapLine_norm_le ht _
    have hparameter :
        ‖mixedFastOverlapSpace t q.2.2.2.2 - complexify S.parameterCenter‖ ≤
          ‖q.2.2.2.2 - complexify S.parameterCenter‖ := by
      rw [mixedFastOverlapSpace_sub_real]
      exact mixedFastOverlapSpace_norm_le ht _
    change
      ‖mixedFastOverlapSpace t q.2.1‖ < 2 * mixedFastPassageAmplitude (mixedRoomData S) ∧
      ‖mixedFastOverlapSpace t q.2.2.1‖ < 2 * mixedFastPassageAmplitude (mixedRoomData S) ∧
      ‖mixedFastOverlapLine t q.2.2.2.1 - (S.stateCenter : ℂ)‖ < S.stateRadius / 4 ∧
      ‖mixedFastOverlapSpace t q.2.2.2.2 - complexify S.parameterCenter‖ < S.parameterRadius / 2
    exact ⟨lt_of_le_of_lt hleft hbox.1, lt_of_le_of_lt hright hbox.2.1,
      lt_of_le_of_lt hstate hbox.2.2.1, lt_of_le_of_lt hparameter hbox.2.2.2⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + (((t : ℂ) * Complex.I) • y) ∈ O := by
    intro t ht
    rw [show x + (((t : ℂ) * Complex.I) • y) = mixedFastOverlapPoint t q by
      simpa [x, y] using (mixedFastOverlapPoint_line t q).symm]
    change (mixedFastOverlapPoint t q).1 ∈
        mixedFastStraightClocks T δ ∩ mixedFastPolygonClocks T K δ ∧
      (mixedFastOverlapPoint t q).2 ∈ mixedFastOuterBox S
    exact ⟨hclock t ht, hboxAt t ht⟩
  have hO : IsOpen O := by
    dsimp [O]
    exact IsOpen.prod
      ((mixedFastOverlapStraightOpen T δ).inter (mixedFastOverlapPolygonOpen hT))
      (mixedFastOverlapBoxOpen S)
  have hfO : AnalyticOnNhd ℂ f O := hf.mono (by
    intro p hp
    change p.1 ∈ mixedFastStraightClocks T δ ∩ mixedFastPolygonClocks T K δ ∧
      p.2 ∈ mixedFastOuterBox S at hp
    exact ⟨hp.1.1, hp.2⟩)
  have hgO : AnalyticOnNhd ℂ g O := hg.mono (by
    intro p hp
    change p.1 ∈ mixedFastStraightClocks T δ ∩ mixedFastPolygonClocks T K δ ∧
      p.2 ∈ mixedFastOuterBox S at hp
    exact ⟨hp.1.2, hp.2⟩)
  have hrealPath : ∀ s : ℝ, mixedFastRealPoint (x + (s : ℂ) • y) := by
    intro s
    simp [mixedFastRealPoint, x, y, mixedFastOverlapPoint, mixedFastOverlapImagPart,
      mixedFastOverlapSpace, mixedFastOverlapLine, Complex.add_im, Complex.mul_im]
  have hxO : x ∈ O := by
    have h := hseg 0 (by norm_num)
    simpa [x, zero_smul, add_zero] using h
  have hrealEvent : ∀ᶠ s : ℝ in 𝓝 0, f (x + (s : ℂ) • y) = g (x + (s : ℂ) • y) := by
    have hcont : Continuous (fun s : ℝ => x + (s : ℂ) • y) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have h0O : (fun s : ℝ => x + (s : ℂ) • y) 0 ∈ O := by simpa using hxO
    have hevent : ∀ᶠ s : ℝ in 𝓝 0, x + (s : ℂ) • y ∈ O :=
      hcont.continuousAt (hO.mem_nhds h0O)
    filter_upwards [hevent] with s hs
    exact hreal (x + (s : ℂ) • y) hs (hrealPath s)
  have hresult := eq_of_imaginary_segment hO hfO hgO hseg hrealEvent
  have hxy : x + Complex.I • y = q := by
    calc
      x + Complex.I • y = mixedFastOverlapPoint 0 q +
          (((1 : ℝ) : ℂ) * Complex.I) • mixedFastOverlapImagPart q := by simp [x, y]
      _ = mixedFastOverlapPoint 1 q := (mixedFastOverlapPoint_line (1 : ℝ) q).symm
      _ = q := by
        ext <;> simp [mixedFastOverlapPoint, mixedFastOverlapSpace, mixedFastOverlapLine]
  simpa [hxy] using hresult

end Hilbert16.MixedLayers

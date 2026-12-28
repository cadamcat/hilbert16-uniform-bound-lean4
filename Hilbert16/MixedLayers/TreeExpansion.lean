import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.ConvolutionNormBound
import Hilbert16.MixedLayers.Pending.DistanceProduct
import Hilbert16.MixedLayers.Pending.GapActionBound
import Hilbert16.MixedLayers.Pending.MajorantScale
import Hilbert16.MixedLayers.Pending.TreeWeightBound
import Hilbert16.MixedLayers.RoomPos
import Hilbert16.MixedLayers.TreeGeometric
import Hilbert16.MixedLayers.TreeIdentification
import Hilbert16.MixedLayers.TreeMajorant
/-!
# Convergence and identification of the ordered-tree expansion

Each ordered tree contributes its weight times the exponential convolution of
its gap actions. Every event has a fast factor and charges the gaps on one
side of it, so the gap actions grow linearly away from the cheapest gap and
the convolution is at most a geometric constant to the event number over its
factorial. With the factorial-compensated majorants this gives absolute
convergence on small rooms. The sum is the actual kernel output with its
exact free term (`TreeIdentification`).
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The exponential convolution of the gap actions of one ordered tree at real
clocks with admitted slope is at most a geometric constant to the event number
over its factorial: every event has a designated fast factor charging the
gaps on one side, so at most `1 + 2t/a` gap actions are below `t`, and the
segment integrals are bounded by the reciprocal actions off the cheapest gap.
Source: `08-mixed.tex:326–382`. -/
theorem exists_mixedTree_convolution_bound (S : MixedSpec) :
    ∀ (T : OrderedMixedTree S) (L W : ℝ), 0 < L → 0 < W →
      (∀ j, 0 < S.left.rate (W / L) j) → (∀ j, 0 < S.right.rate (W / L) j) →
      (∀ j ∈ S.left.fast, S.fastLower / 2 < S.left.rate (W / L) j) →
      (∀ j ∈ S.right.fast, S.fastLower / 2 < S.right.rate (W / L) j) →
      ‖exponentialConvolution (List.ofFn (fun j => ((T.cost j).1 : ℂ) +
          ((W : ℂ) / (L : ℂ)) * ((T.cost j).2 : ℂ))) (L : ℂ)‖ ≤
        (8 / S.fastLower) ^ T.eventCount / (T.eventCount.factorial : ℝ) := by
  have hfl0 := S.fastLower_positive
  intro T L W hL hW hrl hrr hfl hfr
  obtain ⟨hnn, hadd⟩ := treeGapAction_bounds T hL hW hrl hrr hfl hfr
  have hlist : (List.ofFn fun j => ((T.cost j).1 : ℂ) + ((W : ℂ) / (L : ℂ)) * ((T.cost j).2 : ℂ)) =
      List.ofFn fun j => ((treeGapAction T L W j : ℝ) : ℂ) := by
    congr 1
    funext j
    simp only [treeGapAction]
    push_cast
    ring
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (treeGapAction T L W)
    Finset.univ_nonempty
  have hdist : ∀ j, j ≠ k → S.fastLower / 4 * |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)| ≤
      treeGapAction T L W j := by
    intro j hjk
    have hkj := hk j (Finset.mem_univ j)
    rcases lt_or_gt_of_ne hjk with h | h
    · have h1 := hadd j k h
      have hcast : ((j : ℕ) : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith
    · have h1 := hadd k j h
      have hcast : ((k : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      linarith
  have hdpos : ∀ j, j ≠ k → 0 < S.fastLower / 4 * |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)| := by
    intro j hjk
    have hne : ((j : ℕ) : ℝ) ≠ ((k : ℕ) : ℝ) := by
      intro h
      exact hjk (Fin.ext (by exact_mod_cast h))
    have : 0 < |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    positivity
  have hpos : ∀ j, j ≠ k → 0 < treeGapAction T L W j := fun j hjk =>
    lt_of_lt_of_le (hdpos j hjk) (hdist j hjk)
  rw [hlist]
  calc ‖exponentialConvolution (List.ofFn fun j => ((treeGapAction T L W j : ℝ) : ℂ)) (L : ℂ)‖
      ≤ ∏ j ∈ Finset.univ.erase k, (treeGapAction T L W j)⁻¹ :=
        exponentialConvolution_norm_le_prod T.eventCount (treeGapAction T L W) k hnn hpos hL.le
    _ ≤ ∏ j ∈ Finset.univ.erase k,
          (S.fastLower / 4 * |((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)|)⁻¹ := by
        apply Finset.prod_le_prod₀
        · intro j _; exact inv_nonneg.mpr (hnn j)
        · intro j hj
          have hjk := Finset.ne_of_mem_erase hj
          exact inv_anti₀ (hdpos j hjk) (hdist j hjk)
    _ ≤ (2 / (S.fastLower / 4)) ^ T.eventCount / (T.eventCount.factorial : ℝ) :=
        prod_erase_inv_distance_le T.eventCount k (by positivity)
    _ = (8 / S.fastLower) ^ T.eventCount / (T.eventCount.factorial : ℝ) := by
        congr 2
        field_simp
        ring

theorem norm_complexify_eq' {n : ℕ} (x : Space n) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify x) j

theorem complexify_sub' {n : ℕ} (x y : Space n) : complexify x - complexify y = complexify (x - y) := by
  funext j
  simp [complexify]

/-- On small rooms the ordered-tree terms of every admitted real point are
absolutely summable: weight Cauchy bound, convolution bound, and the
factorial-compensated majorants with the amplitude room enlarged to absorb the
convolution constant. Source: `08-mixed.tex:326–382`. -/
theorem exists_mixedTree_summable : ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : MixedSpec, ∃ amplitude₁ inputRadius₁ parameterRadius₁ : ℝ,
      κ (mixedRoomData S) ≤ amplitude₁ ∧ κ (mixedRoomData S) ≤ inputRadius₁ ∧
      κ (mixedRoomData S) ≤ parameterRadius₁ ∧
      0 < amplitude₁ ∧ 16 * amplitude₁ < S.profileRadius ∧
      0 < inputRadius₁ ∧ 16 * inputRadius₁ < S.stateRadius ∧
      0 < parameterRadius₁ ∧ 16 * parameterRadius₁ < S.parameterRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
        C.amplitude ≤ amplitude₁ → C.inputRadius ≤ inputRadius₁ →
        C.parameterSlack ≤ parameterRadius₁ → ∀ x ∈ K.domain,
        let (L, W, _, _, _, _) := C.layout x
        Summable (fun T : OrderedMixedTree S => T.term (L : ℂ) (W : ℂ) (mixedKernelPoint C x)) := by
  obtain ⟨a₁f, ρ₁f, hpos, hsum'⟩ := exists_summable_mixedTreeMajorant
  let lf : MixedRoomData → ℝ := fun D => max 1 ((8 / D.fastLower) / (1 + 4 / D.fastLower))
  let Af : MixedRoomData → ℝ := fun D => min (a₁f D / lf D) (D.profileRadius / 32)
  let If : MixedRoomData → ℝ := fun D => min (ρ₁f D) (D.stateRadius / 32)
  let Pf : MixedRoomData → ℝ := fun D => D.parameterRadius / 32
  refine ⟨fun D => roomPos (min (min (Af D) (If D)) (Pf D)), fun D => roomPos_pos _,
    fun S => ?_⟩
  have hconv := exists_mixedTree_convolution_bound S
  have hsum := hsum' S
  obtain ⟨ha₁, hρ₁⟩ := hpos (mixedRoomData S)
  set a₁ := a₁f (mixedRoomData S)
  set ρ₁ := ρ₁f (mixedRoomData S)
  set G := 8 / S.fastLower with hG_def
  have hG : 0 < G := by have := S.fastLower_positive; positivity
  have hR := S.profileRadius_positive
  have hrs := S.stateRadius_positive
  have hpR := S.parameterRadius_positive
  have hfl := S.fastLower_positive
  set κ := 1 + 4 / S.fastLower with hκ_def
  have hκ : 0 < κ := by positivity
  set l := max 1 (G / κ) with hl_def
  have hl1 : 1 ≤ l := le_max_left _ _
  have hl0 : 0 < l := lt_of_lt_of_le one_pos hl1
  set A := min (a₁ / l) (S.profileRadius / 32) with hA_def
  set I := min ρ₁ (S.stateRadius / 32) with hI_def
  set P := S.parameterRadius / 32 with hP_def
  have hA : 0 < A := by positivity
  have hI : 0 < I := by positivity
  have hP : 0 < P := by positivity
  have hA16 : 16 * A < S.profileRadius := by
    have := min_le_right (a₁ / l) (S.profileRadius / 32); linarith
  have hI16 : 16 * I < S.stateRadius := by
    have := min_le_right ρ₁ (S.stateRadius / 32); linarith
  have hP16 : 16 * P < S.parameterRadius := by rw [hP_def]; linarith
  have hκS : roomPos (min (min (Af (mixedRoomData S)) (If (mixedRoomData S)))
      (Pf (mixedRoomData S))) = min (min A I) P := by
    show roomPos (min (min A I) P) = min (min A I) P
    exact roomPos_of_pos (lt_min (lt_min hA hI) hP)
  refine ⟨A, I, P, ?_, ?_, ?_, hA, hA16, hI, hI16, hP, hP16, ?_⟩
  · show roomPos _ ≤ A
    rw [hκS]; exact (min_le_left _ _).trans (min_le_left _ _)
  · show roomPos _ ≤ I
    rw [hκS]; exact (min_le_left _ _).trans (min_le_right _ _)
  · show roomPos _ ≤ P
    rw [hκS]; exact min_le_right _ _
  intro a K C hCA hCI hCP x hx
  have hadm := (C.admitted x).mp hx
  have hadm' : 0 < (C.layout x).1 ∧ 0 < (C.layout x).2.1 ∧
      (S.damped = false → (C.layout x).2.1 / (C.layout x).1 < C.maxSlope) ∧
      (∀ j, 0 < S.left.rate ((C.layout x).2.1 / (C.layout x).1) j) ∧
      (∀ j, 0 < S.right.rate ((C.layout x).2.1 / (C.layout x).1) j) ∧
      (∀ j ∈ S.left.fast, S.fastLower / 2 < S.left.rate ((C.layout x).2.1 / (C.layout x).1) j) ∧
      (∀ j ∈ S.right.fast, S.fastLower / 2 < S.right.rate ((C.layout x).2.1 / (C.layout x).1) j) ∧
      ‖(C.layout x).2.2.1‖ < C.amplitude ∧ ‖(C.layout x).2.2.2.1‖ < C.amplitude ∧
      |(C.layout x).2.2.2.2.1 - S.stateCenter| < C.inputRadius ∧
      ‖(C.layout x).2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack := hadm
  rcases hlay : C.layout x with ⟨L, W, e, d, z, η⟩
  rw [hlay] at hadm'
  obtain ⟨hL, hW, -, hrl, hrr, hfl', hfr', he, hd, hz, hη⟩ := hadm'
  simp only [hlay]
  have hpt : mixedKernelPoint C x ∈ mixedCoefficientBox S (4 * A) (4 * I) (4 * P) := by
    simp only [mixedKernelPoint, hlay, mixedCoefficientBox, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [norm_complexify_eq']; linarith
    · rw [norm_complexify_eq']; linarith
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith
    · rw [complexify_sub', norm_complexify_eq']; linarith
  obtain ⟨hs, -⟩ := hsum (l * A) I (by positivity)
    (by rw [hA_def]; calc l * min (a₁ / l) (S.profileRadius / 32) ≤ l * (a₁ / l) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hl0.le
        _ = a₁ := by field_simp)
    hI.le (min_le_left _ _)
  refine Summable.of_norm_bounded hs (fun T => ?_)
  unfold OrderedMixedTree.term
  rw [norm_mul]
  have hw := mixedTree_weight_le_majorant S hA hA16 hI hI16 hP hP16 T _ hpt
  have hc := hconv T L W hL hW hrl hrr hfl' hfr'
  have hκr : 0 < κ ^ T.eventCount := pow_pos hκ _
  have hfac : (0 : ℝ) < T.eventCount.factorial := by exact_mod_cast Nat.factorial_pos _
  have hscale := mixedTreeMajorant_mul_pow_le S hA.le hI.le hl1 T
  have hGl : G ^ T.eventCount ≤ l ^ T.eventCount * κ ^ T.eventCount := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ hG.le
    have : G / κ ≤ l := le_max_right _ _
    rw [div_le_iff₀ hκ] at this
    linarith
  have hwn : ‖T.weight (mixedKernelPoint C x)‖ ≤
      mixedTreeMajorant S A I T / κ ^ T.eventCount := by
    rw [le_div_iff₀ hκr]; exact hw
  have hm0 := mixedTreeMajorant_nonneg S hA.le hI.le T
  calc ‖T.weight (mixedKernelPoint C x)‖ * ‖exponentialConvolution _ _‖
      ≤ (mixedTreeMajorant S A I T / κ ^ T.eventCount) *
          (G ^ T.eventCount / (T.eventCount.factorial : ℝ)) :=
        mul_le_mul hwn hc (norm_nonneg _) (by positivity)
    _ ≤ (mixedTreeMajorant S A I T / κ ^ T.eventCount) *
          (l ^ T.eventCount * κ ^ T.eventCount / (T.eventCount.factorial : ℝ)) := by
        gcongr
    _ = mixedTreeMajorant S A I T * l ^ T.eventCount / (T.eventCount.factorial : ℝ) := by
        field_simp
    _ ≤ mixedTreeMajorant S (l * A) I T / (T.eventCount.factorial : ℝ) := by
        gcongr

end Hilbert16.MixedLayers

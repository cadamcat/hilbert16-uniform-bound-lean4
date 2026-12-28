import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
/-!
# Relative motion of the leading scale
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

/-- The triangular scale iteration is stable at a node once all later nodes have been
processed: after `r` steps the entries at indices `≥ m - r` no longer change. -/
private theorem leadScale_flagScaleStep_iterate_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    ∀ r : ℕ, ∀ i : Fin m, m - r ≤ i.val →
      (flagScaleStep F B X)^[r + 1] 0 i = (flagScaleStep F B X)^[r] 0 i := by
  intro r
  induction r with
  | zero =>
      intro i hi
      omega
  | succ r ih =>
      intro i hi
      let T := flagScaleStep F B X
      have hleft : (T^[r + 1 + 1] 0) i = T (T^[r + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (r + 1) 0) i
      have hright : (T^[r + 1] 0) i = T (T^[r] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T r 0) i
      rw [hleft, hright]
      change flagScaleStep F B X (T^[r + 1] 0) i =
        flagScaleStep F B X (T^[r] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro q _
        by_cases hqi : q ≤ i
        · have hzero := F.triangular i q hqi
          simp [hzero]
        · have hiq : i < q := lt_of_not_ge hqi
          have hq : m - r ≤ q.val := by
            have hval : i.val < q.val := by
              simpa only [Fin.lt_def] using hiq
            omega
          rw [ih q hq]

/-- The triangular scale vector is a fixed point of one triangular step. -/
private theorem leadScale_flagScaleVector_fixed (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  have hstable : ∀ i : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 i = (flagScaleStep F B X)^[m] 0 i := by
    intro i
    exact leadScale_flagScaleStep_iterate_stable F B X m i (by omega)
  funext i
  simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable i

/-- At a dependent node the triangular scale vector satisfies its defining exponential
identity. -/
private theorem leadScale_flagScaleVector_dependent (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ q, (F.coefficient i q : ℂ) * flagScaleVector F B X q + B i) := by
  have h := congrFun (leadScale_flagScaleVector_fixed F B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

/-- Entries of a tuple before its first index vanish. -/
private lemma leadScale_flagFirstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ}
    (hl : l < m) (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex, dite_eq_left hex]
  rw [hfind] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

/- Proof sketch. As `layerLeadScale_motion` (Pending/LeadScaleMotion.lean): `i := layerLeadNode A` is dependent
(`(layerPrimary A).primary_logs`), `Z_i = exp (∑_l F_il Z_l + B_i)` with `F_il ≠ 0` only for `l ≥ layerInverseIndex A ≥ j`,
so `Z_i x = Z_i x₀ * exp w`, `‖w‖ ≤ Cs ε` with `Cs := 1 + ∑ l, |F.coefficient i l|`, and `‖exp w - 1‖ ≤ 2 ‖w‖` for
`‖w‖ ≤ 1` (`Complex.norm_exp_sub_one_le`). Take `C₁ := 2 * Cs`. -/
/-- Before the first index of the inverse leading clock, the leading scale moves relatively by at most `C₁ ε`
when the scales from node `j` on and the backgrounds move by `ε ≤ 1 / C₁`. -/
theorem layerLeadScale_motion_rel {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D)
    (E : FlagChartExtension D) (j : ℕ) (hσ : j ≤ layerInverseIndex A) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (ε : ℝ) (x₀ x : ComplexSpace (n + k)), 0 ≤ ε → ε * C₁ ≤ 1 →
      (∀ l, ‖E.background (complexOrdinaryPart x) l - E.background (complexOrdinaryPart x₀) l‖ ≤ ε) →
      (∀ l : Fin m, j ≤ l.val → ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε) →
      ‖flagScales E x (layerLeadNode A) - flagScales E x₀ (layerLeadNode A)‖ ≤
        C₁ * ε * ‖flagScales E x₀ (layerLeadNode A)‖ := by
  classical
  let i : Fin m := layerLeadNode A
  let Cs : ℝ := 1 + ∑ l, |F.coefficient i l|
  have hrow_nonneg : 0 ≤ ∑ l, |F.coefficient i l| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCs_pos : 0 < Cs := by
    dsimp [Cs]
    linarith
  refine ⟨2 * Cs, by positivity, ?_⟩
  intro ε x₀ x hε hεC hB hZ
  have hcoeff_pos : 0 < (layerPrimary A).coefficient (layerLeadNode A) :=
    ((layerPrimary A).positive_leading.choose_spec).1
  have hdep : i ∉ Set.range F.freeNode := by
    dsimp [i]
    exact (layerPrimary A).primary_logs _ (ne_of_gt hcoeff_pos)
  let H : ComplexSpace (n + k) → ℂ := fun y =>
    ∑ l, (F.coefficient i l : ℂ) * flagScales E y l +
      E.background (complexOrdinaryPart y) i
  have hZi : flagScales E x i = Complex.exp (H x) := by
    have h := leadScale_flagScaleVector_dependent F (E.background (complexOrdinaryPart x))
      (complexFreePart x) (i := i) hdep
    simpa [flagScales, H] using h
  have hZi₀ : flagScales E x₀ i = Complex.exp (H x₀) := by
    have h := leadScale_flagScaleVector_dependent F (E.background (complexOrdinaryPart x₀))
      (complexFreePart x₀) (i := i) hdep
    simpa [flagScales, H] using h
  have hHdiff : H x - H x₀ =
      (∑ l, (F.coefficient i l : ℂ) * (flagScales E x l - flagScales E x₀ l)) +
        (E.background (complexOrdinaryPart x) i -
          E.background (complexOrdinaryPart x₀) i) := by
    dsimp [H]
    have hsplit :
        (∑ l, (F.coefficient i l : ℂ) * flagScales E x l) +
          E.background (complexOrdinaryPart x) i -
            ((∑ l, (F.coefficient i l : ℂ) * flagScales E x₀ l) +
              E.background (complexOrdinaryPart x₀) i) =
          ((∑ l, (F.coefficient i l : ℂ) * flagScales E x l) -
            (∑ l, (F.coefficient i l : ℂ) * flagScales E x₀ l)) +
              (E.background (complexOrdinaryPart x) i -
                E.background (complexOrdinaryPart x₀) i) := by abel
    rw [hsplit, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hrow :
      ‖∑ l, (F.coefficient i l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ ≤
        (∑ l, |F.coefficient i l|) * ε := by
    calc
      ‖∑ l, (F.coefficient i l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ ≤
          ∑ l, ‖(F.coefficient i l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ l, |F.coefficient i l| * ε := by
          apply Finset.sum_le_sum
          intro l _
          by_cases hl : j ≤ l.val
          · calc
              ‖(F.coefficient i l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ =
                  |F.coefficient i l| * ‖flagScales E x l - flagScales E x₀ l‖ := by
                    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ |F.coefficient i l| * ε :=
                  mul_le_mul_of_nonneg_left (hZ l hl) (abs_nonneg _)
          · have hlt : l.val < j := lt_of_not_ge hl
            have hσ' : j ≤ flagFirstIndex (F.coefficient i) := by
              simpa [i, layerInverseIndex] using hσ
            have hltν : l.val < flagFirstIndex (F.coefficient i) := lt_of_lt_of_le hlt hσ'
            have hzero : F.coefficient i l = 0 :=
              leadScale_flagFirstIndex_zero_of_lt l.isLt hltν
            simp [hzero]
      _ = (∑ l, |F.coefficient i l|) * ε := by rw [Finset.sum_mul]
  have hH : ‖H x - H x₀‖ ≤ Cs * ε := by
    rw [hHdiff]
    calc
      ‖(∑ l, (F.coefficient i l : ℂ) * (flagScales E x l - flagScales E x₀ l)) +
          (E.background (complexOrdinaryPart x) i -
            E.background (complexOrdinaryPart x₀) i)‖ ≤
          ‖∑ l, (F.coefficient i l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ +
            ‖E.background (complexOrdinaryPart x) i -
              E.background (complexOrdinaryPart x₀) i‖ := norm_add_le _ _
      _ ≤ (∑ l, |F.coefficient i l|) * ε + ε := add_le_add hrow (hB i)
      _ = Cs * ε := by
          dsimp [Cs]
          ring
  have hεCs : Cs * ε ≤ 1 := by
    have hmul : Cs * ε ≤ (2 * Cs) * ε :=
      mul_le_mul_of_nonneg_right (by linarith [hCs_pos]) hε
    rw [show (2 * Cs) * ε = ε * (2 * Cs) by ring] at hmul
    exact le_trans hmul hεC
  have hH1 : ‖H x - H x₀‖ ≤ 1 := le_trans hH hεCs
  have hExp := Complex.norm_exp_sub_one_le hH1
  have hdiff : flagScales E x i - flagScales E x₀ i =
      flagScales E x₀ i * (Complex.exp (H x - H x₀) - 1) := by
    rw [hZi, hZi₀]
    have hsum : H x = H x₀ + (H x - H x₀) := by ring
    nth_rewrite 1 [hsum]
    rw [Complex.exp_add]
    ring
  calc
    ‖flagScales E x (layerLeadNode A) - flagScales E x₀ (layerLeadNode A)‖ =
        ‖flagScales E x₀ i‖ * ‖Complex.exp (H x - H x₀) - 1‖ := by
          rw [show layerLeadNode A = i from rfl, hdiff, norm_mul]
    _ ≤ ‖flagScales E x₀ i‖ * (2 * ‖H x - H x₀‖) :=
        mul_le_mul_of_nonneg_left hExp (norm_nonneg _)
    _ ≤ ‖flagScales E x₀ i‖ * (2 * (Cs * ε)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left hH (by norm_num)
    _ = (2 * Cs) * ε * ‖flagScales E x₀ (layerLeadNode A)‖ := by
        rw [show i = layerLeadNode A from rfl]
        ring

end Hilbert16.OneRateLayers

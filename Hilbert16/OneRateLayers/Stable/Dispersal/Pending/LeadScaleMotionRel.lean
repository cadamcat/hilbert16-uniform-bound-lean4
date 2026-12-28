import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.LeadScaleMotionRel
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
/-!
# Relative motion of the leading scale

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

private theorem stableScaleStep_iterate_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B X)^[d + 1] 0 i = (flagScaleStep F B X)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      omega
  | succ d ih =>
      intro i hi
      let T := flagScaleStep F B X
      have hleft : (T^[d + 1 + 1] 0) i = T (T^[d + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = T (T^[d] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      change flagScaleStep F B X (T^[d + 1] 0) i =
        flagScaleStep F B X (T^[d] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · have hzero := F.triangular i j hji
          simp [hzero]
        · have hij : i < j := lt_of_not_ge hji
          have hdj : m - d ≤ j.val := by
            have hval : i.val < j.val := by
              simpa only [Fin.lt_def] using hij
            omega
          rw [ih j hdj]

private theorem stableScaleVector_dependent (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B X j + B i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 j = (flagScaleStep F B X)^[m] 0 j := by
    intro j
    exact stableScaleStep_iterate_stable F B X m j (by omega)
  have hfixed : flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dite_eq_right hi] using hcoord.symm

private theorem stableInverseRow_zero_before {C : StableCertificate K S}
    (A : PrimitiveFlagMap (.stable S C) D) (l : Fin m)
    (hl : l.val < stableInverseIndex A) : F.coefficient (stableLeadNode A) l = 0 := by
  classical
  by_contra hne
  let ν : Space m := F.coefficient (stableLeadNode A)
  have hex : ∃ r : ℕ, ∃ hr : r < m, ν ⟨r, hr⟩ ≠ 0 := ⟨l.val, l.isLt, hne⟩
  have hfind : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex, dif_pos hex]
  have hlt : l.val < Nat.find hex := by
    simpa [stableInverseIndex, ν, hfind] using hl
  exact Nat.find_min hex hlt ⟨l.isLt, hne⟩

/- Proof sketch. As `stableLeadScale_motion` (Pending/LeadScaleMotion.lean): `i := stableLeadNode A` is dependent
(`(stablePrimary A).primary_logs`), `Z_i = exp (∑_l F_il Z_l + B_i)` with `F_il ≠ 0` only for `l ≥ stableInverseIndex A ≥ j`,
so `Z_i x = Z_i x₀ * exp w`, `‖w‖ ≤ Cs ε` with `Cs := 1 + ∑ l, |F.coefficient i l|`, and `‖exp w - 1‖ ≤ 2 ‖w‖` for
`‖w‖ ≤ 1` (`Complex.norm_exp_sub_one_le`). Take `C₁ := 2 * Cs`. -/
/-- Before the first index of the inverse leading clock, the leading scale moves relatively by at most `C₁ ε`
when the scales from node `j` on and the backgrounds move by `ε ≤ 1 / C₁`. -/
theorem stableLeadScale_motion_rel {C : StableCertificate K S} (A : PrimitiveFlagMap (.stable S C) D)
    (E : FlagChartExtension D) (j : ℕ) (hσ : j ≤ stableInverseIndex A) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (ε : ℝ) (x₀ x : ComplexSpace (n + k)), 0 ≤ ε → ε * C₁ ≤ 1 →
      (∀ l, ‖E.background (complexOrdinaryPart x) l - E.background (complexOrdinaryPart x₀) l‖ ≤ ε) →
      (∀ l : Fin m, j ≤ l.val → ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε) →
      ‖flagScales E x (stableLeadNode A) - flagScales E x₀ (stableLeadNode A)‖ ≤
        C₁ * ε * ‖flagScales E x₀ (stableLeadNode A)‖ := by
  let i := stableLeadNode A
  let Cs : ℝ := 1 + ∑ l : Fin m, |F.coefficient i l|
  let C₁ : ℝ := 2 * Cs
  refine ⟨C₁, ?_, ?_⟩
  · dsimp [C₁, Cs]
    have hsum : 0 ≤ ∑ l : Fin m, |F.coefficient i l| := Finset.sum_nonneg fun l _ => abs_nonneg _
    linarith
  · intro ε x₀ x hε hsmall hbackground hscale
    have hCs : 0 ≤ Cs := by
      dsimp [Cs]
      positivity
    have hCs_pos : 0 < Cs := by
      dsimp [Cs]
      have hsum : 0 ≤ ∑ l : Fin m, |F.coefficient i l| := Finset.sum_nonneg fun l _ => abs_nonneg _
      linarith
    have hεCs : Cs * ε ≤ 1 := by
      dsimp [C₁] at hsmall
      nlinarith [hsmall]
    have hdep : i ∉ Set.range F.freeNode := by
      dsimp [i]
      exact (stablePrimary A).primary_logs (stableLeadNode A) (stableLeadCoeff_pos A).ne'
    have hdep_x : flagScales E x i = Complex.exp
        (∑ l : Fin m, (F.coefficient i l : ℂ) * flagScales E x l +
          E.background (complexOrdinaryPart x) i) := by
      simpa [flagScales] using stableScaleVector_dependent F
        (E.background (complexOrdinaryPart x)) (complexFreePart x) hdep
    have hdep_x₀ : flagScales E x₀ i = Complex.exp
        (∑ l : Fin m, (F.coefficient i l : ℂ) * flagScales E x₀ l +
          E.background (complexOrdinaryPart x₀) i) := by
      simpa [flagScales] using stableScaleVector_dependent F
        (E.background (complexOrdinaryPart x₀)) (complexFreePart x₀) hdep
    let w : ℂ :=
      ∑ l : Fin m, (F.coefficient i l : ℂ) * (flagScales E x l - flagScales E x₀ l) +
        (E.background (complexOrdinaryPart x) i - E.background (complexOrdinaryPart x₀) i)
    have hw : ‖w‖ ≤ Cs * ε := by
      have hsum : ‖∑ l : Fin m,
          (F.coefficient i l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ ≤
          (∑ l : Fin m, |F.coefficient i l|) * ε := by
        calc
          _ ≤ ∑ l : Fin m,
              ‖(F.coefficient i l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ :=
                norm_sum_le _ _
          _ ≤ ∑ l : Fin m, |F.coefficient i l| * ε := by
                apply Finset.sum_le_sum
                intro l _
                by_cases hl : j ≤ l.val
                · rw [norm_mul, Complex.norm_real]
                  exact mul_le_mul_of_nonneg_left (hscale l hl) (abs_nonneg _)
                · have hzero : F.coefficient i l = 0 :=
                    stableInverseRow_zero_before A l
                      (lt_of_lt_of_le (Nat.lt_of_not_ge hl) hσ)
                  simp [hzero]
          _ = (∑ l : Fin m, |F.coefficient i l|) * ε := by rw [Finset.sum_mul]
      have hbg := hbackground i
      calc
        ‖w‖ ≤ ‖∑ l : Fin m,
            (F.coefficient i l : ℂ) * (flagScales E x l - flagScales E x₀ l)‖ +
              ‖E.background (complexOrdinaryPart x) i -
                E.background (complexOrdinaryPart x₀) i‖ := norm_add_le _ _
        _ ≤ (∑ l : Fin m, |F.coefficient i l|) * ε + ε := add_le_add hsum hbg
        _ = Cs * ε := by simp [Cs]; ring
    have hw_one : ‖w‖ ≤ 1 := hw.trans hεCs
    have hexp : ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le hw_one
    have harg :
        (∑ l : Fin m, (F.coefficient i l : ℂ) * flagScales E x l +
            E.background (complexOrdinaryPart x) i) =
          (∑ l : Fin m, (F.coefficient i l : ℂ) * flagScales E x₀ l +
            E.background (complexOrdinaryPart x₀) i) + w := by
      dsimp [w]
      have hsumarg :
          (∑ l : Fin m, (F.coefficient i l : ℂ) * flagScales E x l) =
            (∑ l : Fin m, (F.coefficient i l : ℂ) * flagScales E x₀ l) +
              ∑ l : Fin m, (F.coefficient i l : ℂ) *
                (flagScales E x l - flagScales E x₀ l) := by
        calc
          _ = ∑ l : Fin m, ((F.coefficient i l : ℂ) * flagScales E x₀ l +
              (F.coefficient i l : ℂ) * (flagScales E x l - flagScales E x₀ l)) := by
                apply Finset.sum_congr rfl
                intro l _
                ring
          _ = _ := Finset.sum_add_distrib
      rw [hsumarg]
      ring
    have hmove : flagScales E x i = flagScales E x₀ i * Complex.exp w := by
      rw [hdep_x, hdep_x₀, harg, Complex.exp_add]
    calc
      ‖flagScales E x i - flagScales E x₀ i‖ =
          ‖flagScales E x₀ i * (Complex.exp w - 1)‖ := by rw [hmove]; ring_nf
      _ = ‖flagScales E x₀ i‖ * ‖Complex.exp w - 1‖ := norm_mul _ _
      _ ≤ ‖flagScales E x₀ i‖ * (2 * ‖w‖) :=
        mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ ≤ ‖flagScales E x₀ i‖ * (2 * (Cs * ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by norm_num)) (norm_nonneg _)
      _ = C₁ * ε * ‖flagScales E x₀ i‖ := by dsimp [C₁]; ring

end Hilbert16.OneRateLayers

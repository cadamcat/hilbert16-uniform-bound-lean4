import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.Pending.SmallRecipeAnalytic
import Hilbert16.MixedLayers.Pending.SmallRecipeSummable
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.FlagBackgroundGerm
import Hilbert16.OneRateLayers.Pending.PrimaryFormalUnit
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.TaylorGerm
/-!
# Admissibility of the small-slope recipe
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- Every monomial of the separated recipe has detuning slope equal to the recipe slope `c₀`. -/
private theorem mixedSmall_monomial_slope {S : MixedSpec} (c₀ : ℝ) (i : MixedSeparatedIndex S c₀) :
    (mixedSeparatedMonomial c₀ i).slope = c₀ := by
  rcases i with _ | ⟨ν, B, l, e⟩ <;> rfl

/-- The derivative shifts of a monomial keep its detuning slope. -/
private theorem mixedSmall_monomialShift_slope (μ : MixedMonomial) (j : ℕ) :
    (mixedMonomialShift μ j).slope = μ.slope := by
  unfold mixedMonomialShift
  split <;> rfl

/-- The constant flag array with value `0` is zero. -/
private theorem mixedSmall_flagConstant_zero {m n : ℕ} {b : Space n} :
    flagConstant m (b := b) (fun _ => (0 : ℂ)) = 0 := by
  rw [flagConstant, ordinaryGermAt, dif_pos analyticAt_const]
  have hz : (ComplexOrdinaryGerm.ofFun (fun _ : Space n => (0 : ℂ))
      (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => (0 : ℂ)) b) :
      ComplexOrdinaryGerm b) = 0 := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => rfl)
  rw [hz, map_zero]

/-- Every ambient jet of the separated recipe at slope `0` has all monomials of slope `0`. -/
private theorem mixedSmall_jet_slope {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (word : List (Fin a)) (sign : Bool) (p : ℕ) :
    ((mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)).monomial sign p).slope = 0 := by
  induction word generalizing p with
  | nil =>
      simp only [mixedRecipeJet, mixedSeparatedRecipe]
      split_ifs <;> exact mixedSmall_monomial_slope 0 _
  | cons j rest ih =>
      simp only [mixedRecipeJet, mixedRecipeDerivative, mixedSmall_monomialShift_slope]
      exact ih (p / 11)

/-- The second clock of a mixed substitution is a formal unit when it is primary, by the primary formal
unit lemma `primary_formalClock_unit` (`OneRateLayers/Pending/PrimaryFormalUnit.lean`). -/
private theorem mixedSmall_second_clock_unit {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
    (A : PrimitiveFlagMap (.mixed S C) D) : IsUnit (formalClock D (A.clockExpression 1)) := by
  have hprimary : (A.clockExpression 1).IsPrimary := A.large_clock_regime.2.1
  obtain ⟨r, hr⟩ : ∃ r, A.clockExpression 1 = .primary r := by
    cases h : A.clockExpression 1 with
    | primary r => exact ⟨r, rfl⟩
    | ordinary value => simp [h, ClockExpression.IsPrimary] at hprimary
  rw [hr]
  simpa [hr] using (primary_formalClock_unit A 1 hr).1

/-- Every detuning inverse in the ambient jet of the separated recipe at slope `0` is a unit.
Source: `08-mixed.tex:1138–1152,1166–1183`. -/
private theorem mixedSmall_jet_detuning_unit {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b} {C : MixedCertificate K S}
    (A : PrimitiveFlagMap (.mixed S C) D) (word : List (Fin a)) :
    ∀ sign p, ((mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)).monomial sign p).inverseDetuningPower ≠ 0 →
      IsUnit (formalDetuning A ((mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)).monomial sign p).slope) := by
  intro sign p _
  rw [mixedSmall_jet_slope C word sign p]
  have hzero : formalDetuning A 0 = formalClock D (A.clockExpression 1) := by
    simp [formalDetuning, mixedSmall_flagConstant_zero]
  rw [hzero]
  exact mixedSmall_second_clock_unit A

/- Proof sketch. As `mixedSeparatedRecipe_admissible` (Pending/SeparatedAdmissible.lean) at slope `0`, by induction on
`word`. The detuning is `W` itself (`H = W - 0 · L`), a primary clock with leading node later than that of `L`
(`hreg : reg.order = .lt`), so `formalDetuning` is `formalClock D (A.clockExpression 1)`, a unit. (1) `analytic`: tree sums of
weights times residue coefficients at the kernel point; for a fixed term `(A, B, l, e)` only gaps of main cost `A` and slope `B`
contribute, and the trees are summed normally against `majorant` (each event carries a fast factor of rate `≥ fastLower` at
slope `0` — `S.fast_rates` with `slopeLimit = 0` in the undamped case, constant rates in the damped case — so the sorted-cost
bound applies at slope `0`; the residue coefficients are bounded by `K^{(A,B)} K_*^{r+1}/r! ρ^{-e}`: the unequal-`A` factors
keep the lattice gap of the finitely many main costs below `2A + 1`, the inner factors the slope gap of the finitely many
slopes with bounded `A` and `B`). (2) `summable`: the exponent of `e^{-AL - BW} L^{l-e} W^e` is
`A c_L + B c_W + (l - e) F_i + e F_k +` monoid terms, with `c_L, c_W` the clock vectors (leading nodes `i < k`): for a fixed
exponent the leading entries at `i` and `k` determine `A` and `B` up to the bounded shifts `l ≤ |J|`, `-|J| ≤ e`, so each
exponent receives finitely many indices. (3) `detuning_unit`: the formal clock of `W`. -/
/-- The small-slope recipe (the separated residue recipe at slope `0`) and its ambient derivatives are admissible along
every substitution whose first clock leads. -/
theorem mixedSmallRecipe_admissible {S : MixedSpec} (G : MixedTreeCoefficients S) {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (hC : C.amplitude ≤ G.amplitude / 32 ∧ C.inputRadius ≤ G.inputRadius / 32 ∧
      C.parameterSlack ≤ G.parameterRadius / 32) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    MixedRecipeAdmissible (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A := by
  exact ⟨mixedSmall_recipe_summable C reg hreg A hA word, mixedSmall_recipe_analytic G C hC word reg hreg A hA,
    mixedSmall_jet_detuning_unit A word⟩

end Hilbert16.MixedLayers

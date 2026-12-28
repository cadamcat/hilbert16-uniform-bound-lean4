import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.TaylorGerm
/-!
# The flag value of a class list only sees its class sums

The flag value of a list of terms is the sum of the germs of its coefficient functions times the
formal monomials of their classes. Regrouping the list by classes, the flag value is the sum over
the classes of the germ of the class sum times the monomial of the class; germs of complex-valued
real analytic functions at the base point are additive, and germs of functions equal near the base
point are equal. Consequently two class lists whose class sums agree near the coefficient point
have the same flag value.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-! ### Germs at the base point -/

/-- Germs at the base point only depend on the germ of the function there. -/
private theorem ordinaryGermAt_congr {s : ℕ} {b : Space s} {g₁ g₂ : Space s → ℂ}
    (h : g₁ =ᶠ[𝓝 b] g₂) : ordinaryGermAt b g₁ = ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  by_cases h₁ : AnalyticAt ℝ g₁ b
  · have h₂ : AnalyticAt ℝ g₂ b := h₁.congr h
    rw [dite_eq_left h₁, dite_eq_left h₂]
    exact (ComplexOrdinaryGerm.ofFun_eq_iff h₁ h₂).2 h
  · have h₂ : ¬AnalyticAt ℝ g₂ b := fun h₂ => h₁ (h₂.congr h.symm)
    rw [dite_eq_right h₁, dite_eq_right h₂]

/-- The germ of a sum of functions analytic at the base point is the sum of the germs. -/
private theorem ordinaryGermAt_add {s : ℕ} {b : Space s} {g₁ g₂ : Space s → ℂ}
    (h₁ : AnalyticAt ℝ g₁ b) (h₂ : AnalyticAt ℝ g₂ b) :
    ordinaryGermAt b (fun t => g₁ t + g₂ t) = ordinaryGermAt b g₁ + ordinaryGermAt b g₂ := by
  classical
  unfold ordinaryGermAt
  have h₃ : AnalyticAt ℝ (fun t => g₁ t + g₂ t) b := h₁.add h₂
  rw [dite_eq_left h₁, dite_eq_left h₂, dite_eq_left h₃]
  rfl

/-- The germ of the zero function is zero. -/
private theorem ordinaryGermAt_zero {s : ℕ} (b : Space s) :
    ordinaryGermAt b (fun _ => (0 : ℂ)) = 0 := by
  classical
  unfold ordinaryGermAt
  rw [dite_eq_left analyticAt_const]
  rfl

/-- The formal constant of a sum of functions analytic at the base point is the sum of the
formal constants. -/
private theorem flagConstant_add {s m : ℕ} {b : Space s} {g₁ g₂ : Space s → ℂ}
    (h₁ : AnalyticAt ℝ g₁ b) (h₂ : AnalyticAt ℝ g₂ b) :
    flagConstant (b := b) m (fun t => g₁ t + g₂ t) =
      flagConstant (b := b) m g₁ + flagConstant (b := b) m g₂ := by
  unfold flagConstant
  rw [ordinaryGermAt_add h₁ h₂]
  exact map_add _ _ _

/-- The formal constant of the zero function is zero. -/
private theorem flagConstant_zero {s m : ℕ} {b : Space s} :
    flagConstant (b := b) m (fun _ => (0 : ℂ) : Space s → ℂ) = 0 := by
  unfold flagConstant
  rw [ordinaryGermAt_zero b]
  exact map_zero _

/-- The formal constant only depends on the germ of the function at the base point. -/
private theorem flagConstant_congr {s m : ℕ} {b : Space s} {g₁ g₂ : Space s → ℂ}
    (h : g₁ =ᶠ[𝓝 b] g₂) :
    flagConstant (b := b) m g₁ = flagConstant (b := b) m g₂ := by
  unfold flagConstant
  rw [ordinaryGermAt_congr h]

/-! ### Class sums -/

/-- The class sum of a class list is analytic at the base point along a coefficient path that is
analytic on the coefficient region. -/
private theorem clockClassSum_analyticAt {φ : Space n → MixedCoefficientPoint S}
    {O : Set (MixedCoefficientPoint S)}
    (hφa : ∀ f : MixedCoefficientPoint S → ℂ, AnalyticOnNhd ℂ f O →
      AnalyticAt ℝ (fun t => f (φ t)) b) :
    ∀ (L : ClockClassList S), ClockClassAnalytic O L → ∀ κ : ℤ × ℤ,
      AnalyticAt ℝ (fun t => clockClassSum L κ (φ t)) b
  | [], _, κ => by
    have hfun : (fun t : Space n => clockClassSum ([] : ClockClassList S) κ (φ t)) =
        fun _ => (0 : ℂ) := by
      funext t
      rfl
    rw [hfun]
    exact analyticAt_const
  | s :: L, hL, κ => by
    have hs : AnalyticAt ℝ (fun t => s.1 (φ t)) b := hφa s.1 (hL s (by simp))
    have hif : AnalyticAt ℝ (fun t => if s.2 = κ then s.1 (φ t) else (0 : ℂ)) b := by
      by_cases hκ : s.2 = κ
      · have hfun : (fun t : Space n => if s.2 = κ then s.1 (φ t) else (0 : ℂ)) =
            fun t => s.1 (φ t) := by
          funext t
          simp only [hκ, ite_true]
        rw [hfun]
        exact hs
      · have hfun : (fun t : Space n => if s.2 = κ then s.1 (φ t) else (0 : ℂ)) =
            fun _ => (0 : ℂ) := by
          funext t
          simp only [hκ, ite_false]
        rw [hfun]
        exact analyticAt_const
    have htail : AnalyticAt ℝ (fun t => clockClassSum L κ (φ t)) b :=
      clockClassSum_analyticAt hφa L (fun t ht => hL t (by simp [ht])) κ
    have hsum := hif.add htail
    have hfun : (fun t : Space n => clockClassSum (s :: L) κ (φ t)) =
        fun t => (if s.2 = κ then s.1 (φ t) else (0 : ℂ)) + clockClassSum L κ (φ t) := by
      funext t
      simp [clockClassSum, List.sum_cons]
    rw [hfun]
    exact hsum

/-- The flag value of a class list is the sum over any finite set of classes containing all of its
classes of the formal constant of its class sums times the formal monomials of the classes. -/
private theorem clockClassEval_eq_sum (A : PrimitiveFlagMap (.mixed S C) D) (ρ : ℝ × ℝ)
    {φ : Space n → MixedCoefficientPoint S} {O : Set (MixedCoefficientPoint S)}
    (hφa : ∀ f : MixedCoefficientPoint S → ℂ, AnalyticOnNhd ℂ f O →
      AnalyticAt ℝ (fun t => f (φ t)) b) :
    ∀ (L : ClockClassList S), ClockClassAnalytic O L → ∀ T : Finset (ℤ × ℤ),
      (∀ s ∈ L, s.2 ∈ T) →
      clockClassEval (b := b) A φ ρ L =
        ∑ κ ∈ T, flagConstant (b := b) m (fun t => clockClassSum L κ (φ t)) *
          clockClassArray A ρ κ
  | [], _, T, _ => by
    have hz : clockClassEval (b := b) A φ ρ ([] : ClockClassList S) = 0 := rfl
    rw [hz, Finset.sum_eq_zero]
    intro κ _
    have hfun : (fun t : Space n => clockClassSum ([] : ClockClassList S) κ (φ t)) =
        fun _ => (0 : ℂ) := by
      funext t
      rfl
    rw [hfun, flagConstant_zero (b := b), zero_mul]
  | s :: L, hL, T, hT => by
    have hLs : ClockClassAnalytic O L := fun t ht => hL t (by simp [ht])
    have hTs : ∀ t ∈ L, t.2 ∈ T := fun t ht => hT t (by simp [ht])
    have hs : AnalyticAt ℝ (fun t => s.1 (φ t)) b := hφa s.1 (hL s (by simp))
    have hsingleIF : ∑ κ ∈ T,
        flagConstant (b := b) m (fun t => if s.2 = κ then s.1 (φ t) else (0 : ℂ)) *
          clockClassArray A ρ κ =
        flagConstant (b := b) m (fun t => if s.2 = s.2 then s.1 (φ t) else (0 : ℂ)) *
          clockClassArray A ρ s.2 := by
      refine Finset.sum_eq_single (f := fun κ : ℤ × ℤ =>
        flagConstant (b := b) m (fun t => if s.2 = κ then s.1 (φ t) else (0 : ℂ)) *
          clockClassArray A ρ κ) s.2 ?_ ?_
      · intro κ _ hκ
        have hne : ¬(s.2 = κ) := fun h => hκ h.symm
        have hfun : (fun t : Space n => if s.2 = κ then s.1 (φ t) else (0 : ℂ)) =
            fun _ => (0 : ℂ) := by
          funext t
          simp only [hne, ite_false]
        rw [hfun, flagConstant_zero (b := b), zero_mul]
      · intro hnot
        exact absurd (hT s (by simp)) hnot
    have hdiag : (fun t : Space n => if s.2 = s.2 then s.1 (φ t) else (0 : ℂ)) =
        fun t => s.1 (φ t) := by
      funext t
      simp
    have hsingle : ∑ κ ∈ T,
        flagConstant (b := b) m (fun t => if s.2 = κ then s.1 (φ t) else (0 : ℂ)) *
          clockClassArray A ρ κ =
        flagConstant (b := b) m (fun t => s.1 (φ t)) * clockClassArray A ρ s.2 := by
      rw [hsingleIF, hdiag]
    have hstep : ∀ (κ : ℤ × ℤ) (pt : MixedCoefficientPoint S),
        clockClassSum (s :: L) κ pt = (if s.2 = κ then s.1 pt else 0) +
          clockClassSum L κ pt := by
      intro κ pt
      simp [clockClassSum, List.sum_cons]
    calc clockClassEval A φ ρ (s :: L)
        = flagConstant (b := b) m (fun t => s.1 (φ t)) * clockClassArray A ρ s.2 +
            clockClassEval A φ ρ L := by
          simp [clockClassEval, List.sum_cons]
      _ = flagConstant (b := b) m (fun t => s.1 (φ t)) * clockClassArray A ρ s.2 +
            ∑ κ ∈ T, flagConstant (b := b) m (fun t => clockClassSum L κ (φ t)) *
              clockClassArray A ρ κ := by
          rw [clockClassEval_eq_sum A ρ hφa L hLs T hTs]
      _ = ∑ κ ∈ T, flagConstant (b := b) m (fun t => clockClassSum (s :: L) κ (φ t)) *
              clockClassArray A ρ κ := by
          rw [← hsingle, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun κ _ => ?_)
          have hif : AnalyticAt ℝ (fun t => if s.2 = κ then s.1 (φ t) else (0 : ℂ)) b := by
            by_cases hκ : s.2 = κ
            · have hfun : (fun t : Space n => if s.2 = κ then s.1 (φ t) else (0 : ℂ)) =
                  fun t => s.1 (φ t) := by
                funext t
                simp only [hκ, ite_true]
              rw [hfun]
              exact hs
            · have hfun : (fun t : Space n => if s.2 = κ then s.1 (φ t) else (0 : ℂ)) =
                  fun _ => (0 : ℂ) := by
                funext t
                simp only [hκ, ite_false]
              rw [hfun]
              exact analyticAt_const
          have htail : AnalyticAt ℝ (fun t => clockClassSum L κ (φ t)) b :=
            clockClassSum_analyticAt hφa L hLs κ
          have hfun : (fun t : Space n => clockClassSum (s :: L) κ (φ t)) =
              fun t => (if s.2 = κ then s.1 (φ t) else (0 : ℂ)) +
                clockClassSum L κ (φ t) := by
            funext t
            exact hstep κ (φ t)
          rw [hfun, flagConstant_add hif htail, add_mul]

/- Proof. Regroup the flag value by classes. `flagConstant m` is `constantHom` of the germ at `b`,
so it is additive on functions analytic at `b` (`flagConstant_add`), and equal on functions equal
near `b` (`flagConstant_congr`). `clockClassEval_eq_sum` rewrites the flag value of a list as the
sum over a finite set of classes containing its classes of the formal constant of the class sums
times the class monomials, by induction on the list. For the two lists of the statement take the
classes of `L₁ ++ L₂`; the class sums of the two lists agree at all coefficient points of `O`, hence
near `b` (`hφ`, `hφb`), so each term of the two sums agrees. -/
/-- Equivalent class lists with holomorphic coefficients have the same flag value. -/
theorem clockClassEval_equiv (A : PrimitiveFlagMap (.mixed S C) D) (ρ : ℝ × ℝ)
    {φ : Space n → MixedCoefficientPoint S} {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O)
    (hφ : ContinuousAt φ b) (hφb : φ b ∈ O)
    (hφa : ∀ f : MixedCoefficientPoint S → ℂ, AnalyticOnNhd ℂ f O → AnalyticAt ℝ (fun t => f (φ t)) b)
    {L₁ L₂ : ClockClassList S} (h₁ : ClockClassAnalytic O L₁) (h₂ : ClockClassAnalytic O L₂)
    (h : ClockClassEquiv O L₁ L₂) :
    clockClassEval (b := b) A φ ρ L₁ = clockClassEval A φ ρ L₂ := by
  classical
  let T : Finset (ℤ × ℤ) := ((L₁ ++ L₂).map (fun s => s.2)).toFinset
  have hT₁ : ∀ s ∈ L₁, s.2 ∈ T := by
    intro s hs
    simp only [T, List.mem_toFinset, List.mem_map, List.mem_append]
    exact ⟨s, Or.inl hs, rfl⟩
  have hT₂ : ∀ s ∈ L₂, s.2 ∈ T := by
    intro s hs
    simp only [T, List.mem_toFinset, List.mem_map, List.mem_append]
    exact ⟨s, Or.inr hs, rfl⟩
  rw [clockClassEval_eq_sum A ρ hφa L₁ h₁ T hT₁,
    clockClassEval_eq_sum A ρ hφa L₂ h₂ T hT₂]
  refine Finset.sum_congr rfl (fun κ _ => ?_)
  have heq : (fun t => clockClassSum L₁ κ (φ t)) =ᶠ[𝓝 b]
      (fun t => clockClassSum L₂ κ (φ t)) := by
    filter_upwards [hφ.preimage_mem_nhds (hO.mem_nhds hφb)] with t ht
    exact h κ (φ t) ht
  rw [flagConstant_congr heq]

end Hilbert16.MixedLayers

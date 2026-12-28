import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.AffineSum
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxFree
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealCapped
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Tail
/-!
# Vertical control of affine exponential sums

Vertical jets of `∑ c_l exp (g_l) + β` along a band segment are bounded by
the leading scale `Z_{j₀}` times a polylogarithm, when the later band
logarithms are controlled.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}
variable [FirstZero V]

/-- `Z plog P Z ≤ (2^P / λ) f plog P f` when `λ Z ≤ f`. -/
theorem plog_scale {Z f lam : ℝ} {P : ℕ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hZ : lam * Z ≤ f)
    (hZ1 : 1 ≤ Z) (hf : 1 / lam ≤ f) : Z * plog P Z ≤ 2 ^ P / lam * (f * plog P f) := by
  have hZf : Z ≤ f / lam := by rw [le_div_iff₀ hlam]; linarith
  have h1 := plog_mono hZ1 hZf P
  have h2 := plog_div_le hlam hlam1 hf P
  have hpl := plog_nonneg hZ1 P
  have hf0 : 0 ≤ f / lam := le_trans (by linarith) hZf
  calc Z * plog P Z ≤ (f / lam) * (2 ^ P * plog P f) := mul_le_mul hZf (h1.trans h2) hpl hf0
    _ = 2 ^ P / lam * (f * plog P f) := by ring

/-- Uniform vertical constants for all nodes after `d`. -/
theorem uniform_vjets {d : Fin m} (hall : ∀ i, Good V S i) (hcg : ∀ l, d < l → CGood V S l) :
    ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ Tail (startOf V) (fun q u => ∀ l, d < l → ∀ sign j, j ≤ l →
      VJ S (K * pathLog V q l u * plog P (pathLog V q l u)) (vfun V q sign j l u) (segOf V q j u)) := by
  classical
  have hex : ∀ l : Fin m, ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ (d < l → Tail (startOf V) (fun q u =>
      ∀ sign j, j ≤ l → VJ S (K * pathLog V q l u * plog P (pathLog V q l u))
        (vfun V q sign j l u) (segOf V q j u))) := by
    intro l
    by_cases hl : d < l
    · obtain ⟨K, P, hK, ht⟩ := (hcg l hl).vjets
      exact ⟨K, P, hK, fun _ => ht⟩
    · exact ⟨0, 0, le_rfl, fun h => absurd h hl⟩
  choose K P hK ht using hex
  refine ⟨∑ l, K l, ∑ l, P l, Finset.sum_nonneg fun l _ => hK l, ?_⟩
  have hall' : ∀ l : Fin m, Tail (startOf V) (fun q u => d < l → ∀ sign j, j ≤ l →
      VJ S ((∑ l, K l) * pathLog V q l u * plog (∑ l, P l) (pathLog V q l u))
        (vfun V q sign j l u) (segOf V q j u)) := by
    intro l
    by_cases hl : d < l
    · refine ((ht l hl).and ((hall l).exp_le.and (Tail.start_ge (tendsto_startOf V) 0))).mono
        fun q u _ ⟨hv, he, hu⟩ _ sign j hj => (hv sign j hj).mono ?_
      have hf1 : 1 ≤ pathLog V q l u := (Real.one_le_exp hu.le).trans he
      have hKl : K l ≤ ∑ l, K l := Finset.single_le_sum (f := K) (fun i _ => hK i) (Finset.mem_univ l)
      have hPl : P l ≤ ∑ l, P l := Finset.single_le_sum (f := P) (fun i _ => Nat.zero_le _)
        (Finset.mem_univ l)
      have hKs : 0 ≤ ∑ l, K l := Finset.sum_nonneg fun i _ => hK i
      exact mul_le_mul (mul_le_mul_of_nonneg_right hKl (by linarith)) (plog_mono_pow hf1 hPl)
        (plog_nonneg hf1 _) (mul_nonneg hKs (by linarith))
    · exact Tail.of_forall fun _ _ _ h => absurd h hl
  exact (Tail.all hall').mono fun q u _ h l hl => h l hl

/-- Vertical jets of an exponential of a controlled logarithm. -/
theorem vexp_term {g : ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U) {K f : ℝ} {P : ℕ} (hK : 0 ≤ K)
    (hf : 1 ≤ f) (hg : VJ S (K * f * plog P f) g U) (hgs : VSm g U) (hR : ∀ w ∈ U, (g w).re ≤ f + 1) :
    VJ S (Real.exp 1 * ((S.factorial : ℝ) * 4 ^ S * (1 + K) ^ S) * Real.exp f *
      plog ((P + 1) * S) (Real.exp f)) (fun w => Complex.exp (g w)) U := by
  have hM : 0 ≤ K * f * plog P f := by have := plog_nonneg hf P; positivity
  refine (hg.cexp hU hgs hM hR).mono ?_
  have h1 : 1 + K * f * plog P f ≤ (1 + K) * (1 + f) ^ (P + 1) := by
    have := mul_plog_le hf P
    have h2 : K * f * plog P f ≤ K * (1 + f) ^ (P + 1) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hK
    have : 1 ≤ (1 + f) ^ (P + 1) := one_le_pow₀ (by linarith)
    nlinarith
  have h3 : (1 + K * f * plog P f) ^ S ≤ (1 + K) ^ S * plog ((P + 1) * S) (Real.exp f) := by
    rw [plog_exp, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 S
  rw [Real.exp_add]
  have := Real.exp_pos f
  have : 0 ≤ (S.factorial : ℝ) * 4 ^ S := by positivity
  calc Real.exp f * Real.exp 1 * ((S.factorial : ℝ) * 4 ^ S * (1 + K * f * plog P f) ^ S)
      ≤ Real.exp f * Real.exp 1 * ((S.factorial : ℝ) * 4 ^ S *
          ((1 + K) ^ S * plog ((P + 1) * S) (Real.exp f))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left h3 this
    _ = _ := by ring

/-- Vertical jets of an affine exponential sum of later band logarithms. -/
theorem affine_vertical (hall : ∀ i, Good V S i) (hJ : 1 ≤ J) (hS2 : 2 ≤ S) {d j₀ : Fin m}
    {c : Fin m → ℝ} (hbefore : ∀ l, l < j₀ → c l = 0) (hdj : d < j₀)
    (hcg : ∀ l, d < l → CGood V S l) :
    ∃ K : ℝ, ∃ Q : ℕ, 0 ≤ K ∧ Tail (startOf V) (fun q u => ∀ sign j, j ≤ d →
      ∀ (β : ℝ → ℂ) (Cβ : ℝ), 0 ≤ Cβ → VSm β (segOf V q j u) → VJ S Cβ β (segOf V q j u) →
      VJ S ((coeffMass c * K + Cβ) * Real.exp (pathLog V q j₀ u) *
          plog Q (Real.exp (pathLog V q j₀ u)))
        (fun w => ∑ l, (c l : ℂ) * Complex.exp (vfun V q sign j l u w) + β w) (segOf V q j u)) := by
  obtain ⟨K, P, hK, hU⟩ := uniform_vjets hall hcg
  set K₂ : ℝ := Real.exp 1 * ((S.factorial : ℝ) * 4 ^ S * (1 + K) ^ S)
  have hK₂ : 0 ≤ K₂ := by positivity
  set Q := (P + 1) * S
  have hclose0 : ∀ l : Fin m, Tail (startOf V) (fun q u => d < l → ∀ sign j, j ≤ l →
      ∀ w ∈ segOf V q j u, (vfun V q sign j l u w).re ≤ pathLog V q l u + 1) := by
    intro l
    by_cases hl : d < l
    · refine (cgood_close hall hJ hS2 (hcg l hl) one_pos).mono fun q u _ h _ sign j hj w hw => ?_
      have := (h sign j hj w hw).1
      have := le_abs_self ((vfun V q sign j l u w).re - pathLog V q l u)
      linarith
    · exact Tail.of_forall fun _ _ _ h => absurd h hl
  have hvals0 : ∀ l : Fin m, Tail (startOf V) (fun q u => j₀ ≤ l →
      pathLog V q l u ≤ pathLog V q j₀ u) := by
    intro l
    by_cases hl : j₀ ≤ l
    · exact (value_le_of_le hl (hall j₀)).mono fun _ _ _ h _ => h
    · exact Tail.of_forall fun _ _ _ h => absurd h hl
  have hone0 : ∀ l : Fin m, Tail (startOf V) (fun q u => 1 ≤ pathLog V q l u) := fun l =>
    ((hall l).exp_le.and (Tail.start_ge (tendsto_startOf V) 0)).mono fun q u _ ⟨h1, h2⟩ =>
      (Real.one_le_exp h2.le).trans h1
  refine ⟨K₂, Q, hK₂, ((((hU.and (Tail.all hclose0)).and (Tail.all hvals0)).and
    (Tail.all hone0))).mono fun q u hu ⟨⟨⟨hv, hcl⟩, hvl⟩, hone⟩ sign j hj β Cβ hCβ hβs hβ => ?_⟩
  set Z₀ := Real.exp (pathLog V q j₀ u)
  have hZ₀ : 1 ≤ Z₀ := Real.one_le_exp (le_trans zero_le_one (hone j₀))
  have hpl₀ := one_le_plog hZ₀ Q
  have hU' := isOpen_segOf (V := V) q j u
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin m)),
      VJ S (|c l| * (K₂ * Z₀ * plog Q Z₀)) (fun w => (c l : ℂ) * Complex.exp (vfun V q sign j l u w))
        (segOf V q j u) := by
    intro l _
    by_cases hcl0 : c l = 0
    · have heq : EqOn (fun w => (c l : ℂ) * Complex.exp (vfun V q sign j l u w)) (fun _ => 0)
          (segOf V q j u) := fun w _ => by simp [hcl0]
      refine (VJ.zero (S := S) _).congr hU' heq |>.mono ?_
      rw [hcl0, abs_zero, zero_mul]
    · have hl0 : j₀ ≤ l := by by_contra h; push Not at h; exact hcl0 (hbefore l h)
      have hdl : d < l := lt_of_lt_of_le hdj hl0
      have hjl : j ≤ l := hj.trans hdl.le
      have hexp := vexp_term hU' hK (hone l) (hv l hdl sign j hjl) (vfun_smooth sign l hu)
        (hcl l hdl sign j hjl)
      have hmul := hexp.const_mul hU' ((vfun_smooth sign l hu).cexp) (c l : ℂ)
      refine hmul.mono ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hZl : Real.exp (pathLog V q l u) ≤ Z₀ := Real.exp_le_exp.2 (hvl l hl0)
      have hZl1 : 1 ≤ Real.exp (pathLog V q l u) := Real.one_le_exp (le_trans zero_le_one (hone l))
      have hpl := plog_mono hZl1 hZl Q
      have := plog_nonneg hZl1 Q
      calc K₂ * Real.exp (pathLog V q l u) * plog ((P + 1) * S) (Real.exp (pathLog V q l u))
          ≤ K₂ * Z₀ * plog Q Z₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hZl hK₂) hpl (by positivity) (by positivity)
        _ = _ := rfl
  have hsum := VJ.sum (S := S) Finset.univ hU' hterm
    (fun l => (vfun_smooth sign l hu).cexp.const_mul (c l : ℂ))
  have hall' := hsum.add hU' hβ (VSm.sum _ fun l => (vfun_smooth sign l hu).cexp.const_mul (c l : ℂ))
    hβs
  refine hall'.mono ?_
  rw [← Finset.sum_mul]
  have hmass : ∑ l, |c l| = coeffMass c := rfl
  rw [hmass]
  have hZP : 1 ≤ Z₀ * plog Q Z₀ := by nlinarith
  have hm := coeffMass_nonneg c
  nlinarith

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

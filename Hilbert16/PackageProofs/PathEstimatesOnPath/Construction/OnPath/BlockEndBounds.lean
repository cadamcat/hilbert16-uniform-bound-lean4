import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.AffineSum
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Blocks
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCap
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealClasses
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Rules
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealDependent
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealFree
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Tail
/-!
# Real control across the end of a saturated block

After the last dependent node `d` of a block, the free nodes up to its
leading child `k` are capped by `η Z_k`, so their logarithms exceed `f_k` by
at most a vanishing multiple of `Z_k`, while `f_d ~ a Z_k`.
Source: 02-flags.tex:467–493.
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

/-- The total size of the tunings. -/
def tuningMass (X : ExplicitFlagPaths A B) (q : ℕ) : ℝ := ∑ l, |X.tuning q l|

theorem tuningMass_nonneg (q : ℕ) : 0 ≤ tuningMass X q := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem tendsto_tuningMass : Tendsto (tuningMass X) atTop (𝓝 0) := by
  have : Tendsto (fun q => ∑ l, |X.tuning q l|) atTop (𝓝 (∑ _l : Fin k, |(0 : ℝ)|)) :=
    tendsto_finset_sum _ fun l _ => (X.tuning_zero l).abs
  show Tendsto (fun q => ∑ l, |X.tuning q l|) atTop (𝓝 0)
  simpa using this

theorem rate_ge_one {j : Fin m} (hj : Good V S j) :
    Tail (startOf V) (fun q u => 1 ≤ deriv (pathLog V q j) u) :=
  ((hj.growth.and hj.exp_le).and (Tail.start_ge (tendsto_startOf V) 1)).mono
    fun q u _ ⟨⟨h1, h2⟩, hu⟩ => by
      simp only at h1
      have := Real.add_one_le_exp u; linarith

/-- The capped free nodes after a last dependent node. -/
theorem cap_chain (hA : Saturated A) {d : Fin m} (hd : d ∉ Set.range F.freeNode)
    (h : d.val + 1 < m) (hfree : succNode d h ∈ Set.range F.freeNode) {ck : Fin k}
    (hck : LeadingChild F d (F.freeNode ck)) (hgk : Good V S (F.freeNode ck))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ t : ℕ, ∀ e : Fin m, d < e → e.val + t = (F.freeNode ck).val →
      Tail (startOf V) (fun q u =>
        pathLog V q e u ≤ pathLog V q (F.freeNode ck) u +
            t * ε * Real.exp (pathLog V q (F.freeNode ck) u) ∧
        deriv (pathLog V q e) u ≤ deriv (pathLog V q (F.freeNode ck)) u +
            t * ε * (Real.exp (pathLog V q (F.freeNode ck) u) *
              deriv (pathLog V q (F.freeNode ck)) u)) := by
  have hd₁ : (succNode d h).val = d.val + 1 := rfl
  intro t
  induction t with
  | zero =>
    intro e _ he
    have : e = F.freeNode ck := Fin.ext (by simpa using he)
    subst this
    exact Tail.of_forall fun _ _ _ => ⟨by simp, by simp⟩
  | succ t ih =>
    intro e hde he
    have hek : e < F.freeNode ck := by rw [Fin.lt_def]; omega
    have hefree := free_of_between_leading hA hd hd₁ hfree hck hde hek.le
    obtain ⟨l, rfl⟩ := hefree
    have h' : (F.freeNode l).val + 1 < m := by have := (F.freeNode ck).isLt; omega
    set e' := succNode (F.freeNode l) h' with he'
    have he'k : e' ≤ F.freeNode ck := succNode_le_of_lt h' hek
    have hde' : d < e' := lt_trans hde (succNode_lt _ h')
    obtain ⟨next, hnext⟩ := free_of_between_leading hA hd hd₁ hfree hck hde' he'k
    have hnextv : (F.freeNode next).val = (F.freeNode l).val + 1 := by rw [hnext]; rfl
    have hcap := capOwner_of_between hA hd hd₁ hfree hck hde hek
    have hih := ih e' hde' (by simp only [e', succNode]; omega)
    rw [← hnext] at hih
    have hrules := fun q => rule_capped (X.rules q l) hnextv hcap
    have hsmall := expGap_le_exp_exp (V := V) (fun q => (hrules q).input_pos) (1 / ε) (by positivity)
    refine (((hih.and (rate_ge_one hgk)).and (pathLog_nonneg hgk)).and
      (hsmall.and hgk.exp_le)).mono
      fun q u hu ⟨⟨⟨⟨h1, h2⟩, hΛ⟩, hf0⟩, hxs, hek⟩ => ?_
    have hrule := hrules q
    beta_reduce at hxs
    have hf : ∀ {t : ℝ}, startOf V q < t → pathLog V q (F.freeNode l) t =
        pathLog V q (F.freeNode next) t +
          capFun (capInput (gapAt A (X.subsequence q) (F.freeNode l) (F.freeNode next))
            (X.tuning q l * A.scale (X.subsequence q) (F.freeNode ck)))
            (anchorOf V q) (X.tuning q l) (pathLog V q (F.freeNode ck)) t :=
      fun ht => pathLog_capped V (q := q) hnextv hcap ht
    set g := capFun (capInput (gapAt A (X.subsequence q) (F.freeNode l) (F.freeNode next))
        (X.tuning q l * A.scale (X.subsequence q) (F.freeNode ck)))
      (anchorOf V q) (X.tuning q l) (pathLog V q (F.freeNode ck)) with hg_def
    have hgs : Smooth g := capFun_smooth hrule.input_pos hrule.tuning_pos (pathLog_smooth V q _)
    have hle := capFun_le_left (a := anchorOf V q) (f := pathLog V q (F.freeNode ck))
      hrule.input_pos hrule.tuning_pos u
    have hder := capFun_deriv_bounds (a := anchorOf V q) hrule.input_pos hrule.tuning_pos
      (pathLog_smooth V q (F.freeNode ck)) hΛ
    have hZ := Real.exp_pos (pathLog V q (F.freeNode ck) u)
    have hgle : g u ≤ ε * Real.exp (pathLog V q (F.freeNode ck) u) := by
      have h3 : Real.exp (Real.exp u) ≤ Real.exp (pathLog V q (F.freeNode ck) u) :=
        Real.exp_le_exp.2 hek
      have h4 : expGap (capInput (gapAt A (X.subsequence q) (F.freeNode l) (F.freeNode next))
          (X.tuning q l * A.scale (X.subsequence q) (F.freeNode ck))) (anchorOf V q) u ≤
          ε * Real.exp (pathLog V q (F.freeNode ck) u) := by
        have h5 := hxs.trans h3
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hε] at h5
        simp only [capInput] at h5 ⊢
        linarith
      exact hle.trans h4
    have hgpos : 0 < g u := capFun_pos hrule.input_pos hrule.tuning_pos u
    have hΛ0 : 0 ≤ deriv (pathLog V q (F.freeNode ck)) u := by linarith
    have hgd : deriv g u ≤ ε *
        (Real.exp (pathLog V q (F.freeNode ck) u) * deriv (pathLog V q (F.freeNode ck)) u) := by
      refine hder.2.trans ?_
      calc g u * deriv (pathLog V q (F.freeNode ck)) u
          ≤ (ε * Real.exp (pathLog V q (F.freeNode ck) u)) *
              deriv (pathLog V q (F.freeNode ck)) u := mul_le_mul_of_nonneg_right hgle hΛ0
        _ = _ := by ring
    have hfd : deriv (pathLog V q (F.freeNode l)) u =
        deriv (pathLog V q (F.freeNode next)) u + deriv g u := by
      rw [deriv_eq_of_eqOn (fun t ht => hf ht) hu,
        deriv_add_smooth (pathLog_smooth V q (F.freeNode next)) hgs]
    rw [hf hu, hfd]
    push_cast
    constructor
    · nlinarith
    · nlinarith

/-- The elementary inequalities across a block end. -/
theorem blockEnd_pointwise {a M f Λ fd fe dd de τ : ℝ} (ha : 0 < a) (haM : a ≤ M)
    (l1 : 3 / 4 * a * Real.exp f ≤ fd) (l2 : fd ≤ 2 * M * Real.exp f)
    (l3 : 3 / 4 * a * (Real.exp f * Λ) ≤ dd) (l4 : dd ≤ 2 * M * (Real.exp f * Λ))
    (c1 : fe ≤ f + τ * Real.exp f) (c2 : de ≤ Λ + τ * (Real.exp f * Λ))
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ a / 8) (hf : 16 / a ≤ f) (hΛ : 0 ≤ Λ) (hde : 0 < de) (hfe : f ≤ fe) :
    a / 2 * Real.exp f ≤ fd - fe ∧ fd - fe ≤ 2 * M * Real.exp f ∧
      a / 2 * (Real.exp f * Λ) ≤ dd - de ∧ dd - de ≤ 2 * M * (Real.exp f * Λ) ∧
      fe ≤ (1 + M) * Real.exp f := by
  set Z := Real.exp f with hZdef
  have hZ : 0 < Z := Real.exp_pos f
  have hf0 : 0 ≤ f := le_trans (by positivity) hf
  have hq := Real.quadratic_le_exp_of_nonneg hf0
  rw [← hZdef] at hq
  have h1 : 1 ≤ a / 16 * f := by
    have := mul_le_mul_of_nonneg_left hf (show 0 ≤ a / 16 by positivity)
    rwa [show a / 16 * (16 / a) = 1 by field_simp] at this
  have hfZ : f ≤ a / 8 * Z := by
    have h2 : a / 16 * f * f ≤ a / 8 * Z := by nlinarith
    nlinarith
  have hZ1 : 1 ≤ a / 8 * Z := by nlinarith
  have hΛZ : Λ ≤ a / 8 * (Z * Λ) := by
    have := mul_le_mul_of_nonneg_right hZ1 hΛ
    linarith [show a / 8 * Z * Λ = a / 8 * (Z * Λ) by ring]
  have hτZ : τ * Z ≤ a / 8 * Z := mul_le_mul_of_nonneg_right hτ hZ.le
  have hτZΛ : τ * (Z * Λ) ≤ a / 8 * (Z * Λ) := mul_le_mul_of_nonneg_right hτ (by positivity)
  have hfe0 : 0 ≤ fe := le_trans hf0 hfe
  have hMZ : a / 4 * Z ≤ M * Z := mul_le_mul_of_nonneg_right (by linarith) hZ.le
  refine ⟨by linarith, by linarith, by linarith, by linarith, by nlinarith⟩

/-- Jets of a difference of two functions bounded by a common scale. -/
theorem jets_sub_le {S : ℕ} {f g : ℝ → ℝ} {u Z K C₁ C₂ : ℝ} {P₁ P₂ : ℕ}
    (hf : JetsAt S C₁ P₁ f u) (hg : JetsAt S C₂ P₂ g u) (hf1 : 1 ≤ f u) (hg1 : 1 ≤ g u)
    (hfK : f u ≤ K * Z) (hgK : g u ≤ K * Z) (hK : 1 ≤ K) (hZK : K ≤ Z) (hfs : Smooth f)
    (hgs : Smooth g) :
    ∀ r, 1 ≤ r → r ≤ S → |iteratedDeriv r (fun t => f t - g t) u| ≤
      ((C₁ + C₂) * K * 2 ^ (max P₁ P₂)) * Z * plog (max P₁ P₂) Z := by
  intro r hr hrS
  have hC₁ := hf.nonneg_const (le_trans hr hrS) hf1
  have hC₂ := hg.nonneg_const (le_trans hr hrS) hg1
  have hZ1 : 1 ≤ Z := hK.trans hZK
  have hKZ1 : 1 ≤ K * Z := by nlinarith
  set P := max P₁ P₂
  have hpl : plog P (K * Z) ≤ 2 ^ P * plog P Z := by
    have := plog_div_le (g := Z) (lam := 1 / K) (by positivity)
      (by rw [div_le_one (by linarith)]; exact hK) (by rw [one_div_one_div]; exact hZK) P
    rwa [div_div_eq_mul_div, div_one, mul_comm] at this
  have b1 : |iteratedDeriv r f u| ≤ C₁ * (K * Z) * plog P (K * Z) := by
    refine (hf r hr hrS).trans ?_
    apply mul_le_mul (mul_le_mul_of_nonneg_left hfK hC₁)
      ((plog_mono_pow hf1 (le_max_left _ _)).trans (plog_mono hf1 hfK P))
      (plog_nonneg hf1 _) (by positivity)
  have b2 : |iteratedDeriv r g u| ≤ C₂ * (K * Z) * plog P (K * Z) := by
    refine (hg r hr hrS).trans ?_
    apply mul_le_mul (mul_le_mul_of_nonneg_left hgK hC₂)
      ((plog_mono_pow hg1 (le_max_right _ _)).trans (plog_mono hg1 hgK P))
      (plog_nonneg hg1 _) (by positivity)
  rw [show (fun t => f t - g t) = f - g from rfl,
    iteratedDeriv_sub (hfs.contDiffAt r u) (hgs.contDiffAt r u)]
  have hZ0 : 0 ≤ (C₁ + C₂) * (K * Z) := by positivity
  calc |iteratedDeriv r f u - iteratedDeriv r g u|
      ≤ |iteratedDeriv r f u| + |iteratedDeriv r g u| := abs_sub _ _
    _ ≤ (C₁ + C₂) * (K * Z) * plog P (K * Z) := by linarith
    _ ≤ (C₁ + C₂) * (K * Z) * (2 ^ P * plog P Z) := mul_le_mul_of_nonneg_left hpl hZ0
    _ = _ := by ring


end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

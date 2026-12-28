import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.FlagPaths.AffineSum
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.Rules
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealCapped
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealDependent
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealFree
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealGood
import Hilbert16.OneRateLayers.PathSupply.OnPath.RealPaths
import Hilbert16.OneRateLayers.PathSupply.OnPath.Tail
/-!
# Real control across the end of a saturated block

After the last dependent node `d` of a block, the free nodes up to its
leading child `k` are capped by `η Z_k`, so their logarithms exceed `f_k` by
at most a vanishing multiple of `Z_k`, while `f_d ~ a Z_k`.
Source: 02-flags.tex:467–493.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply.OnPath

open Hilbert16.FlagPaths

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

/-- The two-sided bounds across a block end. -/
theorem blockEnd_core (hSJ : S ≤ J) (hA : Saturated A) {d : Fin m}
    (hd : d ∉ Set.range F.freeNode) (hg : ∀ j, d < j → Good V S j) (h : d.val + 1 < m)
    (hfree : succNode d h ∈ Set.range F.freeNode) :
    ∃ ck : Fin k, LeadingChild F d (F.freeNode ck) ∧ succNode d h ≤ F.freeNode ck ∧
    Tail (startOf V) (fun q u =>
      F.coefficient d (F.freeNode ck) / 2 * Real.exp (pathLog V q (F.freeNode ck) u) ≤
        gapFun V q d (succNode d h) u ∧
      gapFun V q d (succNode d h) u ≤
        2 * coeffMass (F.coefficient d) * Real.exp (pathLog V q (F.freeNode ck) u) ∧
      F.coefficient d (F.freeNode ck) / 2 * (Real.exp (pathLog V q (F.freeNode ck) u) *
          deriv (pathLog V q (F.freeNode ck)) u) ≤ deriv (gapFun V q d (succNode d h)) u ∧
      deriv (gapFun V q d (succNode d h)) u ≤ 2 * coeffMass (F.coefficient d) *
        (Real.exp (pathLog V q (F.freeNode ck) u) * deriv (pathLog V q (F.freeNode ck)) u) ∧
      pathLog V q (succNode d h) u ≤
        (1 + coeffMass (F.coefficient d)) * Real.exp (pathLog V q (F.freeNode ck) u)) := by
  have hd₁ : (succNode d h).val = d.val + 1 := rfl
  have hlc : LeadingChild F d (leadingOf d hd) := leadingChild_leadingOf hd
  obtain ⟨ck, hck⟩ := free_of_between_leading hA hd hd₁ hfree hlc hlc.2.1 le_rfl
  have hlc' : LeadingChild F d (F.freeNode ck) := by rw [hck]; exact hlc
  have hde : d < succNode d h := succNode_lt d h
  have hek : succNode d h ≤ F.freeNode ck := by rw [hck]; exact succNode_le_of_lt h hlc.2.1
  have hgk : Good V S (F.freeNode ck) := hg _ (lt_of_lt_of_le hde hek)
  have hge : Good V S (succNode d h) := hg _ hde
  have hapos : 0 < F.coefficient d (F.freeNode ck) := hlc'.2.2.1
  have haM : F.coefficient d (F.freeNode ck) ≤ coeffMass (F.coefficient d) := by
    have := abs_le_coeffMass (F.coefficient d) (F.freeNode ck); rwa [abs_of_pos hapos] at this
  obtain ⟨hlead, hjd, _, _⟩ := dependent_node hSJ hd hg
  set ε := F.coefficient d (F.freeNode ck) / (8 * ((m : ℝ) + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hchain := cap_chain hA hd h hfree hlc' hgk ε hε ((F.freeNode ck).val - (succNode d h).val)
    (succNode d h) hde (by simp only [Fin.le_def] at hek; omega)
  have htm : (F.freeNode ck).val - (succNode d h).val ≤ m := by omega
  have hmass : Tail (startOf V) (fun q _ => (m : ℝ) * ε ≤
      F.coefficient d (F.freeNode ck) / 8) := by
    refine Tail.of_forall fun _ _ _ => ?_
    rw [hε_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (m : ℝ) * F.coefficient d (F.freeNode ck) ≤ ((m : ℝ) + 1) * F.coefficient d (F.freeNode ck) :=
      mul_le_mul_of_nonneg_right (by linarith) hapos.le
    nlinarith
  have hbig : ∀ R, Tail (startOf V) (fun q u => R ≤ pathLog V q (F.freeNode ck) u) := by
    intro R
    refine (hgk.exp_le.and (Tail.start_ge (tendsto_startOf V) R)).mono fun q u _ ⟨h1, h2⟩ => ?_
    have := Real.add_one_le_exp u; linarith
  have hcore : Tail (startOf V) (fun q u =>
      F.coefficient d (F.freeNode ck) / 2 * Real.exp (pathLog V q (F.freeNode ck) u) ≤
        gapFun V q d (succNode d h) u ∧
      gapFun V q d (succNode d h) u ≤
        2 * coeffMass (F.coefficient d) * Real.exp (pathLog V q (F.freeNode ck) u) ∧
      F.coefficient d (F.freeNode ck) / 2 * (Real.exp (pathLog V q (F.freeNode ck) u) *
          deriv (pathLog V q (F.freeNode ck)) u) ≤ deriv (gapFun V q d (succNode d h)) u ∧
      deriv (gapFun V q d (succNode d h)) u ≤ 2 * coeffMass (F.coefficient d) *
        (Real.exp (pathLog V q (F.freeNode ck) u) * deriv (pathLog V q (F.freeNode ck)) u) ∧
      pathLog V q (succNode d h) u ≤
        (1 + coeffMass (F.coefficient d)) * Real.exp (pathLog V q (F.freeNode ck) u)) := by
    refine (((((hlead.and hchain).and hmass).and (hbig (16 / F.coefficient d (F.freeNode ck)))).and
      ((rate_pos hge).and (rate_pos hgk))).and (value_le_of_le hek hge)).mono
      fun q u _ ⟨⟨⟨⟨⟨⟨l1, l2, l3, l4⟩, c1, c2⟩, hm⟩, hb⟩, he0, hk0⟩, hv⟩ => ?_
    rw [← hck] at l1 l2 l3 l4
    have htau : ((F.freeNode ck).val - (succNode d h).val : ℕ) * ε ≤
        F.coefficient d (F.freeNode ck) / 8 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast htm) hε.le) hm
    have hpt := blockEnd_pointwise hapos haM l1 l2 l3 l4
      c1 c2
      (by positivity) htau hb hk0.le he0 hv
    rw [show gapFun V q d (succNode d h) u = pathLog V q d u - pathLog V q (succNode d h) u from rfl,
      deriv_gapFun]
    exact hpt
  exact ⟨ck, hlc', hek, hcore⟩

/-- A dependent node followed by a free node. -/
theorem dependent_free_gap (hSJ : S ≤ J) (hA : Saturated A) {d : Fin m}
    (hd : d ∉ Set.range F.freeNode) (hg : ∀ j, d < j → Good V S j) (h : d.val + 1 < m)
    (hfree : succNode d h ∈ Set.range F.freeNode) : Good V S d := by
  have hd₁ : (succNode d h).val = d.val + 1 := rfl
  have hlc : LeadingChild F d (leadingOf d hd) := leadingChild_leadingOf hd
  obtain ⟨ck, hck⟩ := free_of_between_leading hA hd hd₁ hfree hlc hlc.2.1 le_rfl
  have hlc' : LeadingChild F d (F.freeNode ck) := by rw [hck]; exact hlc
  have hde : d < succNode d h := succNode_lt d h
  have hek : succNode d h ≤ F.freeNode ck := by rw [hck]; exact succNode_le_of_lt h hlc.2.1
  have hgk : Good V S (F.freeNode ck) := hg _ (lt_of_lt_of_le hde hek)
  have hge : Good V S (succNode d h) := hg _ hde
  have hapos : 0 < F.coefficient d (F.freeNode ck) := hlc'.2.2.1
  have haM : F.coefficient d (F.freeNode ck) ≤ coeffMass (F.coefficient d) := by
    have := abs_le_coeffMass (F.coefficient d) (F.freeNode ck); rwa [abs_of_pos hapos] at this
  obtain ⟨hlead, hjd, _, _⟩ := dependent_node hSJ hd hg
  set ε := F.coefficient d (F.freeNode ck) / (8 * ((m : ℝ) + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have hchain := cap_chain hA hd h hfree hlc' hgk ε hε ((F.freeNode ck).val - (succNode d h).val)
    (succNode d h) hde (by simp only [Fin.le_def] at hek; omega)
  have htm : (F.freeNode ck).val - (succNode d h).val ≤ m := by omega
  have hmass : Tail (startOf V) (fun q _ => (m : ℝ) * ε ≤
      F.coefficient d (F.freeNode ck) / 8) := by
    refine Tail.of_forall fun _ _ _ => ?_
    rw [hε_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (m : ℝ) * F.coefficient d (F.freeNode ck) ≤ ((m : ℝ) + 1) * F.coefficient d (F.freeNode ck) :=
      mul_le_mul_of_nonneg_right (by linarith) hapos.le
    nlinarith
  have hbig : ∀ R, Tail (startOf V) (fun q u => R ≤ pathLog V q (F.freeNode ck) u) := by
    intro R
    refine (hgk.exp_le.and (Tail.start_ge (tendsto_startOf V) R)).mono fun q u _ ⟨h1, h2⟩ => ?_
    have := Real.add_one_le_exp u; linarith
  have hcore : Tail (startOf V) (fun q u =>
      F.coefficient d (F.freeNode ck) / 2 * Real.exp (pathLog V q (F.freeNode ck) u) ≤
        gapFun V q d (succNode d h) u ∧
      gapFun V q d (succNode d h) u ≤
        2 * coeffMass (F.coefficient d) * Real.exp (pathLog V q (F.freeNode ck) u) ∧
      F.coefficient d (F.freeNode ck) / 2 * (Real.exp (pathLog V q (F.freeNode ck) u) *
          deriv (pathLog V q (F.freeNode ck)) u) ≤ deriv (gapFun V q d (succNode d h)) u ∧
      deriv (gapFun V q d (succNode d h)) u ≤ 2 * coeffMass (F.coefficient d) *
        (Real.exp (pathLog V q (F.freeNode ck) u) * deriv (pathLog V q (F.freeNode ck)) u) ∧
      pathLog V q (succNode d h) u ≤
        (1 + coeffMass (F.coefficient d)) * Real.exp (pathLog V q (F.freeNode ck) u)) := by
    refine (((((hlead.and hchain).and hmass).and (hbig (16 / F.coefficient d (F.freeNode ck)))).and
      ((rate_pos hge).and (rate_pos hgk))).and (value_le_of_le hek hge)).mono
      fun q u _ ⟨⟨⟨⟨⟨⟨l1, l2, l3, l4⟩, c1, c2⟩, hm⟩, hb⟩, he0, hk0⟩, hv⟩ => ?_
    rw [← hck] at l1 l2 l3 l4
    have htau : ((F.freeNode ck).val - (succNode d h).val : ℕ) * ε ≤
        F.coefficient d (F.freeNode ck) / 8 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast htm) hε.le) hm
    have hpt := blockEnd_pointwise hapos haM l1 l2 l3 l4
      c1 c2
      (by positivity) htau hb hk0.le he0 hv
    rw [show gapFun V q d (succNode d h) u = pathLog V q d u - pathLog V q (succNode d h) u from rfl,
      deriv_gapFun]
    exact hpt
  set a := F.coefficient d (F.freeNode ck)
  set M := coeffMass (F.coefficient d)
  have hM0 : 0 ≤ M := coeffMass_nonneg _
  obtain ⟨Cd, Pd, hCd, hjd'⟩ := hjd
  obtain ⟨C₁, P₁, hC₁, hj₁⟩ := hge.jets
  set lam := min (a / 2) 1
  have hlam0 : 0 < lam := lt_min (by positivity) one_pos
  have hlam1 : lam ≤ 1 := min_le_right _ _
  set K := 3 * M + 1
  set Rbig := max (Real.log (K + 1 / (lam * lam) + 1)) (4 * M / a + 1)
  have hZbig : Tail (startOf V) (fun q u =>
      K + 1 / (lam * lam) ≤ Real.exp (pathLog V q (F.freeNode ck) u) ∧
      4 * M / a + 1 ≤ pathLog V q (F.freeNode ck) u) := by
    refine (hbig Rbig).mono fun q u _ hR => ⟨?_, (le_max_right _ _).trans hR⟩
    calc K + 1 / (lam * lam) ≤ K + 1 / (lam * lam) + 1 := by linarith
      _ = Real.exp (Real.log (K + 1 / (lam * lam) + 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.2 ((le_max_left _ _).trans hR)
  have hjets : UJets V S (fun q => gapFun V q d (succNode d h)) := by
    refine ⟨((Cd + C₁) * K * 2 ^ (max Pd P₁)) / lam * 2 ^ (max Pd P₁), max Pd P₁,
      by positivity, ?_⟩
    refine ((((hcore.and hZbig).and (hjd'.and hj₁)).and ((pathLog_nonneg hgk).and
      ((hgk.exp_le.and hge.exp_le).and (Tail.start_ge (tendsto_startOf V) 0))))).mono
      fun q u _ ⟨⟨⟨⟨g1, g2, _, _, g5⟩, hZ1, _⟩, jd, j1⟩, hk0, ⟨hek', hee⟩, hu0⟩ => ?_
    have hd1 : 1 ≤ pathLog V q d u := by
      have h0 : 0 ≤ pathLog V q (succNode d h) u := le_trans (Real.exp_pos u).le hee
      have : 1 ≤ Real.exp u := Real.one_le_exp hu0.le
      simp only [gapFun] at g1
      nlinarith [Real.exp_pos (pathLog V q (F.freeNode ck) u), show 0 < a by positivity,
        show a / 2 * 1 ≤ a / 2 * Real.exp (pathLog V q (F.freeNode ck) u) from
          mul_le_mul_of_nonneg_left (Real.one_le_exp hk0) (by positivity)]
    have he1 : 1 ≤ pathLog V q (succNode d h) u := (Real.one_le_exp hu0.le).trans hee
    have hZ := Real.exp_pos (pathLog V q (F.freeNode ck) u)
    have hKZ : K ≤ Real.exp (pathLog V q (F.freeNode ck) u) := by
      have : 0 ≤ 1 / (lam * lam) := by positivity
      linarith
    have hMZ : 0 ≤ M * Real.exp (pathLog V q (F.freeNode ck) u) := mul_nonneg hM0 hZ.le
    have hfdK : pathLog V q d u ≤ K * Real.exp (pathLog V q (F.freeNode ck) u) := by
      have e1 : pathLog V q d u = gapFun V q d (succNode d h) u + pathLog V q (succNode d h) u := by
        simp only [gapFun]; ring
      have e2 : K * Real.exp (pathLog V q (F.freeNode ck) u) =
          2 * M * Real.exp (pathLog V q (F.freeNode ck) u) +
            (1 + M) * Real.exp (pathLog V q (F.freeNode ck) u) := by simp only [K]; ring
      linarith
    have hfeK : pathLog V q (succNode d h) u ≤ K * Real.exp (pathLog V q (F.freeNode ck) u) := by
      have e2 : K * Real.exp (pathLog V q (F.freeNode ck) u) =
          (1 + M) * Real.exp (pathLog V q (F.freeNode ck) u) +
            2 * M * Real.exp (pathLog V q (F.freeNode ck) u) := by simp only [K]; ring
      linarith
    have hraw := jets_sub_le jd j1 hd1 he1 hfdK hfeK (by linarith) hKZ (pathLog_smooth V q d)
      (pathLog_smooth V q _)
    have hGlam : 1 / lam ≤ gapFun V q d (succNode d h) u := by
      have h1 : lam * Real.exp (pathLog V q (F.freeNode ck) u) ≤ gapFun V q d (succNode d h) u :=
        le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hZ.le) g1
      have h2 : 1 / (lam * lam) ≤ Real.exp (pathLog V q (F.freeNode ck) u) := by linarith
      have h3 : lam * (1 / (lam * lam)) = 1 / lam := by field_simp
      nlinarith
    exact jetsAt_of_le_mul hlam0 hlam1
      (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hZ.le) g1)
      (Real.one_le_exp hk0) hGlam (by positivity) hraw
  have hlarge : ULarge V (fun q => gapFun V q d (succNode d h)) := by
    intro R
    refine ((hcore.and (hbig (max R 0 * (2 / a) + 1))).and (pathLog_nonneg hgk)).mono
      fun q u _ ⟨⟨⟨g1, _⟩, hR⟩, hk0⟩ => ?_
    simp only
    have hf := Real.add_one_le_exp (pathLog V q (F.freeNode ck) u)
    have : max R 0 ≤ a / 2 * Real.exp (pathLog V q (F.freeNode ck) u) := by
      have h2 : max R 0 * (2 / a) ≤ Real.exp (pathLog V q (F.freeNode ck) u) := by linarith
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a / 2 by positivity)
      rwa [show a / 2 * (max R 0 * (2 / a)) = max R 0 by field_simp] at this
    linarith [le_max_left R 0]
  have hgrowth : UGrowth V (fun q => gapFun V q d (succNode d h)) := by
    refine ((hcore.and hZbig).and (hgk.growth)).mono
      fun q u _ ⟨⟨⟨_, g2, g3, _⟩, _, hf⟩, hgr⟩ => ?_
    simp only at hgr ⊢
    have hZ := Real.exp_pos (pathLog V q (F.freeNode ck) u)
    have hΛ : 2 * M / a ≤ deriv (pathLog V q (F.freeNode ck)) u := by
      have : 4 * M / a = 2 * (2 * M / a) := by ring
      linarith
    have : M ≤ a / 2 * deriv (pathLog V q (F.freeNode ck)) u := by
      have := mul_le_mul_of_nonneg_left hΛ (show 0 ≤ a / 2 by positivity)
      rwa [show a / 2 * (2 * M / a) = M by field_simp] at this
    have : M * Real.exp (pathLog V q (F.freeNode ck) u) ≤
        a / 2 * (Real.exp (pathLog V q (F.freeNode ck) u) * deriv (pathLog V q (F.freeNode ck)) u) := by
      nlinarith
    linarith
  refine good_dependent_assemble hSJ hd hg h hjets hlarge hgrowth ?_ ?_
  · refine ⟨4 * M / a, ((hcore.and (rate_le_of_le hek hge)).and ((rate_pos hgk).and
      (rate_pos hge))).mono fun q u _ ⟨⟨⟨g1, _, _, g4, _⟩, hr⟩, hk0, he0⟩ => ?_⟩
    have hZ := Real.exp_pos (pathLog V q (F.freeNode ck) u)
    have hGpos : 0 < gapFun V q d (succNode d h) u := lt_of_lt_of_le (by positivity) g1
    rw [div_le_iff₀ hGpos]
    have e1 : 2 * M * (Real.exp (pathLog V q (F.freeNode ck) u) * deriv (pathLog V q (F.freeNode ck)) u) ≤
        2 * M * (Real.exp (pathLog V q (F.freeNode ck) u) * deriv (pathLog V q (succNode d h)) u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hZ.le) (by positivity)
    have e2 : 2 * M * (Real.exp (pathLog V q (F.freeNode ck) u) * deriv (pathLog V q (succNode d h)) u) =
        4 * M / a * deriv (pathLog V q (succNode d h)) u *
          (a / 2 * Real.exp (pathLog V q (F.freeNode ck) u)) := by
      field_simp; ring
    have e3 : 4 * M / a * deriv (pathLog V q (succNode d h)) u *
          (a / 2 * Real.exp (pathLog V q (F.freeNode ck) u)) ≤
        4 * M / a * deriv (pathLog V q (succNode d h)) u * gapFun V q d (succNode d h) u :=
      mul_le_mul_of_nonneg_left g1 (by positivity)
    linarith
  · refine ⟨Real.log (1 + 2 * M) + 1, ((hcore.and (value_le_of_le hek hge)).and
      ((pathLog_nonneg hgk).and (pathLog_nonneg hge))).mono
      fun q u _ ⟨⟨⟨g1, g2, _⟩, hv⟩, hk0, he0⟩ => ?_⟩
    rw [entering_dependent hd q]
    have hZ1 : 1 ≤ Real.exp (pathLog V q (F.freeNode ck) u) := Real.one_le_exp hk0
    have hZ := Real.exp_pos (pathLog V q (F.freeNode ck) u)
    have hGpos : 0 < gapFun V q d (succNode d h) u := lt_of_lt_of_le (by positivity) g1
    have hle : 1 + gapFun V q d (succNode d h) u ≤
        (1 + 2 * M) * Real.exp (pathLog V q (F.freeNode ck) u) := by nlinarith
    have hlog := Real.log_le_log (by linarith) hle
    rw [Real.log_mul (by positivity) hZ.ne', Real.log_exp] at hlog
    have h0 : 0 ≤ Real.log (1 + 2 * M) := Real.log_nonneg (by linarith)
    have := mul_nonneg h0 he0
    linarith

end Hilbert16.OneRateLayers.PathSupply.OnPath

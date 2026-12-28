import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.AffineSum
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Blocks
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealClasses
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Rules
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Tail
/-!
# Real control at the last node and at uncapped free nodes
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

/-! ### Asymptotics of the anchor data -/

/-- Logarithmic gaps of the selected scales diverge along the subsequence. -/
theorem tendsto_gapAt (X : ExplicitFlagPaths A B) {i j : Fin m} (hij : i < j) :
    Tendsto (fun q => gapAt A (X.subsequence q) i j) atTop atTop := by
  have h1 : Tendsto (fun q => A.scale q j / A.scale q i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨A.hierarchy i j hij,
      Eventually.of_forall fun q => div_pos (A.positive q j) (A.positive q i)⟩
  have h2 := (Real.tendsto_log_nhdsGT_zero.comp h1).comp X.strictMono.tendsto_atTop
  have h3 := tendsto_neg_atBot_atTop.comp h2
  refine h3.congr fun q => ?_
  simp only [Function.comp_apply, gapAt]
  rw [Real.log_div (A.positive _ j).ne' (A.positive _ i).ne']
  ring

/-- On the range, `e^(u - a) ≥ e^(-B)`. -/
theorem exp_sub_anchor_ge {q : ℕ} {u : ℝ} (hu : startOf V q < u) :
    Real.exp (-B) ≤ Real.exp (u - anchorOf V q) := by
  apply Real.exp_le_exp.2
  have : startOf V q = anchorOf V q - B := rfl
  linarith

/-- An exponential gap with positive anchor value is large far out on every path. -/
theorem expGap_large {x₀ : ℕ → ℝ} (hx : ∀ q, 0 < x₀ q) (M : ℝ) :
    Tail (startOf V) (fun q u => M ≤ expGap (x₀ q) (anchorOf V q) u) := by
  refine Tail.of_eventually_u fun q => ?_
  have h : Tendsto (fun u => x₀ q * Real.exp (u - anchorOf V q)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-anchorOf V q) tendsto_id)
      |>.congr fun u => by simp [sub_eq_add_neg]).const_mul_atTop (hx q)
  exact (h.eventually_ge_atTop M).mono fun u hu => by unfold expGap; exact hu

/-- Far out on every path, `u - a ≤ e^u`. -/
theorem sub_anchor_le_exp :
    Tail (startOf V) (fun q u => 0 ≤ u ∧ anchorOf V q ≤ u ∧ u - anchorOf V q ≤ Real.exp u) := by
  refine (Tail.index_lt (fun q => |anchorOf V q| + 1)).mono fun q u _ hu => ?_
  have ha := neg_abs_le (anchorOf V q)
  have ha' := le_abs_self (anchorOf V q)
  have h0 : 0 ≤ u := by have := abs_nonneg (anchorOf V q); linarith
  have hq := Real.quadratic_le_exp_of_nonneg h0
  refine ⟨h0, by linarith, ?_⟩
  nlinarith [abs_nonneg (anchorOf V q)]

/-- Far out on every path, any fixed multiple of an exponential gap is below
`exp (e^u)`. -/
theorem expGap_le_exp_exp {x₀ : ℕ → ℝ} (hx : ∀ q, 0 < x₀ q) (c : ℝ) (hc : 0 < c) :
    Tail (startOf V) (fun q u => c * expGap (x₀ q) (anchorOf V q) u ≤ Real.exp (Real.exp u)) := by
  refine (Tail.index_lt (fun q => 2 * |Real.log (c * x₀ q) - anchorOf V q| + 2)).mono
    fun q u _ hu => ?_
  set e := Real.log (c * x₀ q) - anchorOf V q
  have he := le_abs_self e
  have he0 := abs_nonneg e
  have h0 : 0 ≤ u := by linarith
  have hq := Real.quadratic_le_exp_of_nonneg h0
  have hcx : 0 < c * x₀ q := mul_pos hc (hx q)
  have h1 : c * expGap (x₀ q) (anchorOf V q) u = Real.exp (e + u) := by
    unfold expGap
    rw [show e + u = Real.log (c * x₀ q) + (u - anchorOf V q) by simp only [e]; ring,
      Real.exp_add, Real.exp_log hcx]
    ring
  rw [h1]
  apply Real.exp_le_exp.2
  nlinarith

theorem deriv_add_smooth {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) {u : ℝ} :
    deriv (fun t => f t + g t) u = deriv f u + deriv g u :=
  ((((hf 1).differentiable (by norm_num) u).hasDerivAt).add
    (((hg 1).differentiable (by norm_num) u).hasDerivAt)).deriv

/-! ### Assembling the gap fields from the adjacent gap -/

theorem succNode_lt (i : Fin m) (h : i.val + 1 < m) : i < succNode i h := by
  simp [succNode, Fin.lt_def]

theorem succNode_le_of_lt {i j : Fin m} (h : i.val + 1 < m) (hij : i < j) : succNode i h ≤ j := by
  simp only [succNode, Fin.le_def]; simp only [Fin.lt_def] at hij; omega

/-- The gap fields at `i` follow from those of the adjacent gap and of the
successor. -/
theorem gap_fields_of_adjacent {i : Fin m} (h : i.val + 1 < m) (hsucc : Good V S (succNode i h))
    (hj : UJets V S (fun q => gapFun V q i (succNode i h)))
    (hl : ULarge V (fun q => gapFun V q i (succNode i h)))
    (hg : UGrowth V (fun q => gapFun V q i (succNode i h))) :
    (∀ j, i < j → UJets V S (fun q => gapFun V q i j)) ∧
      (∀ j, i < j → ULarge V (fun q => gapFun V q i j)) ∧
      (∀ j, i < j → UGrowth V (fun q => gapFun V q i j)) := by
  refine ⟨fun j hij => ?_, fun j hij => ?_, fun j hij => ?_⟩ <;>
  · rcases eq_or_lt_of_le (succNode_le_of_lt h hij) with heq | hlt
    · subst heq; assumption
    · first
        | exact hj.gap_add (hsucc.gap_jets j hlt) hl (hsucc.gap_large j hlt)
        | exact hl.gap_add (hsucc.gap_large j hlt)
        | exact hg.gap_add (hsucc.gap_growth j hlt)

/-! ### The last node -/

theorem good_last {l : Fin k} (hl : (F.freeNode l).val + 1 = m) : Good V S (F.freeNode l) := by
  have hf : ∀ q u, startOf V q < u → pathLog V q (F.freeNode l) u = expGap 1 0 u := by
    intro q u hu
    rw [pathLog_last V hl hu]; simp [expGap]
  refine ⟨⟨1, 0, zero_le_one, Tail.of_forall fun q u hu =>
      JetsAt.congr (hf q) hu (JetsAt.of_expGap one_pos)⟩,
    Tail.of_forall fun q u hu => by rw [pathLog_last V hl hu],
    Tail.of_forall fun q u hu => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_,
    fun h => absurd hl (by omega), fun hi => absurd ⟨l, rfl⟩ hi,
    fun h => absurd hl (by omega), fun h => absurd hl (by omega)⟩
  · show pathLog V q (F.freeNode l) u / 2 ≤ deriv (pathLog V q (F.freeNode l)) u
    rw [deriv_eq_of_eqOn (hf q) hu, deriv_expGap, hf q u hu]
    have : 0 < expGap 1 0 u := expGap_pos one_pos 0 u
    linarith
  all_goals
    exfalso; have := j.isLt; simp only [Fin.lt_def] at hj; omega

/-! ### Uncapped free nodes -/

theorem good_uncapped {l next : Fin k}
    (hnext : (F.freeNode next).val = (F.freeNode l).val + 1)
    (hcap : ¬ ∃ d c, CapOwner A (F.freeNode l) d c) (hsuccGood : Good V S (F.freeNode next)) :
    Good V S (F.freeNode l) := by
  have h : (F.freeNode l).val + 1 < m := by have := (F.freeNode next).isLt; omega
  have hsn : succNode (F.freeNode l) h = F.freeNode next := Fin.ext (by simp [succNode, hnext])
  set n := F.freeNode next with hn_def
  set gap : ℕ → ℝ := fun q => gapAt A (X.subsequence q) (F.freeNode l) n with hgap
  have hgap_pos : ∀ q, 0 < gap q := fun q => (rule_uncapped (X.rules q l) hnext hcap).1
  have hlt : F.freeNode l < n := by rw [← hsn]; exact succNode_lt _ h
  set x : ℕ → ℝ → ℝ := fun q => expGap (gap q) (anchorOf V q) with hx_def
  have hf : ∀ q u, startOf V q < u →
      pathLog V q (F.freeNode l) u = pathLog V q n u + x q u :=
    fun q u hu => pathLog_uncapped V hnext hcap hu
  have hgf : ∀ q u, startOf V q < u → gapFun V q (F.freeNode l) n u = x q u := by
    intro q u hu; unfold gapFun; rw [hf q u hu]; ring
  have hxlarge : ∀ M, Tail (startOf V) (fun q u => M ≤ x q u) := expGap_large hgap_pos
  have hxs : ∀ q, Smooth (x q) := fun q => expGap_smooth _ _
  have hxd : ∀ q u, deriv (x q) u = x q u := fun q u => by
    simp only [hx_def]; rw [deriv_expGap]
  have hfd : ∀ q u, startOf V q < u →
      deriv (pathLog V q (F.freeNode l)) u = deriv (pathLog V q n) u + x q u := by
    intro q u hu
    rw [deriv_eq_of_eqOn (hf q) hu, deriv_add_smooth (pathLog_smooth V q n) (hxs q), hxd]
  have hstart := Tail.start_ge (tendsto_startOf V) 0
  obtain ⟨Cn, Pn, hCn, hjn⟩ := hsuccGood.jets
  have hgapJets : UJets V S (fun q => gapFun V q (F.freeNode l) n) :=
    ⟨1, 0, zero_le_one, Tail.of_forall fun q u hu =>
      JetsAt.congr (hgf q) hu (JetsAt.of_expGap (hgap_pos q))⟩
  have hgapLarge : ULarge V (fun q => gapFun V q (F.freeNode l) n) := fun M =>
    (hxlarge M).mono fun q u hu hM => by simp only; rw [hgf q u hu]; exact hM
  have hgapGrowth : UGrowth V (fun q => gapFun V q (F.freeNode l) n) := by
    refine ((hxlarge 0).mono fun q u hu h0 => ?_)
    simp only
    rw [deriv_eq_of_eqOn (hgf q) hu, hgf q u hu, hxd]
    linarith
  have hsuccGood' : Good V S (succNode (F.freeNode l) h) := by rw [hsn]; exact hsuccGood
  obtain ⟨gj, gl, gg⟩ := gap_fields_of_adjacent h hsuccGood' (by rw [hsn]; exact hgapJets)
    (by rw [hsn]; exact hgapLarge) (by rw [hsn]; exact hgapGrowth)
  refine ⟨⟨Cn + 1, max Pn 0, by linarith, ?_⟩, ?_, ?_, gj, gl, gg, fun h' => ?_,
    fun hi => absurd ⟨l, rfl⟩ hi, fun h' => ?_, fun h' => ?_⟩
  · -- jets
    refine ((hjn.and (hxlarge 1)).and (hsuccGood.exp_le.and hstart)).mono
      fun q u hu ⟨⟨hj, hx1⟩, he, hu0⟩ => ?_
    have hn1 : 1 ≤ pathLog V q n u := (Real.one_le_exp hu0.le).trans he
    exact JetsAt.congr (hf q) hu (hj.add (JetsAt.of_expGap (hgap_pos q)) hn1 hx1
      (pathLog_smooth V q n) (hxs q))
  · -- exp_le
    refine (hsuccGood.exp_le.and (hxlarge 0)).mono fun q u hu ⟨he, hx0⟩ => ?_
    rw [hf q u hu]; linarith
  · -- growth
    refine (hsuccGood.growth.and (hxlarge 0)).mono fun q u hu ⟨hg, hx0⟩ => ?_
    simp only at hg ⊢
    rw [hfd q u hu, hf q u hu]; linarith
  · -- adjacent speed
    refine ⟨2, (hsuccGood.growth.and ((hxlarge 1).and (hsuccGood.exp_le.and hstart))).mono
      fun q u hu ⟨hg, hx1, he, hu0⟩ => ?_⟩
    rw [hsn]
    simp only at hg
    rw [deriv_eq_of_eqOn (hgf q) hu, hgf q u hu, hxd, div_self (by linarith)]
    have : 1 ≤ Real.exp u := Real.one_le_exp hu0.le
    linarith
  · -- logarithmic gap bound
    refine ⟨2, ((hsuccGood.exp_le.and hstart).and sub_anchor_le_exp).mono
      fun q u hu ⟨⟨he, hu0⟩, _, hau, hua'⟩ => ?_⟩
    rw [hsn, hgf q u hu]
    have hE : entering V q (F.freeNode l) = Real.log (2 + gap q) := by
      unfold entering FreePath.exceptional
      rw [V.same_exceptional q, (rule_uncapped (X.rules q l) hnext hcap).2.1]
    rw [hE]
    have hg0 := hgap_pos q
    have hE1 : 1 ≤ Real.exp (u - anchorOf V q) := Real.one_le_exp (by linarith)
    have h1 : 1 + x q u ≤ (2 + gap q) * Real.exp (u - anchorOf V q) := by
      simp only [hx_def, expGap]
      nlinarith
    have hpos : 0 < 1 + x q u := by have := expGap_pos hg0 (anchorOf V q) u; simp only [hx_def]; linarith
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h2
    have h4 : 0 ≤ Real.log (2 + gap q) := Real.log_nonneg (by linarith)
    linarith
  · -- entering speed
    refine ⟨4, by norm_num, (hsuccGood.growth.and (hsuccGood.exp_le)).mono
      fun q u hu ⟨hg, he⟩ hC => ?_⟩
    have hE : entering V q (F.freeNode l) = Real.log (2 + gap q) := by
      unfold entering FreePath.exceptional
      rw [V.same_exceptional q, (rule_uncapped (X.rules q l) hnext hcap).2.1]
    have hg2 : 2 ≤ gap q := by
      rw [hE] at hC
      have h4 : Real.exp 4 < 2 + gap q := by
        rw [← Real.exp_log (show 0 < 2 + gap q by linarith [hgap_pos q])]
        exact Real.exp_lt_exp.2 hC
      have : (4 : ℝ) ≤ Real.exp 4 := by have := Real.add_one_le_exp (4 : ℝ); linarith
      linarith
    rw [hE, Real.exp_log (by linarith), hfd q u hu]
    simp only at hg
    have hfn : 0 ≤ deriv (pathLog V q n) u := by
      have := Real.exp_pos u; linarith
    simp only [hx_def, expGap]
    have := Real.exp_pos (u - anchorOf V q)
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
    nlinarith

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

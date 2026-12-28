import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.TunedFreePath
/-! # A free path started earlier

The free rules are global formulas with real coefficients, so the free logarithms of a path which follows them are real
on the whole real line and at least the clock `e^u` there. The free nodes are read from them, and the dependent nodes
from the dependency identity with the same smooth real backgrounds. So the same free logarithms, anchor and marks form a
free path with any earlier start; its real reference data are the old ones after the old start, and it follows the same
rules with a calibration of the caps at a later column.
Source: `02-flags.tex:288–336,352–364,389–392`; `04-calculus.tex:41–43,735–742`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint
open scoped Classical ContDiff

variable {m k : ℕ} {F : FlagSignature m k}

private theorem chain_terminal_after {l : Fin k} {length : ℕ}
    (chain : Fin (length + 1) → Fin m) (first : (chain 0).val = (F.freeNode l).val + 1)
    (links : ∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)) :
    F.freeNode l < chain (Fin.last length) := by
  have after (j : ℕ) (bound : j ≤ length) : F.freeNode l < chain ⟨j, by omega⟩ := by
    induction j with
    | zero =>
      have zero : (⟨0, by omega⟩ : Fin (length + 1)) = 0 := Fin.ext rfl
      rw [zero]
      exact Fin.lt_def.mpr (by omega)
    | succ j ih =>
      exact (ih (by omega)).trans (links ⟨j, by omega⟩).2.1
  exact after length le_rfl

private theorem le_exp_iterate (n : ℕ) (y : ℝ) : y ≤ (Real.exp^[n]) y := by
  induction n generalizing y with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (by linarith [Real.add_one_le_exp y] : y ≤ Real.exp y).trans (ih _)

private theorem cexp_iterate_real (n : ℕ) (r : ℝ) : (Complex.exp^[n]) (r : ℂ) = ((Real.exp^[n] r : ℝ) : ℂ) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← Complex.ofReal_exp]
    exact ih _

private theorem chain_value {r gap a u : ℝ} (positive : 0 < gap) {f g : ℂ} (hf : f = r)
    (formula : g = f + (gap : ℂ) * Complex.exp ((u : ℂ) - (a : ℂ))) (low : Real.exp u ≤ r) :
    ∃ v : ℝ, g = v ∧ Real.exp u ≤ v := by
  refine ⟨r + gap * Real.exp (u - a), ?_, ?_⟩
  · rw [formula, hf]
    push_cast
    ring
  · have := mul_pos positive (Real.exp_pos (u - a))
    linarith

private theorem cap_value {r c t x₀ a u : ℝ} (positive : 0 < t) (amplitude : 0 < x₀) {f g h : ℂ} (hf : f = r)
    (hc : h = c) (formula : g = f + ((t : ℂ) * Complex.exp h) *
      (1 - Complex.exp (-(((x₀ : ℂ) * Complex.exp ((u : ℂ) - (a : ℂ))) / ((t : ℂ) * Complex.exp h)))))
    (low : Real.exp u ≤ r) : ∃ v : ℝ, g = v ∧ Real.exp u ≤ v := by
  refine ⟨r + (t * Real.exp c) * (1 - Real.exp (-((x₀ * Real.exp (u - a)) / (t * Real.exp c)))), ?_, ?_⟩
  · rw [formula, hf, hc]
    push_cast
    ring
  · have yPos : 0 < t * Real.exp c := mul_pos positive (Real.exp_pos c)
    have xPos : 0 < x₀ * Real.exp (u - a) := mul_pos amplitude (Real.exp_pos _)
    have small : Real.exp (-((x₀ * Real.exp (u - a)) / (t * Real.exp c))) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos xPos yPos))
    have := mul_pos yPos (sub_pos.mpr small)
    linarith

private theorem tower_value {r x₀ a u : ℝ} {n : ℕ} (amplitude : 0 < x₀) {f g : ℂ} (hf : f = r)
    (formula : g = ((Complex.exp^[n]) (Complex.exp f ^ 2)) ^ 2 + (x₀ : ℂ) * Complex.exp ((u : ℂ) - (a : ℂ)))
    (low : Real.exp u ≤ r) : ∃ v : ℝ, g = v ∧ Real.exp u ≤ v := by
  refine ⟨((Real.exp^[n]) (Real.exp r ^ 2)) ^ 2 + x₀ * Real.exp (u - a), ?_, ?_⟩
  · rw [formula, hf, ← Complex.ofReal_exp, ← Complex.ofReal_pow, cexp_iterate_real]
    push_cast
    ring
  · have r0 : 0 ≤ r := (Real.exp_pos u).le.trans low
    have e1 : 1 ≤ Real.exp r := Real.one_le_exp r0
    have sq : Real.exp r ≤ Real.exp r ^ 2 := by nlinarith
    have w1 : Real.exp r ^ 2 ≤ (Real.exp^[n]) (Real.exp r ^ 2) := le_exp_iterate _ _
    have w2 : (Real.exp^[n]) (Real.exp r ^ 2) ≤ ((Real.exp^[n]) (Real.exp r ^ 2)) ^ 2 := by nlinarith
    have er : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have := mul_pos amplitude (Real.exp_pos (u - a))
    linarith

/-- On the whole real line the free logarithms of a path which follows the global rules are real and at least the
clock. Source: `02-flags.tex:288–336,389–392`. -/
theorem _root_.Hilbert16.Blueprint.FreePath.freeLog_real_clock (P : FreePath F) (rules : FollowsFreeRules P) (l : Fin k) (u : ℝ) :
    ∃ r : ℝ, P.freeLog (u : ℂ) l = r ∧ Real.exp u ≤ r := by
  obtain ⟨A, q, B, tuning, rules⟩ := rules
  suffices all : ∀ distance (l : Fin k), m - (F.freeNode l).val = distance →
      ∃ r : ℝ, P.freeLog (u : ℂ) l = r ∧ Real.exp u ≤ r from all _ l rfl
  intro distance
  induction distance using Nat.strong_induction_on with
  | h distance earlier =>
    intro l depth
    have later (j : Fin k) (after : F.freeNode l < F.freeNode j) :
        ∃ r : ℝ, P.freeLog (u : ℂ) j = r ∧ Real.exp u ≤ r :=
      earlier _ (by have := Fin.lt_def.mp after; have := (F.freeNode j).isLt; omega) j rfl
    rcases rules l with ⟨_, smallest⟩ | ⟨next, adjacent, uncapped | capped⟩ |
      ⟨length, chain, terminal, _, first, last, links, amplitude, _, tower⟩
    · exact ⟨Real.exp u, by rw [(smallest u).1, Complex.ofReal_exp], le_rfl⟩
    · obtain ⟨_, positive, _, formula⟩ := uncapped
      obtain ⟨r, hr, low⟩ := later next (Fin.lt_def.mpr (by omega))
      exact chain_value positive hr (formula u) low
    · obtain ⟨d, child, owner, positive, _, _, _, _, amplitude, formula⟩ := capped
      obtain ⟨r, hr, low⟩ := later next (Fin.lt_def.mpr (by omega))
      obtain ⟨c, hc, -⟩ := later child owner.2.2.1
      exact cap_value positive amplitude hr hc (formula u) low
    · have after : F.freeNode l < F.freeNode terminal := last ▸ chain_terminal_after chain first links
      obtain ⟨r, hr, low⟩ := later terminal after
      exact tower_value amplitude hr (tower u) low

/-- The real reference logarithms on the whole line: the free nodes from the free logarithms, the dependent nodes from
the dependency identity. -/
def extendedReferenceLog (P : FreePath F) (i : Fin m) (t : ℝ) : ℝ :=
  if h : i ∈ Set.range F.freeNode then (P.freeLog (t : ℂ) h.choose).re
  else
    (∑ j : Fin m, if later : i < j then F.coefficient i j * Real.exp (extendedReferenceLog P j t) else 0) +
      P.referenceBackground t i
termination_by m - i.val
decreasing_by
  have lt := Fin.lt_def.mp later
  omega

theorem extendedReferenceLog_free (P : FreePath F) (l : Fin k) (t : ℝ) :
    extendedReferenceLog P (F.freeNode l) t = (P.freeLog (t : ℂ) l).re := by
  have h : F.freeNode l ∈ Set.range F.freeNode := Set.mem_range_self l
  rw [extendedReferenceLog, dif_pos h]
  have same : h.choose = l := F.freeNode.injective h.choose_spec
  rw [same]

theorem extendedReferenceLog_dependent (P : FreePath F) {i : Fin m} (dependent : i ∉ Set.range F.freeNode)
    (t : ℝ) : extendedReferenceLog P i t =
      ∑ j, F.coefficient i j * Real.exp (extendedReferenceLog P j t) + P.referenceBackground t i := by
  rw [extendedReferenceLog, dif_neg dependent]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases later : i < j
  · simp only [dif_pos later]
  · simp only [dif_neg later, F.triangular i j (le_of_not_gt later), zero_mul]

theorem extendedReferenceLog_smooth (P : FreePath F) (rules : FollowsFreeRules P) (i : Fin m) :
    ContDiff ℝ (⊤ : ℕ∞) (extendedReferenceLog P i) := by
  suffices all : ∀ d (j : Fin m), m - j.val = d → ContDiff ℝ (⊤ : ℕ∞) (extendedReferenceLog P j) from all _ i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro j depth
    by_cases hj : j ∈ Set.range F.freeNode
    · obtain ⟨l, rfl⟩ := hj
      have whole : ContDiff ℂ (⊤ : ℕ∞) (fun z => P.freeLog z l) := by
        rw [contDiff_iff_contDiffAt]
        intro z
        exact (((ContinuousLinearMap.proj l : ComplexSpace k →L[ℂ] ℂ).analyticAt _).comp
          (FreePath.analytic_freeLog_of_followsFreeRules P rules z (mem_univ z))).contDiffAt
      have line : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => P.freeLog (t : ℂ) l) :=
        (whole.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
      have form : extendedReferenceLog P (F.freeNode l) = fun t : ℝ => (P.freeLog (t : ℂ) l).re :=
        funext fun t => extendedReferenceLog_free P l t
      rw [form]
      exact Complex.reCLM.contDiff.comp line
    have formula : extendedReferenceLog P j = fun t =>
        (∑ l : Fin m, if j < l then F.coefficient j l * Real.exp (extendedReferenceLog P l t) else 0) +
          P.referenceBackground t j := by
      funext t
      rw [extendedReferenceLog, dif_neg hj]
      simp only [dite_eq_ite]
    rw [formula]
    apply (ContDiff.sum fun l _ => ?_).add (contDiff_pi.mp P.referenceBackground_smooth j)
    by_cases jl : j < l
    · have lt := Fin.lt_def.mp jl
      simpa only [if_pos jl, Function.comp_apply] using
        contDiff_const.mul (Real.contDiff_exp.comp (ih (m - l.val) (by omega) l rfl))
    · simp only [if_neg jl]
      exact contDiff_const

/-- After the start of the path the extended reference logarithms are the given ones. -/
theorem extendedReferenceLog_eq (P : FreePath F) (i : Fin m) {t : ℝ} (past : P.start < t) :
    extendedReferenceLog P i t = P.referenceLog i t := by
  suffices all : ∀ d (j : Fin m), m - j.val = d → extendedReferenceLog P j t = P.referenceLog j t from all _ i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro j depth
    by_cases hj : j ∈ Set.range F.freeNode
    · obtain ⟨l, rfl⟩ := hj
      rw [extendedReferenceLog_free, P.free_agreement l t past]
    rw [extendedReferenceLog_dependent P hj, P.dependent_agreement j t past hj]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases jl : j < l
    · have lt := Fin.lt_def.mp jl
      rw [ih (m - l.val) (by omega) l rfl]
    · rw [F.triangular j l (le_of_not_gt jl), zero_mul, zero_mul]

/-- The free node of the smallest scale is the clock. -/
theorem _root_.Hilbert16.Blueprint.FreePath.smallest_clock (P : FreePath F) (rules : FollowsFreeRules P) {l : Fin k}
    (smallest : F.freeNode l = P.smallestNode) (z : ℂ) : P.freeLog z l = Complex.exp z := by
  obtain ⟨A, q, B, tuning, rules⟩ := rules
  have top := P.smallest_last
  rcases rules l with ⟨_, formula⟩ | ⟨next, adjacent, _⟩ | ⟨length, chain, terminal, _, first, _⟩
  · exact (formula z).1
  · have := (F.freeNode next).isLt
    rw [smallest] at adjacent
    omega
  · have := (chain 0).isLt
    rw [smallest] at first
    omega

/-- The path with the same free logarithms, anchor, backgrounds and marks, started at an earlier time.
Source: `02-flags.tex:288–336,352–364`; `04-calculus.tex:41–43,735–742`. -/
def _root_.Hilbert16.Blueprint.FreePath.earlierStart (P : FreePath F) (rules : FollowsFreeRules P) (s : ℝ) (before : s < P.anchor) :
    FreePath F where
  domain := univ
  domain_open := isOpen_univ
  start := s
  ray := fun _ _ => mem_univ _
  anchor := P.anchor
  anchor_after_start := before
  freeLog := P.freeLog
  freeLog_analytic := FreePath.analytic_freeLog_of_followsFreeRules P rules
  freeLog_real := fun u _ i => by
    obtain ⟨r, hr, -⟩ := P.freeLog_real_clock rules i u
    rw [hr, Complex.ofReal_im]
  referenceBackground := P.referenceBackground
  referenceBackground_smooth := P.referenceBackground_smooth
  referenceLog := extendedReferenceLog P
  referenceLog_smooth := extendedReferenceLog_smooth P rules
  free_agreement := fun i u _ => extendedReferenceLog_free P i u
  dependent_agreement := fun _ u _ dependent => extendedReferenceLog_dependent P dependent u
  smallestNode := P.smallestNode
  smallest_last := P.smallest_last
  smallest_free := P.smallest_free
  smallest_log := fun u _ => by
    obtain ⟨l, hl⟩ := P.smallest_free
    rw [← hl, extendedReferenceLog_free, P.smallest_clock rules hl, ← Complex.ofReal_exp, Complex.ofReal_re]
  uncappedAnchor := P.uncappedAnchor
  uncapped_positive := P.uncapped_positive

/-- After the old start the earlier path has the old reference logarithms. -/
theorem _root_.Hilbert16.Blueprint.FreePath.earlierStart_referenceLog (P : FreePath F) (rules : FollowsFreeRules P) {s : ℝ}
    (before : s < P.anchor) (i : Fin m) {t : ℝ} (past : P.start < t) :
    (P.earlierStart rules s before).referenceLog i t = P.referenceLog i t :=
  extendedReferenceLog_eq P i past

/-- The scale of a free node of the earlier path is at least the exponential of the clock. -/
theorem _root_.Hilbert16.Blueprint.FreePath.earlierStart_scale_clock (P : FreePath F) (rules : FollowsFreeRules P) {s : ℝ}
    (before : s < P.anchor) (l : Fin k) (u : ℝ) :
    Real.exp (Real.exp u) ≤ (P.earlierStart rules s before).scale (F.freeNode l) u := by
  obtain ⟨r, hr, low⟩ := P.freeLog_real_clock rules l u
  change Real.exp (Real.exp u) ≤ Real.exp (extendedReferenceLog P (F.freeNode l) u)
  rw [extendedReferenceLog_free, hr, Complex.ofReal_re]
  exact Real.exp_le_exp.mpr low

private theorem calibration_column {k : ℕ} (tuning : Fin k → ℝ) :
    ∃ U : ℝ, ∀ l, 0 < tuning l → Real.exp (-(Real.exp U / 4)) ≤ tuning l := by
  set S := ∑ l, |Real.log (tuning l)|
  refine ⟨Real.log (4 * S + 1), fun l positive => ?_⟩
  have S0 : 0 ≤ S := Finset.sum_nonneg fun l _ => abs_nonneg _
  have one : |Real.log (tuning l)| ≤ S :=
    Finset.single_le_sum (f := fun l => |Real.log (tuning l)|) (fun l _ => abs_nonneg _) (Finset.mem_univ l)
  rw [Real.exp_log (by linarith)]
  have : -((4 * S + 1) / 4) ≤ Real.log (tuning l) := by
    have := neg_abs_le (Real.log (tuning l))
    linarith
  calc Real.exp (-((4 * S + 1) / 4)) ≤ Real.exp (Real.log (tuning l)) := Real.exp_le_exp.mpr this
    _ = tuning l := Real.exp_log positive

/-- The earlier path follows the same rules, with the caps calibrated at a later column.
Source: `02-flags.tex:288–336,389–392`. -/
theorem _root_.Hilbert16.Blueprint.FreePath.earlierStart_rules (P : FreePath F) (rules : FollowsFreeRules P) {s : ℝ} (before : s < P.anchor)
    {A : FlagSequence F} {q : ℕ} {B : ℝ} {tuning : Fin k → ℝ} (given : ∀ l, GlobalFreeNodeRule A q P B tuning l) :
    ∃ B' : ℝ, ∀ l, GlobalFreeNodeRule A q (P.earlierStart rules s before) B' tuning l := by
  obtain ⟨U, calibrated⟩ := calibration_column tuning
  refine ⟨P.anchor - U, fun l => ?_⟩
  have column : (P.earlierStart rules s before).anchor - (P.anchor - U) = U := by
    change P.anchor - (P.anchor - U) = U
    ring
  have cap (child : Fin k) (positive : 0 < tuning l) :
      Real.rpow ((P.earlierStart rules s before).scale (F.freeNode child)
        ((P.earlierStart rules s before).anchor - (P.anchor - U))) (-(1 / 4 : ℝ)) ≤ tuning l := by
    rw [column]
    have large := P.earlierStart_scale_clock rules before child U
    have scalePos : 0 < (P.earlierStart rules s before).scale (F.freeNode child) U := Real.exp_pos _
    change ((P.earlierStart rules s before).scale (F.freeNode child) U) ^ (-(1 / 4 : ℝ)) ≤ tuning l
    rw [Real.rpow_def_of_pos scalePos]
    refine le_trans ?_ (calibrated l positive)
    apply Real.exp_le_exp.mpr
    have logLarge : Real.exp U ≤ Real.log ((P.earlierStart rules s before).scale (F.freeNode child) U) := by
      rw [← Real.log_exp (Real.exp U)]
      exact Real.log_le_log (Real.exp_pos _) large
    linarith
  rcases given l with smallest | ⟨next, adjacent, uncapped | capped⟩ | tower
  · exact Or.inl smallest
  · exact Or.inr (Or.inl ⟨next, adjacent, Or.inl uncapped⟩)
  · obtain ⟨d, child, owner, positive, narrow, _, rest⟩ := capped
    exact Or.inr (Or.inl ⟨next, adjacent, Or.inr ⟨d, child, owner, positive, narrow, cap child positive, rest⟩⟩)
  · exact Or.inr (Or.inr tower)

theorem _root_.Hilbert16.Blueprint.FreePath.earlierStart_followsFreeRules (P : FreePath F) (rules : FollowsFreeRules P) {s : ℝ}
    (before : s < P.anchor) : FollowsFreeRules (P.earlierStart rules s before) := by
  obtain ⟨A, q, B, tuning, given⟩ := rules
  obtain ⟨B', rules'⟩ := P.earlierStart_rules ⟨A, q, B, tuning, given⟩ before given
  exact ⟨A, q, B', tuning, rules'⟩

theorem _root_.Hilbert16.Blueprint.FreePath.earlierStart_tuned (P : FreePath F) (tuned : TunedFreeRules P) {s : ℝ} (before : s < P.anchor) :
    TunedFreeRules (P.earlierStart tuned.follows s before) := by
  obtain ⟨A, q, B, tuning, given, small⟩ := tuned
  obtain ⟨B', rules'⟩ := P.earlierStart_rules ⟨A, q, B, tuning, given⟩ before given
  exact ⟨A, q, B', tuning, rules', small⟩

#print axioms FreePath.freeLog_real_clock
#print axioms extendedReferenceLog_smooth
#print axioms extendedReferenceLog_eq
#print axioms FreePath.earlierStart
#print axioms FreePath.earlierStart_referenceLog
#print axioms FreePath.earlierStart_followsFreeRules
#print axioms FreePath.earlierStart_tuned

end Hilbert16.CleanRoom

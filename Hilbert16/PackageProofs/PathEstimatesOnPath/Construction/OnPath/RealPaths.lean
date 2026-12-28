import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCap
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealClasses
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealTower
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Rules
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Tail
/-!
# Real formulas of the selected paths

On the forward range after `anchor - B`, the real logarithms of a controlled
variation of the explicit paths are given by the continuation rules at free
nodes and by the triangular relations with the varied backgrounds at
dependent nodes.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

theorem complex_exp_iterate_ofReal (n : ℕ) (x : ℝ) :
    (Complex.exp^[n]) (x : ℂ) = ((Real.exp^[n]) x : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, Complex.ofReal_exp]

/-- Variations whose angular ranges are controlled from the first member on.
Every individual member of general variations is a member of such variations of
the explicit paths from the member `first` on (`shiftVariations`). -/
class FirstZero {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
    {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J) : Prop where
  first_eq : V.first = 0

theorem first_le {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
    {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J) [FirstZero V]
    (q : ℕ) : V.first ≤ q := by
  rw [FirstZero.first_eq (V := V)]; exact Nat.zero_le q

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J)

/-- The real logarithms of the varied paths. -/
def pathLog (q : ℕ) (i : Fin m) : ℝ → ℝ := (V.path q).referenceLog i

/-- The start `anchor - B` of the estimate ranges. -/
def startOf (q : ℕ) : ℝ := (V.path q).anchor - B

/-- The anchor of the `q`-th path. -/
def anchorOf (q : ℕ) : ℝ := (V.path q).anchor

theorem anchorOf_eq (q : ℕ) : anchorOf V q = (X.path q).anchor := V.same_anchor q

theorem startOf_eq (q : ℕ) : startOf V q = anchorOf V q - B := rfl

theorem tendsto_anchorOf : Tendsto (anchorOf V) atTop atTop := by
  have : anchorOf V = fun q => (X.path q).anchor := funext (anchorOf_eq V)
  rw [this]; exact X.anchors_diverge

theorem tendsto_startOf : Tendsto (startOf V) atTop atTop :=
  tendsto_atTop_add_const_right _ (-B) (tendsto_anchorOf V) |>.congr (fun q => by
    simp [startOf, anchorOf, sub_eq_add_neg])

theorem V_start_lt (q : ℕ) : (V.path q).start < startOf V q := V.backstep q

theorem X_start_lt (q : ℕ) : (X.path q).start < startOf V q := by
  have := X.backstep q
  rw [startOf, V.same_anchor q]; exact this

theorem pathLog_smooth (q : ℕ) (i : Fin m) : Smooth (pathLog V q i) :=
  fun n => ((V.path q).referenceLog_smooth i).of_le (by exact_mod_cast le_top)

/-- On the ray the free logarithms are real and equal the real logarithms. -/
theorem freeLog_eq_ofReal (q : ℕ) (l : Fin k) {u : ℝ} (hu : startOf V q < u) :
    (V.path q).freeLog u l = ((pathLog V q (F.freeNode l) u : ℝ) : ℂ) := by
  have hu' : (V.path q).start < u := (V_start_lt V q).trans hu
  apply Complex.ext
  · rw [Complex.ofReal_re]; exact ((V.path q).free_agreement l u hu').symm
  · rw [Complex.ofReal_im]; exact (V.path q).freeLog_real u hu' l

theorem ray_mem_X (q : ℕ) {u : ℝ} (hu : startOf V q < u) : (u : ℂ) ∈ (X.path q).domain :=
  (X.path q).ray u ((X_start_lt V q).trans hu)

theorem freeLog_X (q : ℕ) : (X.path q).freeLog = (V.path q).freeLog := (V.same_free q).symm

section Formulas

variable {q : ℕ} {l : Fin k} {u : ℝ}

theorem pathLog_last (hl : (F.freeNode l).val + 1 = m) (hu : startOf V q < u) :
    pathLog V q (F.freeNode l) u = Real.exp u := by
  have h := (rule_last (X.rules q l) hl).1 u (ray_mem_X V q hu)
  rw [freeLog_X, freeLog_eq_ofReal V q l hu, ← Complex.ofReal_exp] at h
  exact_mod_cast h

theorem pathLog_uncapped {next : Fin k} (hnext : (F.freeNode next).val = (F.freeNode l).val + 1)
    (hcap : ¬ ∃ d c, CapOwner A (F.freeNode l) d c) (hu : startOf V q < u) :
    pathLog V q (F.freeNode l) u = pathLog V q (F.freeNode next) u +
      expGap (gapAt A (X.subsequence q) (F.freeNode l) (F.freeNode next)) (anchorOf V q) u := by
  have h := (rule_uncapped (X.rules q l) hnext hcap).2.2 u (ray_mem_X V q hu)
  rw [freeLog_X, freeLog_eq_ofReal V q l hu, freeLog_eq_ofReal V q next hu,
    ← anchorOf_eq V q] at h
  unfold expGap
  have : ((pathLog V q (F.freeNode next) u +
      gapAt A (X.subsequence q) (F.freeNode l) (F.freeNode next) *
        Real.exp (u - anchorOf V q) : ℝ) : ℂ) =
      ((pathLog V q (F.freeNode next) u : ℝ) : ℂ) +
        ((gapAt A (X.subsequence q) (F.freeNode l) (F.freeNode next) : ℝ) : ℂ) *
          Complex.exp ((u : ℂ) - (anchorOf V q : ℂ)) := by
    push_cast; rfl
  rw [← this] at h
  exact_mod_cast h

/-- The input of a cap from its anchor gap and anchor cap value. -/
def capInput (g y : ℝ) : ℝ := y * Real.log (y / (y - g))

/-- The cap input is at least the anchor gap. -/
theorem capInput_ge {g y : ℝ} (hg : 0 < g) (hgy : g < y) : g ≤ capInput g y := by
  unfold capInput
  have hy : 0 < y := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hy (by linarith : 0 < y - g))
  rw [inv_div] at h1
  have h2 : 1 - (y - g) / y = g / y := by field_simp; ring
  rw [h2] at h1
  have := mul_le_mul_of_nonneg_left h1 hy.le
  rwa [mul_div_cancel₀ _ hy.ne'] at this

theorem pathLog_capped {next : Fin k} (hnext : (F.freeNode next).val = (F.freeNode l).val + 1)
    {d : Fin m} {c : Fin k} (hcap : CapOwner A (F.freeNode l) d c) (hu : startOf V q < u) :
    pathLog V q (F.freeNode l) u = pathLog V q (F.freeNode next) u +
      capFun (capInput (gapAt A (X.subsequence q) (F.freeNode l) (F.freeNode next))
          (X.tuning q l * A.scale (X.subsequence q) (F.freeNode c)))
        (anchorOf V q) (X.tuning q l) (pathLog V q (F.freeNode c)) u := by
  have h := (rule_capped (X.rules q l) hnext hcap).formula u (ray_mem_X V q hu)
  rw [freeLog_X, freeLog_eq_ofReal V q l hu, freeLog_eq_ofReal V q next hu,
    freeLog_eq_ofReal V q c hu, ← anchorOf_eq V q] at h
  apply Complex.ofReal_injective
  rw [h]
  unfold capFun expGap capInput
  push_cast
  ring

theorem pathLog_boundary {length : ℕ} {chain : Fin (length + 1) → Fin m} {terminal : Fin k}
    (hb : BoundaryRule A (X.subsequence q) (X.path q) l length chain terminal)
    (hu : startOf V q < u) :
    pathLog V q (F.freeNode l) u = towerFun length (pathLog V q (F.freeNode terminal)) u +
      expGap (Real.log (A.scale (X.subsequence q) (F.freeNode l)) -
        ((Real.exp^[length - 1]) (A.scale (X.subsequence q) (F.freeNode terminal) ^ 2)) ^ 2)
        (anchorOf V q) u := by
  have h := hb.formula u (ray_mem_X V q hu)
  rw [freeLog_X, freeLog_eq_ofReal V q l hu, freeLog_eq_ofReal V q terminal hu,
    ← anchorOf_eq V q] at h
  apply Complex.ofReal_injective
  rw [h, ← Complex.ofReal_exp (pathLog V q (F.freeNode terminal) u), ← Complex.ofReal_pow,
    complex_exp_iterate_ofReal]
  unfold towerFun expGap
  push_cast
  ring

theorem pathLog_dependent {d : Fin m} (hd : d ∉ Set.range F.freeNode) (hu : startOf V q < u) :
    pathLog V q d u = ∑ j, F.coefficient d j * Real.exp (pathLog V q j u) +
      (V.path q).referenceBackground u d :=
  (V.path q).dependent_agreement d u ((V_start_lt V q).trans hu) hd

end Formulas

/-! ### Transfer of derivatives through identities on the range -/

theorem iteratedDeriv_eq_of_eqOn {f g : ℝ → ℝ} {s : ℝ} (h : ∀ t, s < t → f t = g t) (n : ℕ)
    {u : ℝ} (hu : s < u) : iteratedDeriv n f u = iteratedDeriv n g u := by
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [Ioi_mem_nhds hu] with t ht using h t ht

theorem deriv_eq_of_eqOn {f g : ℝ → ℝ} {s : ℝ} (h : ∀ t, s < t → f t = g t) {u : ℝ}
    (hu : s < u) : deriv f u = deriv g u := by
  have := iteratedDeriv_eq_of_eqOn h 1 hu
  simpa [iteratedDeriv_one] using this

theorem JetsAt.congr {S : ℕ} {C : ℝ} {P : ℕ} {f g : ℝ → ℝ} {s u : ℝ}
    (h : ∀ t, s < t → f t = g t) (hu : s < u) (hg : JetsAt S C P g u) : JetsAt S C P f u := by
  intro r hr hrS
  rw [iteratedDeriv_eq_of_eqOn h r hu, h u hu]
  exact hg r hr hrS

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

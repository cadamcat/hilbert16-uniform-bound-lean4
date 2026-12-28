import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.GrowthLabels
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.DerivAtlas
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Growth of derivative tails

Source: 03-separation.tex:93–103; 04-calculus.tex:245–313,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Set Filter
open Classical
open scoped Topology BigOperators Classical Finset

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem dg_logPlusNorm_zero : logPlusNorm (0 : ℂ) = 0 := by
  simp [logPlusNorm]

private theorem dg_norm_le_exp (z : ℂ) : ‖z‖ ≤ Real.exp (logPlusNorm z) := by
  have hpos : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
    _ = Real.exp (Real.log (max 1 ‖z‖)) := (Real.exp_log hpos).symm
    _ = Real.exp (logPlusNorm z) := rfl

private theorem dg_log_ofReal_le_abs (t : ℝ) : logPlusNorm (t : ℂ) ≤ |t| := by
  have hn : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [logPlusNorm, hn]
  by_cases h : |t| ≤ 1
  · rw [max_eq_left h, Real.log_one]
    exact abs_nonneg _
  · have h1 : 1 ≤ |t| := le_of_not_ge h
    rw [max_eq_right h1]
    have hpos : 0 < |t| := lt_of_lt_of_le zero_lt_one h1
    exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)

private theorem dg_log_two_le_one : Real.log 2 ≤ 1 := by
  have h : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem dg_two_mul_log_le {x : ℝ} (hx : 1 ≤ x) : 2 * Real.log x ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  by_cases h2 : x ≤ 2
  · have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
    nlinarith
  · have hx2 : 2 < x := lt_of_not_ge h2
    have hdiv : 0 < x / 2 := div_pos hx0 (by norm_num)
    have hlog2 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos hdiv
    have hmul : Real.log x = Real.log (x / 2) + Real.log 2 := by
      rw [← Real.log_mul (ne_of_gt hdiv) (by norm_num : (2 : ℝ) ≠ 0)]
      exact congrArg Real.log (by field_simp)
    nlinarith [dg_log_two_le_one, hmul, hlog2]

private theorem dg_log_max_eq {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    Real.log (max X Y) = max (Real.log X) (Real.log Y) := by
  rcases le_total X Y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hX h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hY h)]

private theorem dg_log_add (a b : ℂ) :
    logPlusNorm (a + b) ≤ Real.log 2 + max (logPlusNorm a) (logPlusNorm b) := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hMge : (1 : ℝ) ≤ max (max 1 ‖a‖) (max 1 ‖b‖) :=
    le_trans (le_max_left 1 ‖a‖) (le_max_left _ _)
  have hbound : max 1 ‖a + b‖ ≤ 2 * max (max 1 ‖a‖) (max 1 ‖b‖) := by
    apply max_le
    · linarith
    · have e1 : ‖a‖ ≤ max (max 1 ‖a‖) (max 1 ‖b‖) :=
        le_trans (le_max_right 1 ‖a‖) (le_max_left _ _)
      have e2 : ‖b‖ ≤ max (max 1 ‖a‖) (max 1 ‖b‖) :=
        le_trans (le_max_right 1 ‖b‖) (le_max_right _ _)
      linarith [h1]
  have hpos : (0 : ℝ) < max 1 ‖a + b‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMpos : (0 : ℝ) < max (max 1 ‖a‖) (max 1 ‖b‖) := lt_of_lt_of_le zero_lt_one hMge
  have hlog : Real.log (max 1 ‖a + b‖) ≤ Real.log (2 * max (max 1 ‖a‖) (max 1 ‖b‖)) :=
    Real.log_le_log hpos hbound
  have hexpand : Real.log (2 * max (max 1 ‖a‖) (max 1 ‖b‖))
      = Real.log 2 + max (logPlusNorm a) (logPlusNorm b) := by
    have ha : (0 : ℝ) < max 1 ‖a‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hb : (0 : ℝ) < max 1 ‖b‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [Real.log_mul (by norm_num) (ne_of_gt hMpos), dg_log_max_eq ha hb]
    rfl
  exact hlog.trans hexpand.le

private theorem dg_log_mul (a b : ℂ) : logPlusNorm (a * b) ≤ logPlusNorm a + logPlusNorm b := by
  have h1 : max 1 ‖a * b‖ ≤ max 1 ‖a‖ * max 1 ‖b‖ := by
    rcases le_total (1 : ℝ) ‖a * b‖ with h | h
    · rw [max_eq_right h, norm_mul]
      exact mul_le_mul (le_max_right 1 ‖a‖) (le_max_right 1 ‖b‖) (norm_nonneg _)
        (le_trans (zero_le_one : (0 : ℝ) ≤ 1) (le_max_left 1 ‖a‖))
    · rw [max_eq_left h]
      have g1 : (1 : ℝ) ≤ max 1 ‖a‖ := le_max_left _ _
      have g2 : (1 : ℝ) ≤ max 1 ‖b‖ := le_max_left _ _
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max 1 ‖a‖ * max 1 ‖b‖ :=
          mul_le_mul g1 g2 zero_le_one (le_trans zero_le_one g1)
  have hpos : (0 : ℝ) < max 1 ‖a * b‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha : (0 : ℝ) < max 1 ‖a‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb : (0 : ℝ) < max 1 ‖b‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc logPlusNorm (a * b) = Real.log (max 1 ‖a * b‖) := rfl
    _ ≤ Real.log (max 1 ‖a‖ * max 1 ‖b‖) := Real.log_le_log hpos h1
    _ = logPlusNorm a + logPlusNorm b := by
      rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hb)]
      rfl

private theorem dg_map_sum_toFinset {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (l : List ι) (hl : l.Nodup) (f : ι → M) :
    (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl' : l.Nodup := hl.of_cons
    have ha : a ∉ l.toFinset := by simpa [List.mem_toFinset] using hl.notMem
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert ha]
    exact congrArg (f a + ·) (ih hl')

private theorem dg_list_sum_eq_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    (s.toList.map f).sum = ∑ i ∈ s, f i := by
  rw [dg_map_sum_toFinset _ (Finset.nodup_toList s)]
  simp [Finset.toList_toFinset]

private theorem dg_norm_listSum_le (L : List ℂ) {B : ℝ} (hB : ∀ a ∈ L, ‖a‖ ≤ B) :
    ‖L.sum‖ ≤ (L.length : ℝ) * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have htail : ∀ b ∈ L, ‖b‖ ≤ B := fun b hb => hB b (List.mem_cons_of_mem a hb)
    rw [List.sum_cons, List.length_cons]
    calc ‖a + L.sum‖ ≤ ‖a‖ + ‖L.sum‖ := norm_add_le _ _
      _ ≤ B + (L.length : ℝ) * B := add_le_add (hB a List.mem_cons_self) (ih htail)
      _ = ((L.length + 1 : ℕ) : ℝ) * B := by push_cast; ring

private theorem dg_log_listSum (L : List ℂ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a ∈ L, logPlusNorm a ≤ B) :
    logPlusNorm L.sum ≤ Real.log (max (L.length : ℝ) 1) + B := by
  by_cases hlen : L.length = 0
  · have hnil : L = [] := List.length_eq_zero_iff.mp hlen
    subst hnil
    simp only [List.sum_nil, dg_logPlusNorm_zero, List.length_nil, Nat.cast_zero,
      max_eq_right (zero_le_one : (0 : ℝ) ≤ 1), Real.log_one, zero_add]
    exact hB
  · have hposL : 1 ≤ L.length := Nat.one_le_iff_ne_zero.mpr hlen
    have hposR : (1 : ℝ) ≤ L.length := by exact_mod_cast hposL
    have hExp : (1 : ℝ) ≤ Real.exp B := by simpa [Real.exp_zero] using Real.exp_le_exp.mpr hB
    have hnorm : ‖L.sum‖ ≤ (L.length : ℝ) * Real.exp B :=
      dg_norm_listSum_le L (fun a ha => (dg_norm_le_exp a).trans (Real.exp_le_exp.mpr (h a ha)))
    have hprod : (1 : ℝ) ≤ (L.length : ℝ) * Real.exp B :=
      hExp.trans (le_mul_of_one_le_left (Real.exp_pos _).le hposR)
    have hpos : (0 : ℝ) < max 1 ‖L.sum‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    calc logPlusNorm L.sum = Real.log (max 1 ‖L.sum‖) := rfl
      _ ≤ Real.log ((L.length : ℝ) * Real.exp B) := Real.log_le_log hpos (max_le hprod hnorm)
      _ = Real.log (L.length : ℝ) + B := by
        rw [Real.log_mul (ne_of_gt (lt_of_lt_of_le zero_lt_one hposR)) (Real.exp_pos _).ne', Real.log_exp]
      _ = Real.log (max (L.length : ℝ) 1) + B := by rw [max_eq_left hposR]

private theorem dg_log_finsetSum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, logPlusNorm (f i) ≤ B) :
    logPlusNorm (∑ i ∈ s, f i) ≤ Real.log (max ((#s : ℕ) : ℝ) 1) + B := by
  have hsum : (s.toList.map f).sum = ∑ i ∈ s, f i := dg_list_sum_eq_finset s f
  have hlen : s.toList.length = #s := Finset.length_toList s
  have hlog := dg_log_listSum (s.toList.map f) hB (by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact hf i (Finset.mem_toList.mp hi))
  simpa [hsum, hlen] using hlog

private theorem dg_jet_const_zero {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    complexIndependentJet w (fun _ : ComplexSpace d => (0 : ℂ)) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    funext x
    simp only [complexIndependentJet]
    rw [ih, fderiv_const_apply (0 : ℂ)]
    simp

private theorem dg_jet_congr {d : ℕ} {f g : ComplexSpace d → ℂ} (h : f = g)
    (w : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    complexIndependentJet w f x = complexIndependentJet w g x := by
  subst h; rfl

private theorem dg_jet_diff {d : ℕ} {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (u : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    DifferentiableAt ℝ (complexIndependentJet u f) x := by
  exact ((independentJet_smooth hU hf u).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

private theorem dg_jet_add_cons {d : ℕ} (slot : ComplexDerivativeSlot d)
    (rest : List (ComplexDerivativeSlot d)) (f g : ComplexSpace d → ℂ) (x : ComplexSpace d)
    (hfg : complexIndependentJet rest (fun z => f z + g z) =ᶠ[𝓝 x]
      fun y => complexIndependentJet rest f y + complexIndependentJet rest g y)
    (hf : DifferentiableAt ℝ (complexIndependentJet rest f) x)
    (hg : DifferentiableAt ℝ (complexIndependentJet rest g) x) :
    complexIndependentJet (slot :: rest) (fun z => f z + g z) x
      = complexIndependentJet (slot :: rest) f x + complexIndependentJet (slot :: rest) g x := by
  show fderiv ℝ (complexIndependentJet rest (fun z => f z + g z)) x _ = _
  rw [hfg.fderiv_eq, fderiv_fun_add hf hg, add_apply]
  simp only [complexIndependentJet]

private theorem dg_jet_add {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f g : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y)
    (hg : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u g) y) :
    ∀ x ∈ D, complexIndependentJet w (fun z => f z + g z) x
      = complexIndependentJet w f x + complexIndependentJet w g x := by
  induction w with
  | nil => intro x _; rfl
  | cons slot rest ih =>
    intro x hx
    exact dg_jet_add_cons slot rest f g x
      (by filter_upwards [hD.mem_nhds hx] with y hy using ih y hy) (hf rest x hx) (hg rest x hx)

private theorem dg_list_smooth {d : ℕ} (L : List (ComplexSpace d → ℂ)) (U : Set (ComplexSpace d))
    (hL : ∀ F ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) F U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (L.map (fun F => F y)).sum) U := by
  induction L with
  | nil => simpa using contDiffOn_const (c := (0 : ℂ))
  | cons F L ih =>
    have htail := ih (fun G hG => hL G (List.mem_cons_of_mem F hG))
    simpa [List.map_cons, List.sum_cons] using (hL F List.mem_cons_self).add htail

private theorem dg_jet_listSum {d : ℕ} (L : List (ComplexSpace d → ℂ)) (U : Set (ComplexSpace d))
    (hU : IsOpen U) (hL : ∀ F ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (w : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet w (fun y => (L.map (fun F => F y)).sum) x =
      (L.map (fun F => complexIndependentJet w F x)).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact congrFun (dg_jet_const_zero w) x
  | cons F L ih =>
    have hF := hL F List.mem_cons_self
    have htail : ∀ G ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) G U :=
      fun G hG => hL G (List.mem_cons_of_mem F hG)
    have hsum := dg_list_smooth L U htail
    have hfun : (fun y => ((F :: L).map (fun G => G y)).sum) =
        (fun y => F y + (L.map (fun G => G y)).sum) := by
      funext y; simp [List.map_cons, List.sum_cons]
    rw [hfun, dg_jet_add w F (fun y => (L.map (fun G => G y)).sum) U hU
      (fun u y hy => dg_jet_diff hU hF u hy) (fun u y hy => dg_jet_diff hU hsum u hy) x hx,
      List.map_cons, List.sum_cons]
    exact congrArg _ (ih htail)

private theorem dg_jet_finsetSum {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → ComplexSpace d → ℂ) (U : Set (ComplexSpace d)) (hU : IsOpen U)
    (hF : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    (w : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet w (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, complexIndependentJet w (F i) x := by
  let L : List (ComplexSpace d → ℂ) := s.toList.map F
  have hL : ∀ G ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) G U := by
    intro G hG
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hG
    exact hF i (Finset.mem_toList.mp hi)
  have hfun : (fun y => ∑ i ∈ s, F i y) = (fun y => (L.map (fun G => G y)).sum) := by
    funext y
    have hmap : (L.map (fun G => G y)).sum = (s.toList.map (fun i => F i y)).sum := by
      simp [L, List.map_map]
    rw [hmap, dg_list_sum_eq_finset]
  rw [dg_jet_congr hfun, dg_jet_listSum L U hU hL w hx]
  have hmap : (L.map (fun G => complexIndependentJet w G x)).sum =
      (s.toList.map (fun i => complexIndependentJet w (F i) x)).sum := by
    simp [L, List.map_map]
  rw [hmap, dg_list_sum_eq_finset]

private theorem dg_fderiv_mul_pair {d : ℕ} (A B : ComplexSpace d → ℂ) (x v : ComplexSpace d)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    fderiv ℝ (fun y => A y * B y) x v = fderiv ℝ A x v * B x + A x * fderiv ℝ B x v := by
  rw [fderiv_fun_mul hA hB, add_apply]
  show A x • fderiv ℝ B x v + B x • fderiv ℝ A x v = _
  rw [smul_eq_mul, smul_eq_mul]
  ring

private def dg_wordSplits {d : ℕ} :
    List (ComplexDerivativeSlot d) → List (List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d))
  | [] => [([], [])]
  | slot :: rest => (dg_wordSplits rest).map (fun p => (slot :: p.1, p.2))
      ++ (dg_wordSplits rest).map (fun p => (p.1, slot :: p.2))

private theorem dg_wordSplits_card {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    (dg_wordSplits w).length = 2 ^ w.length := by
  induction w with
  | nil => simp [dg_wordSplits]
  | cons slot rest ih =>
    simp only [dg_wordSplits, List.length_append, List.length_map, List.length_cons, ih]
    rw [pow_succ, mul_comm, two_mul]

private theorem dg_wordSplits_sublist {d : ℕ} (w : List (ComplexDerivativeSlot d)) :
    ∀ p ∈ dg_wordSplits w, p.1.Sublist w ∧ p.2.Sublist w := by
  induction w with
  | nil =>
    intro p hp
    simp only [dg_wordSplits, List.mem_singleton] at hp
    subst hp
    exact ⟨List.Sublist.refl _, List.Sublist.refl _⟩
  | cons slot rest ih =>
    intro p hp
    simp only [dg_wordSplits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨h1, h2⟩ := ih q hq
      exact ⟨List.Sublist.cons_cons slot h1, List.Sublist.cons slot h2⟩
    · obtain ⟨h1, h2⟩ := ih q hq
      exact ⟨List.Sublist.cons slot h1, List.Sublist.cons_cons slot h2⟩

set_option maxHeartbeats 2000000 in
private theorem dg_jet_mul {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f g : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y)
    (hg : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u g) y) :
    ∀ x ∈ D, complexIndependentJet w (fun z => f z * g z) x
      = ((dg_wordSplits w).map fun p =>
          complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum := by
  induction w with
  | nil =>
    intro x _
    simp only [dg_wordSplits, complexIndependentJet, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
  | cons slot rest ih =>
    intro x hx
    simp only [dg_wordSplits]
    have hnear : complexIndependentJet rest (fun z => f z * g z) =ᶠ[𝓝 x]
        fun y => ((dg_wordSplits rest).map fun p =>
          complexIndependentJet p.1 f y * complexIndependentJet p.2 g y).sum := by
      filter_upwards [hD.mem_nhds hx] with y hy using ih y hy
    have hdiffSum : ∀ (L : List (List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d))),
        DifferentiableAt ℝ (fun y => (L.map fun p =>
          complexIndependentJet p.1 f y * complexIndependentJet p.2 g y).sum) x := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        have hsplit : (fun y => (((p :: L).map fun q =>
            complexIndependentJet q.1 f y * complexIndependentJet q.2 g y).sum))
            = (fun y => (complexIndependentJet p.1 f y * complexIndependentJet p.2 g y)
              + (L.map fun q =>
                complexIndependentJet q.1 f y * complexIndependentJet q.2 g y).sum) := by
          funext y; simp [List.map_cons, List.sum_cons]
        have hT : DifferentiableAt ℝ
            (fun y => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y) x :=
          (hf p.1 x hx).mul (hg p.2 x hx)
        rw [hsplit]
        exact hT.add ihL
    have key2 : ∀ (L : List (List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d))),
        fderiv ℝ (fun y => (L.map fun p =>
          complexIndependentJet p.1 f y * complexIndependentJet p.2 g y).sum) x
          (Pi.single slot.1 (if slot.2 then Complex.I else 1))
        = (L.map fun p =>
          complexIndependentJet (slot :: p.1) f x * complexIndependentJet p.2 g x
          + complexIndependentJet p.1 f x * complexIndependentJet (slot :: p.2) g x).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        have hp : fderiv ℝ (fun y => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y) x
            (Pi.single slot.1 (if slot.2 then Complex.I else 1))
            = complexIndependentJet (slot :: p.1) f x * complexIndependentJet p.2 g x
            + complexIndependentJet p.1 f x * complexIndependentJet (slot :: p.2) g x :=
          dg_fderiv_mul_pair _ _ _ _ (hf p.1 x hx) (hg p.2 x hx)
        have hsplit : (fun y => (((p :: L).map fun q =>
            complexIndependentJet q.1 f y * complexIndependentJet q.2 g y).sum))
            = (fun y => (complexIndependentJet p.1 f y * complexIndependentJet p.2 g y)
              + (L.map fun q =>
                complexIndependentJet q.1 f y * complexIndependentJet q.2 g y).sum) := by
          funext y; simp [List.map_cons, List.sum_cons]
        have hT : DifferentiableAt ℝ
            (fun y => complexIndependentJet p.1 f y * complexIndependentJet p.2 g y) x :=
          (hf p.1 x hx).mul (hg p.2 x hx)
        rw [hsplit, fderiv_fun_add hT (hdiffSum L), add_apply, hp, ihL, List.map_cons, List.sum_cons]
    have hsplit_sum : ∀ (L : List (List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d))),
        (L.map fun p => complexIndependentJet (slot :: p.1) f x * complexIndependentJet p.2 g x
          + complexIndependentJet p.1 f x * complexIndependentJet (slot :: p.2) g x).sum
        = (L.map fun p => complexIndependentJet (slot :: p.1) f x * complexIndependentJet p.2 g x).sum
        + (L.map fun p => complexIndependentJet p.1 f x * complexIndependentJet (slot :: p.2) g x).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL =>
        simp only [List.map_cons, List.sum_cons, ihL]
        ac_rfl
    have hcollapseF : ∀ (L : List (List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d))),
        (((L.map fun p => (slot :: p.1, p.2)).map fun p =>
          complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum)
        = (L.map fun p => complexIndependentJet (slot :: p.1) f x * complexIndependentJet p.2 g x).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL => simp only [List.map_cons, List.sum_cons, ihL]
    have hcollapseG : ∀ (L : List (List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d))),
        (((L.map fun p => (p.1, slot :: p.2)).map fun p =>
          complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum)
        = (L.map fun p => complexIndependentJet p.1 f x * complexIndependentJet (slot :: p.2) g x).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p L ihL => simp only [List.map_cons, List.sum_cons, ihL]
    have hbridge : ∀ (L : List (List (ComplexDerivativeSlot d) × List (ComplexDerivativeSlot d))),
        ((((L.map fun p => (slot :: p.1, p.2)) ++ (L.map fun p => (p.1, slot :: p.2))).map fun p =>
          complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum)
        = (L.map fun p => complexIndependentJet (slot :: p.1) f x * complexIndependentJet p.2 g x
          + complexIndependentJet p.1 f x * complexIndependentJet (slot :: p.2) g x).sum := by
      intro L
      rw [List.map_append, List.sum_append, hcollapseF L, hcollapseG L]
      exact (hsplit_sum L).symm
    show fderiv ℝ (complexIndependentJet rest (fun z => f z * g z)) x _ = _
    rw [hnear.fderiv_eq, key2 (dg_wordSplits rest), hbridge (dg_wordSplits rest)]

private theorem dg_log_leibniz {d : ℕ} (w : List (ComplexDerivativeSlot d))
    (f g : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y)
    (hg : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u g) y)
    {x : ComplexSpace d} (hx : x ∈ D) {Bf Bg : ℝ} (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hfB : ∀ u, u.Sublist w → logPlusNorm (complexIndependentJet u f x) ≤ Bf)
    (hgB : ∀ u, u.Sublist w → logPlusNorm (complexIndependentJet u g x) ≤ Bg) :
    logPlusNorm (complexIndependentJet w (fun z => f z * g z) x)
      ≤ (w.length : ℝ) * Real.log 2 + Bf + Bg := by
  rw [dg_jet_mul w f g D hD hf hg x hx]
  have hB : 0 ≤ Bf + Bg := add_nonneg hBf hBg
  have hterms : ∀ a ∈ ((dg_wordSplits w).map fun p =>
      complexIndependentJet p.1 f x * complexIndependentJet p.2 g x),
      logPlusNorm a ≤ Bf + Bg := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hs1, hs2⟩ := dg_wordSplits_sublist w p hp
    exact (dg_log_mul _ _).trans (add_le_add (hfB _ hs1) (hgB _ hs2))
  have hlog := dg_log_listSum _ hB hterms
  have hmaplen : ((dg_wordSplits w).map fun p =>
      complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).length =
      (dg_wordSplits w).length := by
    rw [List.length_map]
  have hlen : ((dg_wordSplits w).length : ℝ) = ((2 ^ w.length : ℕ) : ℝ) := by
    exact_mod_cast dg_wordSplits_card w
  have hpos : (1 : ℝ) ≤ ((2 ^ w.length : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hloglen : Real.log (max ((dg_wordSplits w).length : ℝ) 1) = (w.length : ℝ) * Real.log 2 := by
    rw [hlen, max_eq_left hpos]
    have hpow : ((2 ^ w.length : ℕ) : ℝ) = (2 : ℝ) ^ w.length := by norm_cast
    rw [hpow, Real.log_pow]
  calc logPlusNorm (((dg_wordSplits w).map fun p =>
          complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).sum)
      ≤ Real.log (max (((dg_wordSplits w).map fun p =>
          complexIndependentJet p.1 f x * complexIndependentJet p.2 g x).length : ℝ) 1) + (Bf + Bg) := hlog
    _ = Real.log (max ((dg_wordSplits w).length : ℝ) 1) + (Bf + Bg) := by rw [hmaplen]
    _ = (w.length : ℝ) * Real.log 2 + Bf + Bg := by rw [hloglen]; ring

private theorem dg_jet_const_mul {d : ℕ} (w : List (ComplexDerivativeSlot d)) (c : ℂ)
    (f : ComplexSpace d → ℂ) (D : Set (ComplexSpace d)) (hD : IsOpen D)
    (hcf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u (fun y => c * f y)) y)
    (hf : ∀ u y, y ∈ D → DifferentiableAt ℝ (complexIndependentJet u f) y) :
    ∀ x ∈ D, complexIndependentJet w (fun y => c * f y) x = c * complexIndependentJet w f x := by
  induction w with
  | nil => intro x _; rfl
  | cons s₀ ss ih =>
    intro x hx
    have heq : complexIndependentJet ss (fun y => c * f y) =ᶠ[𝓝 x]
        fun y => c * complexIndependentJet ss f y := by
      filter_upwards [hD.mem_nhds hx] with y hy using ih y hy
    have key : fderiv ℝ (complexIndependentJet ss (fun y => c * f y)) x
        = fderiv ℝ (fun y => c * complexIndependentJet ss f y) x :=
      ((((hcf ss x hx).hasFDerivAt).congr_of_eventuallyEq heq.symm).fderiv).symm
    show fderiv ℝ (complexIndependentJet ss (fun y => c * f y)) x _ = _
    rw [key, fderiv_const_mul (hf ss x hx), smul_apply, smul_eq_mul]
    simp only [complexIndependentJet]

private theorem dg_cast_jet {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot d)) (z : ℂ) :
    (h ▸ E).jet word z = E.jet word z := by subst h; rfl

private theorem dg_cast_lift {d : ℕ} {g g' : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (h : g = g') (E : LiftedEvaluation g D input) :
    (h ▸ E).lift = E.lift := by subst h; rfl

private theorem dg_cast_value {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    (r : g.Representative) : g.value r = g'.value (h ▸ r) := by subst h; rfl

private theorem dg_cast_tag {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    (r : g.Representative) : g'.tag (h ▸ r) = g.tag r := by subst h; rfl

private theorem dg_cast_mem {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    (r : g.Representative) {y : ComplexSpace d} (hy : y ∈ g.domain r) :
    y ∈ g'.domain (h ▸ r) := by subst h; exact hy

private theorem dg_cast_const {d : ℕ} {g : LiftedFunction Tag d} {c : ℂ}
    (h : g = liftedConstant Tag d c) (r : g.Representative) : g.value r = fun _ => c := by
  subst h; rfl

private theorem dg_cast_mul {d : ℕ} {g g0 : LiftedFunction Tag d} {c : ℂ}
    (h : g = liftedMul (liftedConstant Tag d c) g0) (r : g.Representative) (y : ComplexSpace d) :
    g.value r y = c * g0.value (h ▸ r).repG y := by subst h; rfl

private theorem dg_cast_mul_mem {d : ℕ} {g g0 : LiftedFunction Tag d} {c : ℂ}
    (h : g = liftedMul (liftedConstant Tag d c) g0) (r : g.Representative)
    {y : ComplexSpace d} (hy : y ∈ g.domain r) :
    y ∈ g0.domain (h ▸ r).repG ∧ g0.tag (h ▸ r).repG = g.tag r := by
  subst h
  exact ⟨hy.2, r.coherentG⟩

private theorem dg_cast_add_value {d : ℕ} {F G g : LiftedFunction Tag d}
    (h : g = liftedAdd F G) (r : g.Representative) (y : ComplexSpace d) :
    g.value r y = F.value (h ▸ r).repF y + G.value (h ▸ r).repG y := by subst h; rfl

private theorem dg_cast_add_mem {d : ℕ} {F G g : LiftedFunction Tag d}
    (h : g = liftedAdd F G) (r : g.Representative) {y : ComplexSpace d} (hy : y ∈ g.domain r) :
    y ∈ F.domain (h ▸ r).repF ∧ y ∈ G.domain (h ▸ r).repG := by subst h; exact hy

private theorem dg_cast_add_tag {d : ℕ} {F G g : LiftedFunction Tag d}
    (h : g = liftedAdd F G) (r : g.Representative) :
    F.tag (h ▸ r).repF = g.tag r ∧ G.tag (h ▸ r).repG = g.tag r := by
  subst h
  exact ⟨r.coherentF, r.coherentG⟩

private theorem dg_add_jet {d : ℕ} (F G : LiftedFunction Tag d)
    (R : (liftedAdd F G).Representative) (w : List (ComplexDerivativeSlot d))
    {x : ComplexSpace d} (hx : x ∈ (liftedAdd F G).domain R) :
    complexIndependentJet w ((liftedAdd F G).value R) x
      = complexIndependentJet w (F.value R.repF) x + complexIndependentJet w (G.value R.repG) x := by
  have hU : IsOpen ((liftedAdd F G).domain R) := (liftedAdd F G).domain_open R
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (F.value R.repF) ((liftedAdd F G).domain R) :=
    (F.smooth R.repF).mono Set.inter_subset_left
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) (G.value R.repG) ((liftedAdd F G).domain R) :=
    (G.smooth R.repG).mono Set.inter_subset_right
  have hfun : (liftedAdd F G).value R = fun y => F.value R.repF y + G.value R.repG y := rfl
  rw [dg_jet_congr hfun]
  exact dg_jet_add w _ _ _ hU (fun u y hy => dg_jet_diff hU hF u hy)
    (fun u y hy => dg_jet_diff hU hG u hy) x hx

private theorem dg_slot_jet {d : ℕ} (g : LiftedFunction Tag d) (slot : ComplexDerivativeSlot d)
    (R : (liftedIndependentJet g [slot]).Representative) (w : List (ComplexDerivativeSlot d))
    (x : ComplexSpace d) :
    complexIndependentJet w ((liftedIndependentJet g [slot]).value R) x
      = complexIndependentJet (w ++ [slot]) (g.value R) x :=
  congrFun (independentJet_append w [slot] (g.value R)) x

private theorem dg_scale_re_positive {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j i : Fin m} {z : ℂ}
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

private theorem dg_exceptional_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

private theorem dg_entering_nonnegative {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact dg_exceptional_nonnegative P _
  · exact le_rfl

private theorem dg_one_le_belowSide_scale {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).belowSide) {c : ℝ} (hc : G.constant ≤ c)
    (hf : 720 * c + 1 ≤ P.referenceLog j z.re) :
    1 ≤ ((G.determination sign j).scale j z).re := by
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hbuf := G.inward_buffer sign j z hdom hz.2
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re :=
    Finset.sum_nonneg fun i hi =>
      (dg_scale_re_positive G (le_of_lt (Finset.mem_filter.mp hi).2) hdom).le
  have hW : 0 ≤ G.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re := mul_nonneg G.sideWeight_positive.le hsum
  set f := P.referenceLog j z.re with hfdef
  have hf1 : 1 < f := G.reference_positive sign j j z.re hdom.1
  have hf0 : 0 < f := lt_trans zero_lt_one hf1
  have hc0 := G.constant_positive
  have hcpos : 0 < c := lt_of_lt_of_le hc0 hc
  have hrpow : Real.rpow f (G.sidePower + 1) ≤ f ^ 5 := by
    have h5 : Real.rpow f (5 : ℝ) = f ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast f 5
    rw [← h5]
    exact Real.rpow_le_rpow_of_exponent_le hf1.le (by linarith [G.sidePower_upper])
  have hrpow_pos : 0 < Real.rpow f (G.sidePower + 1) := Real.rpow_pos_of_pos hf0 _
  have hmain : P.scale j z.re / (G.constant * Real.rpow f (G.sidePower + 1)) ≤
      ((G.determination sign j).scale j z).re := by linarith
  have hexp : f ^ 6 / 720 ≤ Real.exp f := by
    have := Real.pow_div_factorial_le_exp (x := f) hf0.le 6
    simpa [Nat.factorial] using this
  have hbig : G.constant * f ^ 5 ≤ Real.exp f := by
    have h1 : G.constant * f ^ 5 ≤ c * f ^ 5 := mul_le_mul_of_nonneg_right hc (by positivity)
    have h2 : c * f ^ 5 ≤ f ^ 6 / 720 := by
      have hf5 : 0 ≤ f ^ 5 := by positivity
      have : 720 * c ≤ f := by linarith
      calc c * f ^ 5 = (720 * c) * f ^ 5 / 720 := by ring
        _ ≤ f * f ^ 5 / 720 := by gcongr
        _ = f ^ 6 / 720 := by ring
    linarith
  have hden : 0 < G.constant * Real.rpow f (G.sidePower + 1) := mul_pos hc0 hrpow_pos
  have hscale : P.scale j z.re = Real.exp f := rfl
  calc (1 : ℝ) ≤ P.scale j z.re / (G.constant * Real.rpow f (G.sidePower + 1)) := by
        rw [le_div_iff₀ hden, one_mul, hscale]
        exact (mul_le_mul_of_nonneg_left hrpow hc0.le).trans hbig
    _ ≤ _ := hmain

private theorem dg_k_abs {K Sre Sent : ℝ} (hSre : 0 ≤ Sre) (hSent : 0 ≤ Sent) {v : ℝ}
    (hv : v ≤ K * Sre + K * Sent) : v ≤ |K| * (Sre + Sent) := by
  have hS : 0 ≤ Sre + Sent := add_nonneg hSre hSent
  calc v ≤ K * Sre + K * Sent := hv
    _ = K * (Sre + Sent) := by ring
    _ ≤ |K| * (Sre + Sent) := mul_le_mul_of_nonneg_right (le_abs_self K) hS

private theorem dg_log_weaken {a b c d C v : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hv : v ≤ Real.log (max a 1) + c + C) : v ≤ Real.log (max b 1) + d + C := by
  have hmax : max a 1 ≤ max b 1 :=
    max_le (hab.trans (le_max_left _ _)) (le_max_right _ _)
  have hpos : (0 : ℝ) < max a 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  linarith [Real.log_le_log hpos hmax]

section

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m} {π : Space p.val}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
  (slot : ComplexDerivativeSlot (n + k))
  (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)

private def dg_qs (level : Fin (m + 1)) : List (Fin m) :=
  (bandsFrom p).toList.filter fun q => q.val < level.val

private def dg_mixed (sign : Bool) (level : Fin (m + 1)) (μ : Space level.val)
    (qs : List (Fin m)) : LiftedFunction Tag (n + k) :=
  qs.foldr (fun q acc =>
      liftedAdd
        (liftedRawProduct (weightFamily T.atlas p π q)
          (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign level μ) acc)
    (liftedConstant Tag (n + k) 0)

private def dg_sumCards (sign : Bool) (level : Fin (m + 1)) (μ : Space level.val)
    (qs : List (Fin m)) : ℕ :=
  (qs.map fun q => #(mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ)).sum

private def dg_coords (sign : Bool) (level : Fin (m + 1)) (μ : Space level.val)
    (qs : List (Fin m)) : ℝ :=
  (qs.map fun q => ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ,
    ∑ l, |pr.1 l|).sum

private theorem dg_cost_eq (sign : Bool) (level : Fin (m + 1)) (μ : Space level.val)
    (qs : List (Fin m)) :
    (dg_sumCards T slot σ sign level μ qs : ℝ) + dg_coords T slot σ sign level μ qs =
      (qs.map fun q => ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ,
        (1 + ∑ l, |pr.1 l|)).sum := by
  induction qs with
  | nil => simp [dg_sumCards, dg_coords]
  | cons q qs ih =>
    simp only [dg_sumCards, dg_coords, List.map_cons, List.sum_cons, Nat.cast_add]
    have hsplit : ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ,
        (1 + ∑ l, |pr.1 l|) =
        (#(mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ) : ℝ) +
          ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ, ∑ l, |pr.1 l| := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have ih' :
        ((qs.map fun q => #(mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ)).sum : ℝ) +
          (qs.map fun q => ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ,
            ∑ l, |pr.1 l|).sum =
          (qs.map fun q => ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ,
            (1 + ∑ l, |pr.1 l|)).sum := by
      simpa [dg_sumCards, dg_coords] using ih
    rw [hsplit, ← ih']
    ring

private theorem dg_support_le (Lq : PacketRequest m n k b) {sign : Bool} {level : Fin (m + 1)}
    {μ : Space level.val} (hlab : (sign, ⟨level, μ⟩) ∈ tailGrowthLabels Lq) :
    (dg_sumCards T slot σ sign level μ (dg_qs (p := p) level) : ℝ) + dg_coords T slot σ sign level μ (dg_qs (p := p) level) ≤
      (tailGrowthLabels Lq).sum fun x => ∑ q : Fin m,
        ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q x.1 x.2.1 x.2.2,
          (1 + ∑ l, |pr.1 l|) := by
  set qs := dg_qs (p := p) level
  have hnodup : qs.Nodup :=
    List.Nodup.sublist List.filter_sublist (Finset.nodup_toList (bandsFrom p))
  rw [dg_cost_eq T slot σ]
  let f : Fin m → ℝ := fun q =>
    ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ, (1 + ∑ l, |pr.1 l|)
  have hlist : (qs.map f).sum = ∑ q ∈ qs.toFinset, f q := dg_map_sum_toFinset qs hnodup f
  have hf0 : ∀ q, 0 ≤ f q := by
    intro q
    exact Finset.sum_nonneg fun _ _ =>
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have huniv : ∑ q ∈ qs.toFinset, f q ≤ ∑ q : Fin m, f q :=
    Finset.sum_le_univ_sum_of_nonneg hf0
  have hlabel : (∑ q : Fin m, f q) ≤
      (tailGrowthLabels Lq).sum fun x => ∑ q : Fin m,
        ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q x.1 x.2.1 x.2.2,
          (1 + ∑ l, |pr.1 l|) := by
    have hnonneg : ∀ x ∈ tailGrowthLabels Lq, 0 ≤
        (fun x => ∑ q : Fin m,
          ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q x.1 x.2.1 x.2.2,
            (1 + ∑ l, |pr.1 l|)) x := by
      intro x _
      exact Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ =>
          add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hsummand : (∑ q : Fin m, f q) =
        (fun x : Bool × PacketLabel m => ∑ q : Fin m,
          ∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q x.1 x.2.1 x.2.2,
            (1 + ∑ l, |pr.1 l|)) (sign, ⟨level, μ⟩) := rfl
    simpa [hsummand] using Finset.single_le_sum hnonneg hlab
  exact (hlist.symm ▸ huniv).trans hlabel

private theorem dg_band_zero {sign : Bool} {level : Fin (m + 1)} {μ : Space level.val} {q : Fin m}
    (hcard : #(mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ) = 0)
    (Rb : (liftedRawProduct (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign level μ).Representative)
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) :
    complexIndependentJet word ((liftedRawProduct (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign level μ).value Rb) x = 0 := by
  let A := weightFamily T.atlas p π q
  let B := prefixFamily ((symAtlas T.atlas σ) q) q 0
  have : IsEmpty (RawProductIndex A B sign level μ) := ⟨fun r => by
    have hr : r.1 ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ := r.2
    rw [Finset.card_eq_zero.mp hcard] at hr
    exact Finset.notMem_empty _ hr⟩
  have hfun : (liftedRawProduct A B sign level μ).value Rb = fun _ => (0 : ℂ) := by
    funext y
    simp only [liftedRawProduct, RawProductRepresentative.value]
    exact Fintype.sum_empty _
  rw [dg_jet_congr hfun]
  exact congrFun (dg_jet_const_zero word) x

private theorem dg_tail_out_mem (Lq : PacketRequest m n k b) {sign : Bool} {j : Fin m}
    {μ : Space j.val} (hlab : (sign, ⟨j.castSucc, μ⟩) ∈ Lq.labels) :
    (sign, ⟨j.castSucc, μ⟩) ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq).labels :=
  Finset.mem_union_left _ (Finset.mem_union_left _ hlab)

private theorem dg_tail_slot_mem (Lq : PacketRequest m n k b)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ Lq.derivatives) :
    word ++ [slot] ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq).derivatives := by
  show word ++ [slot] ∈ slotWords slot Lq.derivatives
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨word, hw, rfl⟩)

private theorem dg_tail_sub_mem (Lq : PacketRequest m n k b)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ Lq.derivatives)
    {u : List (ComplexDerivativeSlot (n + k))} (hu : u.Sublist word) :
    u ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq).derivatives := by
  show u ∈ slotWords slot Lq.derivatives
  exact Finset.mem_union_left _ (Lq.derivatives_sublist word hw u hu)

private theorem dg_tail_fiber_mem (Lq : PacketRequest m n k b) {sign : Bool} {j : Fin m}
    {μ : Space j.val} (hlab : (sign, ⟨j.castSucc, μ⟩) ∈ Lq.labels) {q : Fin m}
    (hpq : p ≤ q) (hlt : q.val < j.val) {pr : Space j.val × Space j.val}
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc μ)
    (h1 : UnderPrefix p π ⟨j.castSucc, pr.1⟩) (h2 : UnderPrefix q 0 ⟨j.castSucc, pr.2⟩) :
    (sign, ⟨j.castSucc, pr.1⟩) ∈
      (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq).labels := by
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  refine List.mem_toFinset.mpr ?_
  refine List.mem_flatMap.mpr ⟨(sign, ⟨j.castSucc, μ⟩), Finset.mem_toList.mpr hlab, ?_⟩
  unfold derivTailFiberLabels
  refine List.mem_flatMap.mpr ⟨q, ?_, ?_⟩
  · refine List.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpq⟩)
    · exact decide_eq_true_eq.mpr hlt
  · refine List.mem_map.mpr ⟨pr, ?_, rfl⟩
    refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, ?_⟩
    exact decide_eq_true_eq.mpr h1

private theorem dg_symbol_fiber_mem (Lq : PacketRequest m n k b) {sign : Bool} {j : Fin m}
    {μ : Space j.val} (hlab : (sign, ⟨j.castSucc, μ⟩) ∈ Lq.labels) {q : Fin m}
    (hlt : q.val < j.val) {pr : Space j.val × Space j.val}
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc μ)
    (h1 : UnderPrefix p π ⟨j.castSucc, pr.1⟩) (h2 : UnderPrefix q 0 ⟨j.castSucc, pr.2⟩) :
    (sign, ⟨j.castSucc, pr.2⟩) ∈
      (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q Lq).labels := by
  refine Finset.mem_union_left _ ?_
  refine List.mem_toFinset.mpr ?_
  refine List.mem_flatMap.mpr ⟨(sign, ⟨j.castSucc, μ⟩), Finset.mem_toList.mpr hlab, ?_⟩
  unfold derivSymbolFiberLabels
  have hlt' : q.val < (sign, (⟨j.castSucc, μ⟩ : PacketLabel m)).2.fst.val := hlt
  rw [ite_eq_left hlt']
  refine List.mem_map.mpr ⟨pr, ?_, rfl⟩
  refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, ?_⟩
  exact decide_eq_true_eq.mpr h2

/-- The derivative request retains the original occurrence of the tail itself.
Source: 04-calculus.tex:101–127,245–268,356–402. -/
private theorem dg_tail_out_demand (Lq : PacketRequest m n k b)
    {W : PacketRequest m n k b} {U : PacketTest F n b W} {sign : Bool} {j : Fin m}
    {μ : Space j.val} {z : ℂ} (h : U.MainDemandAt Lq sign ⟨j.castSucc, μ⟩ z) :
    U.MainDemandAt (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq)
      sign ⟨j.castSucc, μ⟩ z := by
  rcases h with ⟨k, β, he, hl, hz⟩ | ⟨v, hv, d⟩
  · exact Or.inl ⟨k, β, he, dg_tail_out_mem T slot σ Lq hl, hz⟩
  · exact Or.inr ⟨v, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hv)), d⟩

/-- A mixed derivative term uses its tail factor at the original owner.
Source: 03-separation.tex:91–147 and 04-calculus.tex:245–268,356–402. -/
private theorem dg_tail_fiber_demand (Lq : PacketRequest m n k b) {sign : Bool} {j : Fin m}
    {W : PacketRequest m n k b} {U : PacketTest F n b W} {z : ℂ}
    {μ : Space j.val} (h : U.MainDemandAt Lq sign ⟨j.castSucc, μ⟩ z) {q : Fin m}
    (hpq : p ≤ q) (hlt : q.val < j.val) {pr : Space j.val × Space j.val}
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc μ)
    (h1 : UnderPrefix p π ⟨j.castSucc, pr.1⟩) (h2 : UnderPrefix q 0 ⟨j.castSucc, pr.2⟩) :
    U.MainDemandAt (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq)
      sign ⟨j.castSucc, pr.1⟩ z := by
  rcases h with ⟨k, β, he, hl, hz⟩ | ⟨v, hv, hb, hs, he, ho, hr⟩
  · have eq : k = j := Fin.castSucc_inj.mp (congrArg Sigma.fst he).symm
    subst k
    exact Or.inl ⟨j, _, rfl, dg_tail_fiber_mem T slot σ Lq hl hpq hlt hpr h1 h2, hz⟩
  · rcases v with ⟨sg, lab, bg, owner, region⟩
    dsimp only at hs he hb
    subst sg lab bg
    let out : PacketDomainUse m := ⟨sign, ⟨j.castSucc, pr.1⟩, none, owner, region⟩
    refine Or.inr ⟨out, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)), rfl, rfl, rfl, ho, hr⟩
    refine List.mem_flatMap.mpr ⟨_, hv, ?_⟩
    have mem : (sign, (⟨j.castSucc, pr.1⟩ : PacketLabel m)) ∈
        derivTailFiberLabels T.atlas (symAtlas T.atlas σ) p π (sign, ⟨j.castSucc, μ⟩) := by
        unfold derivTailFiberLabels
        refine List.mem_flatMap.mpr ⟨q, ?_, ?_⟩
        · refine List.mem_filter.mpr ⟨?_, ?_⟩
          · exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpq⟩)
          · exact decide_eq_true_eq.mpr hlt
        · refine List.mem_map.mpr ⟨pr, ?_, rfl⟩
          refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, ?_⟩
          exact decide_eq_true_eq.mpr h1
    exact List.mem_map.mpr ⟨_, mem, rfl⟩

/-- A mixed derivative term uses its symbol factor at the original owner.
Source: 03-separation.tex:91–147 and 04-calculus.tex:245–268,356–402. -/
private theorem dg_symbol_fiber_demand (Lq : PacketRequest m n k b) {sign : Bool} {j : Fin m}
    {W : PacketRequest m n k b} {U : PacketTest F n b W} {z : ℂ}
    {μ : Space j.val} (h : U.MainDemandAt Lq sign ⟨j.castSucc, μ⟩ z) {q : Fin m}
    (hlt : q.val < j.val) {pr : Space j.val × Space j.val}
    (hpr : pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc μ)
    (h1 : UnderPrefix p π ⟨j.castSucc, pr.1⟩) (h2 : UnderPrefix q 0 ⟨j.castSucc, pr.2⟩) :
    U.MainDemandAt (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q Lq)
      sign ⟨j.castSucc, pr.2⟩ z := by
  rcases h with ⟨k, β, he, hl, hz⟩ | ⟨v, hv, hb, hs, he, ho, hr⟩
  · have eq : k = j := Fin.castSucc_inj.mp (congrArg Sigma.fst he).symm
    subst k
    exact Or.inl ⟨j, _, rfl, dg_symbol_fiber_mem T slot σ Lq hl hlt hpr h1 h2, hz⟩
  · rcases v with ⟨sg, lab, bg, owner, region⟩
    dsimp only at hs he hb
    subst sg lab bg
    let out : PacketDomainUse m := ⟨sign, ⟨j.castSucc, pr.2⟩, none, owner, region⟩
    refine Or.inr ⟨out, List.mem_append_left _ ?_, rfl, rfl, rfl, ho, hr⟩
    refine List.mem_flatMap.mpr ⟨_, hv, ?_⟩
    have mem : (sign, (⟨j.castSucc, pr.2⟩ : PacketLabel m)) ∈
        derivSymbolFiberLabels T.atlas (symAtlas T.atlas σ) p π q (sign, ⟨j.castSucc, μ⟩) := by
        unfold derivSymbolFiberLabels
        have hlt' : q.val < (sign, (⟨j.castSucc, μ⟩ : PacketLabel m)).2.fst.val := hlt
        rw [ite_eq_left hlt']
        refine List.mem_map.mpr ⟨pr, ?_, rfl⟩
        refine List.mem_filter.mpr ⟨Finset.mem_toList.mpr hpr, ?_⟩
        exact decide_eq_true_eq.mpr h2
    exact List.mem_map.mpr ⟨_, mem, rfl⟩

set_option maxHeartbeats 2000000 in
private theorem dg_band_le {W : PacketRequest m n k b} {ι : Type}
    (R : PacketRequest m n k b) (A : ControlledPacketTests F b W ι) (a : ι)
    (E : PacketEvaluation C (A.test a)) (Lq : PacketRequest m n k b)
    (L : TailEvalOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas E)
    {sign : Bool} {j : Fin m} {μ : Space j.val}
    {z : ℂ} (hlab : (A.test a).MainDemandAt Lq sign ⟨j.castSucc, μ⟩ z) {q : Fin m} (hpq : p ≤ q) (hlt : q.val < j.val)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ Lq.derivatives)
    {Sre Sent : ℝ} (hSre : 1 ≤ Sre) (hSent : 0 ≤ Sent) (Kt : ℝ) (Ks : Fin m → ℝ)
    (hTail : ∀ (β : Space j.val) (u : List (ComplexDerivativeSlot (n + k))),
      u ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq).derivatives →
      (A.test a).MainDemandAt (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq)
        sign ⟨j.castSucc, β⟩ z →
      logPlusNorm ((L.raw sign ⟨j.castSucc, β⟩).jet u z) ≤ |Kt| * (Sre + Sent))
    (hSym : ∀ (q : Fin m) (hq : p ≤ q) (β : Space j.val) (u : List (ComplexDerivativeSlot (n + k))),
      u ∈ Lq.derivatives →
      (A.test a).MainDemandAt (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q Lq)
        sign ⟨j.castSucc, β⟩ z →
      logPlusNorm (((Ls q hq).raw sign ⟨j.castSucc, β⟩).jet u z) ≤ |Ks q| * (Sre + Sent))
    (hcov : ∀ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc μ,
      UnderPrefix p π ⟨j.castSucc, pr.1⟩ → UnderPrefix q 0 ⟨j.castSucc, pr.2⟩ →
        z ∈ L.domain sign ⟨j.castSucc, pr.1⟩ ∧
          z ∈ (Ls q hpq).domain sign ⟨j.castSucc, pr.2⟩)
    (Ea : PacketEvaluation C (A.test a))
    (hE : Ea = E)
    (Rb : (liftedRawProduct (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign j.castSucc μ).Representative)
    (hx : (A.test a).input z ∈ (liftedRawProduct (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign j.castSucc μ).domain Rb)
    (hLift : (liftedRawProduct (weightFamily T.atlas p π q)
      (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign j.castSucc μ).tag Rb = Ea.lift sign j) :
    logPlusNorm (complexIndependentJet word
      ((liftedRawProduct (weightFamily T.atlas p π q)
        (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign j.castSucc μ).value Rb)
      ((A.test a).input z)) ≤
      Real.log (max ((#(mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc μ) : ℕ) : ℝ) 1) +
        (∑ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc μ, ∑ l, |pr.1 l|) +
        (word.length : ℝ) * Real.log 2 + |Kt| * (Sre + Sent) +
        (∑ t : Fin m, |Ks t|) * (Sre + Sent) := by
  let level : Fin (m + 1) := j.castSucc
  let Af := weightFamily T.atlas p π q
  let Bf := prefixFamily ((symAtlas T.atlas σ) q) q 0
  let band := liftedRawProduct Af Bf sign level μ
  let fiber := mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ
  let x := (A.test a).input z
  let S := Sre + Sent
  have hS0 : 0 ≤ S := by linarith
  let coords : ℝ := ∑ pr ∈ fiber, ∑ l, |pr.1 l|
  let sym : ℝ := ∑ t : Fin m, |Ks t|
  let B : ℝ := coords + (word.length : ℝ) * Real.log 2 + |Kt| * S + sym * S
  have hB0 : 0 ≤ B := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have hco : 0 ≤ coords :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsym0 : 0 ≤ sym := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hlen : 0 ≤ (word.length : ℝ) := Nat.cast_nonneg _
    nlinarith [abs_nonneg Kt, hS0, hlog2, hco, hsym0, hlen]
  have : DecidableEq (RawProductIndex Af Bf sign level μ) := fun u v => Classical.propDecidable _
  let F : RawProductIndex Af Bf sign level μ → ComplexSpace (n + k) → ℂ :=
    fun i y => (Af.raw sign ⟨level, i.1.1⟩).value (Rb.left i) y *
      (Bf.raw sign ⟨level, i.1.2⟩).value (Rb.right i) y
  let U := band.domain Rb
  have hU : IsOpen U := band.domain_open Rb
  have hxU : x ∈ U := hx
  have hFs : ∀ i : RawProductIndex Af Bf sign level μ, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U := by
    intro i
    have hsub : ∀ y ∈ U, y ∈ (Af.raw sign ⟨level, i.1.1⟩).domain (Rb.left i) ∧
        y ∈ (Bf.raw sign ⟨level, i.1.2⟩).domain (Rb.right i) :=
      fun y hy => (Rb.mem_domain y).mp hy i
    exact (((Af.raw sign ⟨level, i.1.1⟩).smooth (Rb.left i)).mono
      (fun y hy => (hsub y hy).1)).mul
      (((Bf.raw sign ⟨level, i.1.2⟩).smooth (Rb.right i)).mono (fun y hy => (hsub y hy).2))
  have hvalue : band.value Rb = fun y => ∑ i : RawProductIndex Af Bf sign level μ, F i y := rfl
  rw [dg_jet_congr hvalue]
  have hsum := dg_jet_finsetSum (Finset.univ : Finset (RawProductIndex Af Bf sign level μ)) F U hU
    (fun i _ => hFs i) word hxU
  rw [hsum]
  have hterms : ∀ i ∈ (Finset.univ : Finset (RawProductIndex Af Bf sign level μ)),
      logPlusNorm (complexIndependentJet word (F i) x) ≤ B := by
    intro i _
    let pr := i.1
    by_cases h1 : UnderPrefix p π ⟨level, pr.1⟩
    · by_cases h2 : UnderPrefix q 0 ⟨level, pr.2⟩
      · have hltv : q.val < level.val := hlt
        let t : ℝ := pr.1 ⟨q.val, hltv⟩
        let c : ℂ := t
        let tailG := T.atlas.raw sign ⟨level, pr.1⟩
        let symG := ((σ q hpq).atlas).raw sign ⟨level, pr.2⟩
        have hweight : Af.raw sign ⟨level, pr.1⟩ =
            liftedMul (liftedConstant Tag (n + k) c) tailG := by
          dsimp only [Af, weightFamily]
          rw [dite_eq_left ⟨hltv, h1⟩]
        have hpref : Bf.raw sign ⟨level, pr.2⟩ =
            ((symAtlas T.atlas σ) q).raw sign ⟨level, pr.2⟩ := by
          dsimp only [Bf, prefixFamily]
          rw [ite_eq_left h2]
        have hsymAt : (symAtlas T.atlas σ) q = (σ q hpq).atlas := by
          simp only [symAtlas, hpq, dite_eq_left]
        have hsymRaw : Bf.raw sign ⟨level, pr.2⟩ = symG := by rw [hpref, hsymAt]
        let rT : tailG.Representative := (hweight ▸ Rb.left i).repG
        let rS : symG.Representative := hsymRaw ▸ Rb.right i
        have hxW : x ∈ (Af.raw sign ⟨level, pr.1⟩).domain (Rb.left i) :=
          ((Rb.mem_domain x).mp hxU i).1
        have hxP : x ∈ (Bf.raw sign ⟨level, pr.2⟩).domain (Rb.right i) :=
          ((Rb.mem_domain x).mp hxU i).2
        have hxT : x ∈ tailG.domain rT := (dg_cast_mul_mem hweight (Rb.left i) hxW).1
        have hxS : x ∈ symG.domain rS := dg_cast_mem hsymRaw (Rb.right i) hxP
        have htagT : tailG.tag rT = (L.raw sign ⟨level, pr.1⟩).lift := by
          calc tailG.tag rT = (Af.raw sign ⟨level, pr.1⟩).tag (Rb.left i) :=
                (dg_cast_mul_mem hweight (Rb.left i) hxW).2
            _ = Rb.lift := Rb.left_lift i
            _ = band.tag Rb := rfl
            _ = Ea.lift sign j := hLift
            _ = E.lift sign j := by rw [hE]
            _ = (L.raw sign ⟨level, pr.1⟩).lift := (L.lift sign j pr.1).symm
        have htagS : symG.tag rS = ((Ls q hpq).raw sign ⟨level, pr.2⟩).lift := by
          calc symG.tag rS = (Bf.raw sign ⟨level, pr.2⟩).tag (Rb.right i) :=
                dg_cast_tag hsymRaw (Rb.right i)
            _ = Rb.lift := Rb.right_lift i
            _ = band.tag Rb := rfl
            _ = Ea.lift sign j := hLift
            _ = E.lift sign j := by rw [hE]
            _ = ((Ls q hpq).raw sign ⟨level, pr.2⟩).lift :=
                ((Ls q hpq).lift sign j pr.2).symm
        let f : ComplexSpace (n + k) → ℂ := fun y => c * tailG.value rT y
        let gfun : ComplexSpace (n + k) → ℂ := fun y => symG.value rS y
        have hFf : F i = fun y => f y * gfun y := by
          funext y
          have hwv := dg_cast_mul hweight (Rb.left i) y
          have hsv := congrFun (dg_cast_value hsymRaw (Rb.right i)) y
          have hFeq : F i y =
              (Af.raw sign ⟨level, pr.1⟩).value (Rb.left i) y *
                (Bf.raw sign ⟨level, pr.2⟩).value (Rb.right i) y := rfl
          rw [hFeq, hwv, hsv]
        have hft : ContDiffOn ℝ (⊤ : ℕ∞) f (tailG.domain rT) :=
          (contDiffOn_const (c := c)).mul (tailG.smooth rT)
        let D := tailG.domain rT ∩ symG.domain rS
        have hD : IsOpen D := (tailG.domain_open rT).inter (symG.domain_open rS)
        have hxD : x ∈ D := ⟨hxT, hxS⟩
        have hfD : ContDiffOn ℝ (⊤ : ℕ∞) f D := hft.mono Set.inter_subset_left
        have hgD : ContDiffOn ℝ (⊤ : ℕ∞) gfun D := (symG.smooth rS).mono Set.inter_subset_right
        have hfB : ∀ u, u.Sublist word → logPlusNorm (complexIndependentJet u f x) ≤ |t| + |Kt| * S := by
          intro u hu
          have hjet := dg_jet_const_mul u c (tailG.value rT) (tailG.domain rT) (tailG.domain_open rT)
            (fun v y hy => dg_jet_diff (tailG.domain_open rT) hft v hy)
            (fun v y hy => dg_jet_diff (tailG.domain_open rT) (tailG.smooth rT) v hy) x hxT
          rw [hjet]
          have heval := evaluation_jet_at_representative (L.raw sign ⟨level, pr.1⟩)
            (hcov pr (i.property) h1 h2).1 ⟨rT, hxT, htagT⟩ u
          have hlogT := hTail pr.1 u (dg_tail_sub_mem T slot σ Lq hw hu)
            (dg_tail_fiber_demand T slot σ Lq hlab hpq hlt (i.property) h1 h2)
          rw [heval] at hlogT
          exact (dg_log_mul _ _).trans (add_le_add (dg_log_ofReal_le_abs t) hlogT)
        have hgB : ∀ u, u.Sublist word → logPlusNorm (complexIndependentJet u gfun x) ≤ |Ks q| * S := by
          intro u hu
          have heval := evaluation_jet_at_representative ((Ls q hpq).raw sign ⟨level, pr.2⟩)
            (hcov pr (i.property) h1 h2).2 ⟨rS, hxS, htagS⟩ u
          have hlogS := hSym q hpq pr.2 u (Lq.derivatives_sublist word hw u hu)
            (dg_symbol_fiber_demand T slot σ Lq hlab hlt (i.property) h1 h2)
          rw [heval] at hlogS
          exact hlogS
        have hLeib := dg_log_leibniz word f gfun D hD
          (fun u y hy => dg_jet_diff hD hfD u hy) (fun u y hy => dg_jet_diff hD hgD u hy) hxD
          (add_nonneg (abs_nonneg t) (mul_nonneg (abs_nonneg Kt) hS0))
          (mul_nonneg (abs_nonneg (Ks q)) hS0) hfB hgB
        rw [dg_jet_congr hFf]
        have ht1 : |t| ≤ ∑ l, |pr.1 l| := by
          dsimp only [t]
          exact Finset.single_le_sum (f := fun l : Fin level.val => |pr.1 l|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨q.val, hltv⟩ : Fin level.val))
        have ht2 : ∑ l, |pr.1 l| ≤ coords := by
          dsimp only [pr, coords, fiber, Af, Bf]
          show (∑ l : Fin level.val, |(i.1).1 l|) ≤
              ∑ s ∈ rawProductFiberFinset Af Bf sign level μ,
                ∑ l : Fin level.val, |s.1 l|
          exact Finset.single_le_sum
            (f := fun s : Space level.val × Space level.val => ∑ l : Fin level.val, |s.1 l|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            i.property
        have hKs : |Ks q| * S ≤ sym * S := by
          dsimp only [sym]
          exact mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun t : Fin m => |Ks t|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ q)) hS0
        have hstep : (word.length : ℝ) * Real.log 2 + (|t| + |Kt| * S) + |Ks q| * S ≤ B := by
          dsimp only [B]
          linarith
        exact hLeib.trans hstep
      · have hraw : Bf.raw sign ⟨level, pr.2⟩ = liftedConstant Tag (n + k) 0 := by
          dsimp only [Bf, prefixFamily]
          rw [ite_eq_right h2]
        have hF0 : F i = fun _ => (0 : ℂ) := by
          funext y
          have hright : (Bf.raw sign ⟨level, pr.2⟩).value (Rb.right i) y = 0 :=
            congrFun (dg_cast_const hraw (Rb.right i)) y
          have hFeq : F i y =
              (Af.raw sign ⟨level, pr.1⟩).value (Rb.left i) y *
                (Bf.raw sign ⟨level, pr.2⟩).value (Rb.right i) y := rfl
          rw [hFeq, hright, mul_zero]
        rw [dg_jet_congr hF0, congrFun (dg_jet_const_zero word) x, dg_logPlusNorm_zero]
        exact hB0
    · have hraw : Af.raw sign ⟨level, pr.1⟩ = liftedConstant Tag (n + k) 0 := by
        dsimp only [Af, weightFamily]
        rw [dite_eq_right (fun h => h1 h.2)]
      have hF0 : F i = fun _ => (0 : ℂ) := by
        funext y
        have hleft : (Af.raw sign ⟨level, pr.1⟩).value (Rb.left i) y = 0 :=
          congrFun (dg_cast_const hraw (Rb.left i)) y
        have hFeq : F i y =
            (Af.raw sign ⟨level, pr.1⟩).value (Rb.left i) y *
              (Bf.raw sign ⟨level, pr.2⟩).value (Rb.right i) y := rfl
        rw [hFeq, hleft, zero_mul]
      rw [dg_jet_congr hF0, congrFun (dg_jet_const_zero word) x, dg_logPlusNorm_zero]
      exact hB0
  have hlog := dg_log_finsetSum (Finset.univ : Finset (RawProductIndex Af Bf sign level μ))
    (fun i => complexIndependentJet word (F i) x) hB0 hterms
  have hcard : #((Finset.univ : Finset (RawProductIndex Af Bf sign level μ))) = #fiber := by
    rw [Finset.card_univ, Fintype.card_coe]
  rw [hcard] at hlog
  refine hlog.trans_eq ?_
  dsimp only [B, coords, sym, S, fiber, level, Af, Bf]
  ring

private theorem dg_coords_nonneg (sign : Bool) (level : Fin (m + 1)) (μ : Space level.val)
    (qs : List (Fin m)) : 0 ≤ dg_coords T slot σ sign level μ qs := by
  induction qs with
  | nil => simp [dg_coords]
  | cons q qs ih =>
    simp only [dg_coords, List.map_cons, List.sum_cons]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ih

private theorem dg_close {v support len sym Kt extra S : ℝ} (hS : 1 ≤ S)
    (hv : v ≤ support + (len + 1) * Real.log 2 + |Kt| * S + sym * S)
    (hpiece : support + (len + 1) * Real.log 2 ≤ extra) (hextra : 0 ≤ extra) :
    v ≤ (|Kt| + sym + extra) * S := by
  have hextraS : extra ≤ extra * S := le_mul_of_one_le_right hextra hS
  have hle : support + (len + 1) * Real.log 2 ≤ extra * S := hpiece.trans hextraS
  calc v ≤ support + (len + 1) * Real.log 2 + |Kt| * S + sym * S := hv
    _ ≤ extra * S + |Kt| * S + sym * S := by linarith
    _ = (|Kt| + sym + extra) * S := by ring

set_option maxHeartbeats 4000000 in
private theorem dg_fold_log {W : PacketRequest m n k b} {ι : Type}
    (R : PacketRequest m n k b) (A : ControlledPacketTests F b W ι) (a : ι)
    (E : PacketEvaluation C (A.test a)) (Lq : PacketRequest m n k b)
    (L : TailEvalOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas E)
    {sign : Bool} {j : Fin m} {μ : Space j.val}
    {z : ℂ} (hlab : (A.test a).MainDemandAt Lq sign ⟨j.castSucc, μ⟩ z)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ Lq.derivatives)
    {Sre Sent : ℝ} (hSre : 1 ≤ Sre) (hSent : 0 ≤ Sent) (Kt : ℝ) (Ks : Fin m → ℝ)
    (hTail : ∀ (β : Space j.val) (u : List (ComplexDerivativeSlot (n + k))),
      u ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq).derivatives →
      (A.test a).MainDemandAt (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq)
        sign ⟨j.castSucc, β⟩ z →
      logPlusNorm ((L.raw sign ⟨j.castSucc, β⟩).jet u z) ≤ |Kt| * (Sre + Sent))
    (hSym : ∀ (q : Fin m) (hq : p ≤ q) (β : Space j.val) (u : List (ComplexDerivativeSlot (n + k))),
      u ∈ Lq.derivatives →
      (A.test a).MainDemandAt (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q Lq)
        sign ⟨j.castSucc, β⟩ z →
      logPlusNorm (((Ls q hq).raw sign ⟨j.castSucc, β⟩).jet u z) ≤ |Ks q| * (Sre + Sent))
    (hcov : ∀ (q : Fin m) (hq : p ≤ q), q.val < j.val →
      ∀ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign j.castSucc μ,
        UnderPrefix p π ⟨j.castSucc, pr.1⟩ → UnderPrefix q 0 ⟨j.castSucc, pr.2⟩ →
          z ∈ L.domain sign ⟨j.castSucc, pr.1⟩ ∧
            z ∈ (Ls q hq).domain sign ⟨j.castSucc, pr.2⟩)
    (qs : List (Fin m)) (hqs : ∀ q ∈ qs, p ≤ q ∧ q.val < j.val) (hnodup : qs.Nodup)
    (Rm : (dg_mixed T slot σ sign j.castSucc μ qs).Representative)
    (hx : (A.test a).input z ∈ (dg_mixed T slot σ sign j.castSucc μ qs).domain Rm)
    (hLift : (dg_mixed T slot σ sign j.castSucc μ qs).tag Rm = E.lift sign j) :
    logPlusNorm (complexIndependentJet word ((dg_mixed T slot σ sign j.castSucc μ qs).value Rm)
        ((A.test a).input z)) ≤
      (dg_sumCards T slot σ sign j.castSucc μ qs : ℝ) + dg_coords T slot σ sign j.castSucc μ qs +
        (word.length : ℝ) * Real.log 2 + |Kt| * (Sre + Sent) +
        (∑ t : Fin m, |Ks t|) * (Sre + Sent) := by
  let level : Fin (m + 1) := j.castSucc
  let x := (A.test a).input z
  let S := Sre + Sent
  let sym : ℝ := ∑ t : Fin m, |Ks t|
  let C : ℝ := (word.length : ℝ) * Real.log 2 + |Kt| * S + sym * S
  have hS0 : 0 ≤ S := by linarith
  have hC0 : 0 ≤ C := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have hsym0 : 0 ≤ sym := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [C]
    exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog2)
      (mul_nonneg (abs_nonneg Kt) hS0)) (mul_nonneg hsym0 hS0)
  have hpack : ∀ (qs : List (Fin m)),
      (∀ q ∈ qs, p ≤ q ∧ q.val < j.val) → qs.Nodup →
      ∀ (Rm : (dg_mixed T slot σ sign level μ qs).Representative),
        x ∈ (dg_mixed T slot σ sign level μ qs).domain Rm →
        (dg_mixed T slot σ sign level μ qs).tag Rm = E.lift sign j →
        ∃ vals : List ℂ,
          complexIndependentJet word ((dg_mixed T slot σ sign level μ qs).value Rm) x = vals.sum ∧
          (∀ t ∈ vals, logPlusNorm t ≤
            Real.log (max ((dg_sumCards T slot σ sign level μ qs : ℕ) : ℝ) 1) +
              dg_coords T slot σ sign level μ qs + C) ∧
          vals.length ≤ dg_sumCards T slot σ sign level μ qs := by
    intro qs
    induction qs with
    | nil =>
      intro _ _ Rm _ _
      refine ⟨[], ?_, ?_, ?_⟩
      · simp only [List.sum_nil]
        have hfun : (dg_mixed T slot σ sign level μ []).value Rm = fun _ => (0 : ℂ) := rfl
        rw [dg_jet_congr hfun]
        exact congrFun (dg_jet_const_zero word) x
      · intro _ ht
        cases ht
      · simp [dg_sumCards]
    | cons q qs ih =>
      intro hqs hnodup Rm hx hLift
      have hq : p ≤ q ∧ q.val < j.val := hqs q (List.mem_cons_self)
      have hqs' : ∀ q' ∈ qs, p ≤ q' ∧ q'.val < j.val :=
        fun q' hq' => hqs q' (List.mem_cons_of_mem _ hq')
      have hnodup' : qs.Nodup := hnodup.of_cons
      let band := liftedRawProduct (weightFamily T.atlas p π q)
        (prefixFamily ((symAtlas T.atlas σ) q) q 0) sign level μ
      let tail := dg_mixed T slot σ sign level μ qs
      have hfold : dg_mixed T slot σ sign level μ (q :: qs) = liftedAdd band tail := rfl
      let rA : (liftedAdd band tail).Representative := hfold ▸ Rm
      have hxA : x ∈ (liftedAdd band tail).domain rA := dg_cast_mem hfold Rm hx
      have hxF : x ∈ band.domain rA.repF := (dg_cast_add_mem hfold Rm hx).1
      have hxG : x ∈ tail.domain rA.repG := (dg_cast_add_mem hfold Rm hx).2
      have htagF : band.tag rA.repF = E.lift sign j := (dg_cast_add_tag hfold Rm).1.trans hLift
      have htagG : tail.tag rA.repG = E.lift sign j := (dg_cast_add_tag hfold Rm).2.trans hLift
      have hval : complexIndependentJet word ((dg_mixed T slot σ sign level μ (q :: qs)).value Rm) x =
          complexIndependentJet word (band.value rA.repF) x +
            complexIndependentJet word (tail.value rA.repG) x := by
        rw [dg_jet_congr (dg_cast_value hfold Rm)]
        exact dg_add_jet band tail rA word hxA
      obtain ⟨vals, hsumt, hbdt, hlent⟩ := ih hqs' hnodup' rA.repG hxG htagG
      let fiber := mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ
      by_cases hcard : #fiber = 0
      · refine ⟨vals, ?_, ?_, ?_⟩
        · calc complexIndependentJet word ((dg_mixed T slot σ sign level μ (q :: qs)).value Rm) x
              = complexIndependentJet word (band.value rA.repF) x +
                  complexIndependentJet word (tail.value rA.repG) x := hval
            _ = 0 + complexIndependentJet word (tail.value rA.repG) x := by
                rw [dg_band_zero T slot σ hcard rA.repF word x]
            _ = complexIndependentJet word (tail.value rA.repG) x := by rw [zero_add]
            _ = vals.sum := hsumt
        · intro t ht
          exact dg_log_weaken
            (by
              simp only [dg_sumCards, List.map_cons, List.sum_cons, Nat.cast_add]
              exact le_add_of_nonneg_left (Nat.cast_nonneg _))
            (by
              simp only [dg_coords, List.map_cons, List.sum_cons]
              exact le_add_of_nonneg_left
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
            (hbdt t ht)
        · have hzeroCard :
              #(mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level μ) = 0 := hcard
          simpa [dg_sumCards, List.map_cons, List.sum_cons, hzeroCard, Nat.zero_add] using hlent
      · have hband := dg_band_le T slot σ R A a E Lq L Ls hlab hq.1 hq.2 hw hSre hSent Kt Ks hTail hSym
          (fun pr hpr h1 h2 => hcov q hq.1 hq.2 pr hpr h1 h2) E rfl rA.repF hxF htagF
        have hbandC : logPlusNorm (complexIndependentJet word (band.value rA.repF) x) ≤
            Real.log (max ((#fiber : ℕ) : ℝ) 1) + (∑ pr ∈ fiber, ∑ l, |pr.1 l|) + C := by
          refine hband.trans_eq ?_
          dsimp only [band, x, fiber, level, C, S, sym]
          ring
        refine ⟨complexIndependentJet word (band.value rA.repF) x :: vals, ?_, ?_, ?_⟩
        · calc complexIndependentJet word ((dg_mixed T slot σ sign level μ (q :: qs)).value Rm) x
              = complexIndependentJet word (band.value rA.repF) x +
                  complexIndependentJet word (tail.value rA.repG) x := hval
            _ = complexIndependentJet word (band.value rA.repF) x + vals.sum := by rw [hsumt]
            _ = (complexIndependentJet word (band.value rA.repF) x :: vals).sum := by
                simp [List.sum_cons]
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact dg_log_weaken
              (by
                simp only [dg_sumCards, List.map_cons, List.sum_cons, Nat.cast_add, fiber]
                exact le_add_of_nonneg_right (Nat.cast_nonneg _))
              (by
                simp only [dg_coords, List.map_cons, List.sum_cons, fiber]
                exact le_add_of_nonneg_right (dg_coords_nonneg T slot σ sign level μ qs))
              hbandC
          · exact dg_log_weaken
              (by
                simp only [dg_sumCards, List.map_cons, List.sum_cons, Nat.cast_add]
                exact le_add_of_nonneg_left (Nat.cast_nonneg _))
              (by
                simp only [dg_coords, List.map_cons, List.sum_cons]
                exact le_add_of_nonneg_left
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
              (hbdt t ht)
        · have hpos : 1 ≤ #fiber := Nat.one_le_iff_ne_zero.mpr hcard
          have hlen' : vals.length + 1 ≤ #fiber + dg_sumCards T slot σ sign level μ qs := by
            calc vals.length + 1 = 1 + vals.length := Nat.add_comm _ _
              _ ≤ #fiber + dg_sumCards T slot σ sign level μ qs := Nat.add_le_add hpos hlent
          simpa [dg_sumCards, List.length_cons, List.map_cons, List.sum_cons, fiber] using hlen'
  obtain ⟨vals, hsum, hbd, hlen⟩ := hpack qs hqs hnodup Rm hx hLift
  rw [hsum]
  let cards : ℝ := (dg_sumCards T slot σ sign level μ qs : ℝ)
  let coords : ℝ := dg_coords T slot σ sign level μ qs
  have hco : 0 ≤ coords := dg_coords_nonneg T slot σ sign level μ qs
  have hlog1 : 0 ≤ Real.log (max cards 1) := Real.log_nonneg (le_max_right _ _)
  have hB0 : 0 ≤ Real.log (max cards 1) + coords + C :=
    add_nonneg (add_nonneg hlog1 hco) hC0
  have hlog := dg_log_listSum vals hB0 hbd
  by_cases hzero : dg_sumCards T slot σ sign level μ qs = 0
  · have hlen0 : vals.length = 0 := Nat.eq_zero_of_le_zero (by simpa [hzero] using hlen)
    have hlogs : Real.log (max (vals.length : ℝ) 1) = 0 := by
      rw [hlen0, Nat.cast_zero, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1), Real.log_one]
    have hlogc : Real.log (max cards 1) = 0 := by
      have : cards = 0 := by
        dsimp only [cards]
        exact_mod_cast hzero
      rw [this, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1), Real.log_one]
    have hcards0 : (0 : ℝ) ≤ cards := by
      dsimp only [cards]
      exact Nat.cast_nonneg _
    have hbound : logPlusNorm vals.sum ≤ cards + coords + C := by
      calc logPlusNorm vals.sum
          ≤ Real.log (max (vals.length : ℝ) 1) + (Real.log (max cards 1) + coords + C) := hlog
        _ = coords + C := by rw [hlogs, hlogc, zero_add, zero_add]
        _ ≤ cards + (coords + C) := le_add_of_nonneg_left hcards0
        _ = cards + coords + C := by ring
    refine hbound.trans_eq ?_
    dsimp only [cards, coords, C, S, sym, level]
    ring
  · have hposR : (1 : ℝ) ≤ cards := by
      dsimp only [cards]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzero
    have hlenR : (vals.length : ℝ) ≤ cards := by
      dsimp only [cards]
      exact_mod_cast hlen
    have hloglen : Real.log (max (vals.length : ℝ) 1) ≤ Real.log cards := by
      have hpos : (0 : ℝ) < max (vals.length : ℝ) 1 :=
        lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      exact Real.log_le_log hpos (max_le hlenR hposR)
    have htwo := dg_two_mul_log_le hposR
    have hbound : logPlusNorm vals.sum ≤ cards + coords + C := by
      rw [max_eq_left hposR] at hlog
      calc logPlusNorm vals.sum
          ≤ Real.log (max (vals.length : ℝ) 1) + (Real.log cards + coords + C) := hlog
        _ ≤ Real.log cards + Real.log cards + coords + C := by linarith
        _ = 2 * Real.log cards + coords + C := by ring
        _ ≤ cards + coords + C := by linarith
    refine hbound.trans_eq ?_
    dsimp only [cards, coords, C, S, sym, level]
    ring

set_option maxHeartbeats 4000000 in
private theorem dg_at_point {W : PacketRequest m n k b} {ι : Type}
    (R : PacketRequest m n k b) (A : ControlledPacketTests F b W ι) (a : ι)
    (E : PacketEvaluation C (A.test a)) (Lq : PacketRequest m n k b)
    (L : TailEvalOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R))
      T.atlas E)
    (Ls : ∀ q (h : p ≤ q), TailEvalOn
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R))
      (σ q h).atlas E)
    (L' : TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) E)
    (hL : DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) L Ls L')
    (Kt : ℝ) (Ks : Fin m → ℝ)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    {z : ℂ} (hlab : (A.test a).MainDemandAt Lq sign ⟨j.castSucc, α⟩ z)
    {word : List (ComplexDerivativeSlot (n + k))} (hw : word ∈ Lq.derivatives)
    {Sre Sent : ℝ} (hSre : 1 ≤ Sre) (hSent : 0 ≤ Sent)
    (hTail : ∀ (β : Space j.val) (u : List (ComplexDerivativeSlot (n + k))),
      u ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq).derivatives →
      (A.test a).MainDemandAt (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq)
        sign ⟨j.castSucc, β⟩ z →
      logPlusNorm ((L.raw sign ⟨j.castSucc, β⟩).jet u z) ≤ Kt * Sre + Kt * Sent)
    (hSym : ∀ (q : Fin m) (hq : p ≤ q) (β : Space j.val) (u : List (ComplexDerivativeSlot (n + k))),
      u ∈ Lq.derivatives →
      (A.test a).MainDemandAt (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q Lq)
        sign ⟨j.castSucc, β⟩ z →
      logPlusNorm (((Ls q hq).raw sign ⟨j.castSucc, β⟩).jet u z) ≤ Ks q * Sre + Ks q * Sent) :
    logPlusNorm ((L'.raw sign ⟨j.castSucc, α⟩).jet word z) ≤
      (|Kt| + ∑ q : Fin m, |Ks q| + derivGrowthExtra T slot σ Lq) * Sre +
        (|Kt| + ∑ q : Fin m, |Ks q| + derivGrowthExtra T slot σ Lq) * Sent := by
  let lab : PacketLabel m := ⟨j.castSucc, α⟩
  let Ktot := |Kt| + ∑ q : Fin m, |Ks q| + derivGrowthExtra T slot σ Lq
  let S := Sre + Sent
  have hSre0 : 0 ≤ Sre := zero_le_one.trans hSre
  have hS0 : 0 ≤ S := add_nonneg hSre0 hSent
  have hS1 : 1 ≤ S := by linarith
  have hsym0 : 0 ≤ ∑ q : Fin m, |Ks q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hextra0 : 0 ≤ derivGrowthExtra T slot σ Lq := by
    unfold derivGrowthExtra
    refine add_nonneg (add_nonneg ?_ (Nat.cast_nonneg _)) zero_le_one
    exact Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ =>
          add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hKtot0 : 0 ≤ Ktot := by
    dsimp only [Ktot]
    linarith [abs_nonneg Kt, hsym0, hextra0]
  have hKt_le : |Kt| ≤ Ktot := by
    dsimp only [Ktot]
    linarith [hsym0, hextra0]
  have hjet_zero {g₀ : LiftedFunction Tag (n + k)} (h : g₀ = liftedConstant Tag (n + k) 0)
      (r₀ : g₀.Representative) (w₀ : List (ComplexDerivativeSlot (n + k)))
      (x₀ : ComplexSpace (n + k)) : complexIndependentJet w₀ (g₀.value r₀) x₀ = 0 := by
    rw [dg_jet_congr (dg_cast_const h r₀) w₀ x₀]
    exact congrFun (dg_jet_const_zero w₀) x₀
  have hTailAbs : ∀ (β : Space j.val) (u : List (ComplexDerivativeSlot (n + k))),
      u ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq).derivatives →
      (A.test a).MainDemandAt (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq)
        sign ⟨j.castSucc, β⟩ z →
      logPlusNorm ((L.raw sign ⟨j.castSucc, β⟩).jet u z) ≤ |Kt| * S :=
    fun β u hu hl => dg_k_abs hSre0 hSent (hTail β u hu hl)
  have hSymAbs : ∀ (q : Fin m) (hq : p ≤ q) (β : Space j.val)
      (u : List (ComplexDerivativeSlot (n + k))),
      u ∈ Lq.derivatives →
      (A.test a).MainDemandAt (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q Lq)
        sign ⟨j.castSucc, β⟩ z →
      logPlusNorm (((Ls q hq).raw sign ⟨j.castSucc, β⟩).jet u z) ≤ |Ks q| * S :=
    fun q hq β u hu hl => dg_k_abs hSre0 hSent (hSym q hq β u hu hl)
  by_cases hz : z ∈ L'.domain sign lab
  · let g := derivRaw T.atlas (symAtlas T.atlas σ) p π slot sign lab
    let Ev := L'.raw sign lab
    have hraw : (derivAtlas T slot σ).raw sign lab = g :=
      (derivAtlas_spec T slot σ).2.2.2 sign lab
    obtain ⟨_, r, _, hWz, htag, hlocal⟩ := (hraw ▸ Ev).locally_represented z hz
    let x := (A.test a).input z
    have hx : x ∈ g.domain r := (hlocal z ⟨hWz, hz⟩).1
    have htag' : g.tag r = E.lift sign j := by
      rw [htag, dg_cast_lift hraw Ev, L'.lift sign j α]
    have hjetEq : Ev.jet word z = complexIndependentJet word (g.value r) x := by
      rw [← dg_cast_jet hraw Ev word z]
      exact evaluation_jet_at_representative (hraw ▸ Ev) hz ⟨r, hx, htag⟩ word
    rw [hjetEq]
    by_cases hle : j.val ≤ p.val
    · have hle' : lab.1.val ≤ p.val := hle
      by_cases hreach : reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp lab.1.isLt) lab.2
      · have hslot : g = liftedIndependentJet (T.atlas.raw sign lab) [slot] := by
          dsimp only [g, derivRaw]
          rw [ite_eq_left hle', derivSlotTerm, if_pos hreach]
        let rS : (liftedIndependentJet (T.atlas.raw sign lab) [slot]).Representative := hslot ▸ r
        have hxS : x ∈ (T.atlas.raw sign lab).domain rS := dg_cast_mem hslot r hx
        have htagS : (T.atlas.raw sign lab).tag rS = (L.raw sign lab).lift := by
          calc (T.atlas.raw sign lab).tag rS = g.tag r := dg_cast_tag hslot r
            _ = E.lift sign j := htag'
            _ = (L.raw sign lab).lift := (L.lift sign j α).symm
        have hzL : z ∈ L.domain sign lab := (hL.1 sign lab z hz).1
        have hjetS : complexIndependentJet word (g.value r) x =
            complexIndependentJet (word ++ [slot]) ((T.atlas.raw sign lab).value rS) x := by
          rw [dg_jet_congr (dg_cast_value hslot r)]
          exact dg_slot_jet (T.atlas.raw sign lab) slot rS word x
        rw [hjetS]
        have hev := evaluation_jet_at_representative (L.raw sign lab) hzL
          ⟨rS, hxS, htagS⟩ (word ++ [slot])
        rw [← hev]
        have hlog := hTailAbs α (word ++ [slot]) (dg_tail_slot_mem T slot σ Lq hw) (dg_tail_out_demand T slot σ Lq hlab)
        calc logPlusNorm ((L.raw sign lab).jet (word ++ [slot]) z)
            ≤ |Kt| * S := hlog
          _ ≤ Ktot * S := mul_le_mul_of_nonneg_right hKt_le hS0
          _ = Ktot * Sre + Ktot * Sent := by
              dsimp only [S]
              ring
      · have hslot : g = liftedConstant Tag (n + k) 0 := by
          dsimp only [g, derivRaw]
          rw [ite_eq_left hle', derivSlotTerm, if_neg hreach]
        rw [hjet_zero hslot r word x, dg_logPlusNorm_zero]
        calc (0 : ℝ) ≤ Ktot * S := mul_nonneg hKtot0 hS0
          _ = Ktot * Sre + Ktot * Sent := by
              dsimp only [S]
              ring
    · have hnot : ¬ lab.1.val ≤ p.val := hle
      let level : Fin (m + 1) := j.castSucc
      let slotG := derivSlotTerm T.atlas slot sign lab
      let mixG := mixedRaw T.atlas (symAtlas T.atlas σ) p π sign lab
      have hgt : g = liftedAdd slotG mixG := by
        dsimp only [g, derivRaw, slotG, mixG]
        rw [ite_eq_right hnot]
      let rA : (liftedAdd slotG mixG).Representative := hgt ▸ r
      have hsplit : complexIndependentJet word (g.value r) x =
          complexIndependentJet word (slotG.value rA.repF) x +
            complexIndependentJet word (mixG.value rA.repG) x := by
        rw [dg_jet_congr (dg_cast_value hgt r)]
        exact dg_add_jet slotG mixG rA word (dg_cast_mem hgt r hx)
      have hxF : x ∈ slotG.domain rA.repF := (dg_cast_add_mem hgt r hx).1
      have htagF : slotG.tag rA.repF = (L.raw sign lab).lift := by
        calc slotG.tag rA.repF = g.tag r := (dg_cast_add_tag hgt r).1
          _ = E.lift sign j := htag'
          _ = (L.raw sign lab).lift := (L.lift sign j α).symm
      have hzL : z ∈ L.domain sign lab := (hL.1 sign lab z hz).1
      have hlogS : logPlusNorm (complexIndependentJet word (slotG.value rA.repF) x) ≤ |Kt| * S := by
        by_cases hreach : reachableRawPrefix T.atlas.tree sign (Nat.lt_succ_iff.mp lab.1.isLt) lab.2
        · have hslot : slotG = liftedIndependentJet (T.atlas.raw sign lab) [slot] := by
            dsimp only [slotG, derivSlotTerm]
            rw [if_pos hreach]
          let rS : (liftedIndependentJet (T.atlas.raw sign lab) [slot]).Representative := hslot ▸ rA.repF
          have hxS : x ∈ (T.atlas.raw sign lab).domain rS := dg_cast_mem hslot rA.repF hxF
          have htagS : (T.atlas.raw sign lab).tag rS = (L.raw sign lab).lift :=
            (dg_cast_tag hslot rA.repF).trans htagF
          have hjetS : complexIndependentJet word (slotG.value rA.repF) x =
              complexIndependentJet (word ++ [slot]) ((T.atlas.raw sign lab).value rS) x := by
            rw [dg_jet_congr (dg_cast_value hslot rA.repF) word x]
            exact dg_slot_jet (T.atlas.raw sign lab) slot rS word x
          rw [hjetS, ← evaluation_jet_at_representative (L.raw sign lab) hzL
            ⟨rS, hxS, htagS⟩ (word ++ [slot])]
          exact hTailAbs α (word ++ [slot]) (dg_tail_slot_mem T slot σ Lq hw)
            (dg_tail_out_demand T slot σ Lq hlab)
        · have hslot : slotG = liftedConstant Tag (n + k) 0 := by
            dsimp only [slotG, derivSlotTerm]
            rw [if_neg hreach]
          rw [hjet_zero hslot rA.repF word x, dg_logPlusNorm_zero]
          exact mul_nonneg (abs_nonneg Kt) hS0
      have hmix : mixG = dg_mixed T slot σ sign level α (dg_qs (p := p) level) := rfl
      have hqs : ∀ q ∈ dg_qs (p := p) level, p ≤ q ∧ q.val < j.val := by
        intro q hq
        rw [dg_qs, List.mem_filter] at hq
        exact ⟨(Finset.mem_filter.mp (Finset.mem_toList.mp hq.1)).2, of_decide_eq_true hq.2⟩
      have hnodup : (dg_qs (p := p) level).Nodup := by
        rw [dg_qs]
        exact List.Nodup.sublist List.filter_sublist (Finset.nodup_toList (bandsFrom p))
      have hcov : ∀ (q : Fin m) (hq : p ≤ q), q.val < j.val →
          ∀ pr ∈ mixedFiber T.atlas (symAtlas T.atlas σ) p π q sign level α,
            UnderPrefix p π ⟨level, pr.1⟩ → UnderPrefix q 0 ⟨level, pr.2⟩ →
              z ∈ L.domain sign ⟨level, pr.1⟩ ∧ z ∈ (Ls q hq).domain sign ⟨level, pr.2⟩ := by
        intro q hq hlt pr hpr h1 h2
        exact ((hL.1 sign lab z hz).2 q hq hlt pr hpr h1 h2)
      have hxG : x ∈ (dg_mixed T slot σ sign level α (dg_qs (p := p) level)).domain (hmix ▸ rA.repG) :=
        dg_cast_mem hmix rA.repG (dg_cast_add_mem hgt r hx).2
      have htagG : (dg_mixed T slot σ sign level α (dg_qs (p := p) level)).tag (hmix ▸ rA.repG) = E.lift sign j := by
        rw [dg_cast_tag hmix rA.repG, (dg_cast_add_tag hgt r).2, htag']
      have hlogM := dg_fold_log T slot σ R A a E Lq L Ls hlab hw hSre hSent Kt Ks hTailAbs hSymAbs hcov
        (dg_qs (p := p) level) hqs hnodup (hmix ▸ rA.repG) hxG htagG
      let support : ℝ := (dg_sumCards T slot σ sign level α (dg_qs (p := p) level) : ℝ) + dg_coords T slot σ sign level α (dg_qs (p := p) level)
      let sym : ℝ := ∑ q : Fin m, |Ks q|
      have hU0 : 0 ≤ support + (word.length : ℝ) * Real.log 2 + sym * S := by
        have hsup0 : 0 ≤ support :=
          add_nonneg (Nat.cast_nonneg _) (dg_coords_nonneg T slot σ sign level α (dg_qs (p := p) level))
        have hlen0 : 0 ≤ (word.length : ℝ) * Real.log 2 :=
          mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
        have hsymS : 0 ≤ sym * S := mul_nonneg hsym0 hS0
        exact add_nonneg (add_nonneg hsup0 hlen0) hsymS
      have hlogM' : logPlusNorm (complexIndependentJet word (mixG.value rA.repG) x) ≤
          support + (word.length : ℝ) * Real.log 2 + |Kt| * S + sym * S := by
        rw [dg_jet_congr (dg_cast_value hmix rA.repG) word x]
        dsimp only [support, sym, S, level, x] at hlogM ⊢
        exact hlogM
      have hSlotU : |Kt| * S ≤ support + (word.length : ℝ) * Real.log 2 + |Kt| * S + sym * S := by
        linarith
      have hmax : max (logPlusNorm (complexIndependentJet word (slotG.value rA.repF) x))
          (logPlusNorm (complexIndependentJet word (mixG.value rA.repG) x)) ≤
          support + (word.length : ℝ) * Real.log 2 + |Kt| * S + sym * S :=
        max_le (hlogS.trans hSlotU) hlogM'
      have hv : logPlusNorm (complexIndependentJet word (g.value r) x) ≤
          support + ((word.length : ℝ) + 1) * Real.log 2 + |Kt| * S + sym * S := by
        calc logPlusNorm (complexIndependentJet word (g.value r) x)
            ≤ Real.log 2 + max (logPlusNorm (complexIndependentJet word (slotG.value rA.repF) x))
                (logPlusNorm (complexIndependentJet word (mixG.value rA.repG) x)) := by
              rw [hsplit]
              exact dg_log_add _ _
          _ ≤ Real.log 2 + (support + (word.length : ℝ) * Real.log 2 + |Kt| * S + sym * S) := by
              linarith
          _ = support + ((word.length : ℝ) + 1) * Real.log 2 + |Kt| * S + sym * S := by ring
      have hpiece : support + ((word.length : ℝ) + 1) * Real.log 2 ≤ derivGrowthExtra T slot σ Lq := by
        have hfib := dg_support_le T slot σ Lq (mem_tailGrowthLabels hlab.requestedMainLabel)
        have hlenN : word.length ≤ Lq.derivatives.sup List.length :=
          Finset.le_sup (f := List.length) hw
        have hlenR : (word.length : ℝ) ≤ ((Lq.derivatives.sup List.length : ℕ) : ℝ) := by
          exact_mod_cast hlenN
        have hstep : ((word.length : ℝ) + 1) * Real.log 2 ≤ (word.length : ℝ) + 1 := by
          have h0 : 0 ≤ (word.length : ℝ) + 1 := by positivity
          calc ((word.length : ℝ) + 1) * Real.log 2
              ≤ ((word.length : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left dg_log_two_le_one h0
            _ = (word.length : ℝ) + 1 := mul_one _
        dsimp only [support, level]
        unfold derivGrowthExtra
        linarith [hfib, hlenR, hstep]
      have hclosed := dg_close hS1 hv hpiece hextra0
      calc logPlusNorm (complexIndependentJet word (g.value r) x)
          ≤ (|Kt| + sym + derivGrowthExtra T slot σ Lq) * S := hclosed
        _ = Ktot * S := by
            dsimp only [Ktot, sym]
        _ = Ktot * Sre + Ktot * Sent := by
            dsimp only [S]
            ring
  · have hzero := hL.2 sign lab word z hz
    rw [hzero, dg_logPlusNorm_zero]
    calc (0 : ℝ) ≤ Ktot * S := mul_nonneg hKtot0 hS0
      _ = Ktot * Sre + Ktot * Sent := by
          dsimp only [S]
          ring

/- Proof sketch. Threshold: the tail and symbol thresholds and one from the family's
comparison expressions past which the band scales have real part at least one
(`one_le_belowSide_scale`, as `productGrowth`). On the domain a derivative jet at `word` is the
tail jet at `word ++ [slot]` (a word of the tail request of `L`: `slotWords`) plus the fiber
sums of Leibniz products of weighted tail jets and symbol jets at labels of the tail and
symbol requests of `L`; the weights `|λ_q|` and the number of terms are bounded by
`derivGrowthExtra` (it counts the fiber pairs and their coordinate sizes and the word length);
log sizes add. -/
/-- Request-level growth of a derivative tail from that of the tail and the symbols.
Source: 03-separation.tex:93–103; 04-calculus.tex:245–313,356–402. -/
theorem derivGrowth (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a)) (Lq : PacketRequest m n k b)
    (L : ∀ a, TailEvalOn (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas (E a))
    (Ls : ∀ a q (h : p ≤ q), TailEvalOn (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas (E a))
    (L' : ∀ a, TailEvalOn (tailRequested p π R) (derivAtlas T slot σ) (E a))
    (hL : ∀ a, DerivEvalSpec π T.atlas σ (derivAtlas T slot σ) (L a) (Ls a) (L' a)) (Kt : ℝ) (Ks : Fin m → ℝ)
    (ht : TailLabelGrowth (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq)
      (tailRequested p π (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot R)) T.atlas A L Kt)
    (hs : ∀ q (h : p ≤ q), TailLabelGrowth (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q Lq)
      (requestedTailRequest q (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q R)) (σ q h).atlas A (fun a => Ls a q h) (Ks q)) :
    TailLabelGrowth Lq (tailRequested p π R) (derivAtlas T slot σ) A L'
      (|Kt| + ∑ q : Fin m, |Ks q| + derivGrowthExtra T slot σ Lq) := by
  unfold TailLabelGrowth at ht hs ⊢
  obtain ⟨Ht, hHtExp, hHtBelow, hHtFringe⟩ := ht
  let Hs : Fin m → RateThreshold m := fun q =>
    if hq : p ≤ q then (hs q hq).choose else ⟨[]⟩
  let Hflat : List (RateExpression m × ℝ) :=
    (List.finRange m).flatMap fun q => (Hs q).comparisons
  let Hone : RateThreshold m :=
    ⟨(List.finRange m).map fun j => (RateExpression.logarithm j, 720 * A.commonBound + 1)⟩
  let H : RateThreshold m := ⟨(Ht.comparisons ++ Hflat) ++ Hone.comparisons⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hHtExp e he
      · obtain ⟨q, _, heq⟩ := List.mem_flatMap.mp he
        by_cases hpq : p ≤ q
        · have he' : e ∈ (hs q hpq).choose.comparisons := by simpa [Hs, hpq] using heq
          exact ((hs q hpq).choose_spec).1 e he'
        · simp [Hs, hpq] at heq
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      obtain ⟨t, htmem, hte⟩ := A.logarithm_comparisons j
      exact ⟨t, htmem, hte.symm⟩
  · intro i sign j α word hw z use
    have hz : z ∈ ((A.test i).geometry.room sign j).belowSide :=
      (A.test i).ownerRegion_onTail_subset (L' i).room sign j .band use.1.1
    have hReady : H.Ready (A.test i).path z.re := use.1.2.2
    have hlab : (A.test i).MainDemandAt Lq sign ⟨j.castSucc, α⟩ z :=
      PacketTest.mainDemandAt_mono ((A.test i).ownerRegion_onTail_subset (L' i).room) use.2
    let Sre : ℝ := (((A.test i).geometry.determination sign j).scale j z).re
    let Sent : ℝ := (A.test i).path.enteringExceptional j
    have hSre : 1 ≤ Sre := dg_one_le_belowSide_scale (A.test i).geometry hz (A.geometry_bound i)
      (hReady _ (List.mem_append_right (Ht.comparisons ++ Hflat)
        (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
    have hSent : 0 ≤ Sent := dg_entering_nonnegative (A.test i).path j
    have hReadyHt : Ht.Ready (A.test i).path z.re := fun e he =>
      hReady e (List.mem_append_left Hone.comparisons (List.mem_append_left Hflat he))
    have hTail : ∀ (β : Space j.val) (u : List (ComplexDerivativeSlot (n + k))),
        u ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq).derivatives →
        (A.test i).MainDemandAt (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq)
          sign ⟨j.castSucc, β⟩ z →
        logPlusNorm (((L i).raw sign ⟨j.castSucc, β⟩).jet u z) ≤ Kt * Sre + Kt * Sent :=
      fun β u hu hlab' => hHtBelow i sign j β u hu z
        ⟨⟨use.1.1, use.1.2.1, hReadyHt⟩,
          (A.test i).mainDemandAt_onTail (L i).room (side := sign) (j := j) use.1.1.1 hlab'⟩
    have hSym : ∀ (q : Fin m) (hq : p ≤ q) (β : Space j.val)
        (u : List (ComplexDerivativeSlot (n + k))),
        u ∈ Lq.derivatives →
        (A.test i).MainDemandAt (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q Lq)
          sign ⟨j.castSucc, β⟩ z →
        logPlusNorm ((((Ls i q hq).raw sign ⟨j.castSucc, β⟩).jet u z)) ≤
          Ks q * Sre + Ks q * Sent := by
      intro q hq β u hu hlab'
      have hReadyHs : (hs q hq).choose.Ready (A.test i).path z.re := by
        intro e he
        have hmem : e ∈ Hflat := by
          refine List.mem_flatMap.mpr ⟨q, List.mem_finRange q, ?_⟩
          simpa [Hs, hq] using he
        exact hReady e (List.mem_append_left Hone.comparisons
          (List.mem_append_right Ht.comparisons hmem))
      exact ((hs q hq).choose_spec).2.1 i sign j β u hu z
        ⟨⟨use.1.1, use.1.2.1, hReadyHs⟩,
          (A.test i).mainDemandAt_onTail (Ls i q hq).room (side := sign) (j := j) use.1.1.1 hlab'⟩
    exact dg_at_point T slot σ R A i (E i) Lq (L i) (fun q h => Ls i q h) (L' i) (hL i) Kt Ks hlab hw
      hSre hSent hTail hSym
  · intro i sign j α word hw z use hlab
    have hz : z ∈ ((A.test i).geometry.room sign j).fringe :=
      (A.test i).ownerRegion_onTail_subset (L' i).room sign j .fringe use.1
    have hReady : H.Ready (A.test i).path z.re := use.2.2
    let Sre : ℝ := (((A.test i).geometry.determination sign j).scale j z).re
    have hzB : z ∈ ((A.test i).geometry.room sign j).belowSide :=
      BandRoom.fringe_subset_belowSide _ hz
    have hSre : 1 ≤ Sre := dg_one_le_belowSide_scale (A.test i).geometry hzB (A.geometry_bound i)
      (hReady _ (List.mem_append_right (Ht.comparisons ++ Hflat)
        (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
    have hReadyHt : Ht.Ready (A.test i).path z.re := fun e he =>
      hReady e (List.mem_append_left Hone.comparisons (List.mem_append_left Hflat he))
    have hTail : ∀ (β : Space j.val) (u : List (ComplexDerivativeSlot (n + k))),
        u ∈ (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq).derivatives →
        (A.test i).MainDemandAt (derivTailRequest T.atlas (symAtlas T.atlas σ) p π slot Lq)
          sign ⟨j.castSucc, β⟩ z →
        logPlusNorm (((L i).raw sign ⟨j.castSucc, β⟩).jet u z) ≤ Kt * Sre + Kt * 0 := by
      intro β u hu hlab'
      have hfr := hHtFringe i sign j β u hu z ⟨use.1, use.2.1, hReadyHt⟩ hlab'
      rw [mul_zero, add_zero]
      exact hfr
    have hSym : ∀ (q : Fin m) (hq : p ≤ q) (β : Space j.val)
        (u : List (ComplexDerivativeSlot (n + k))),
        u ∈ Lq.derivatives →
        (A.test i).MainDemandAt (derivSymbolRequest T.atlas (symAtlas T.atlas σ) p π q Lq)
          sign ⟨j.castSucc, β⟩ z →
        logPlusNorm ((((Ls i q hq).raw sign ⟨j.castSucc, β⟩).jet u z)) ≤
          Ks q * Sre + Ks q * 0 := by
      intro q hq β u hu hlab'
      have hReadyHs : (hs q hq).choose.Ready (A.test i).path z.re := by
        intro e he
        have hmem : e ∈ Hflat := by
          refine List.mem_flatMap.mpr ⟨q, List.mem_finRange q, ?_⟩
          simpa [Hs, hq] using he
        exact hReady e (List.mem_append_left Hone.comparisons
          (List.mem_append_right Ht.comparisons hmem))
      have hfr := ((hs q hq).choose_spec).2.2 i sign j β u hu z ⟨use.1, use.2.1, hReadyHs⟩ hlab'
      rw [mul_zero, add_zero]
      exact hfr
    have hpoint := dg_at_point T slot σ R A i (E i) Lq (L i) (fun q h => Ls i q h) (L' i) (hL i) Kt Ks
      hlab hw hSre le_rfl hTail hSym
    rw [mul_zero, add_zero] at hpoint
    exact hpoint

end

end Hilbert16.OwningSymbols

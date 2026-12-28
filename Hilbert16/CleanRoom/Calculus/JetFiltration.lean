import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-! # Functions which are small with their derivatives along a filter

A family of functions of the independent inputs is read at one point for each index. It has order `M` at the scale
`Λ` when, along the filter, it and its derivatives of length at most `N` are at most `exp (-M' Λ)` for every
`M' < M`. Fixed losses are absorbed by the scale, so the orders form a filtration of the ring of families: they add
under products, they pass to derivatives, to sums and to substitutions with bounded derivatives, and the extracted
symbol `exp (-a Z)` has order `a` when the real part of `Z` is the scale.
Source: `04-calculus.tex:101–109,291–306,337–354,494–537,1012–1031`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {I : Type*} {d e : ℕ}

/-- The derivative in one real or imaginary independent direction. -/
def slotD (s : ComplexDerivativeSlot d) (f : ComplexSpace d → ℂ) : ComplexSpace d → ℂ := fun x =>
  fderiv ℝ f x (Pi.single s.1 (if s.2 then Complex.I else 1))

theorem jet_cons (s : ComplexDerivativeSlot d) (w : List (ComplexDerivativeSlot d)) (f : ComplexSpace d → ℂ) :
    complexIndependentJet (s :: w) f = slotD s (complexIndependentJet w f) := by
  obtain ⟨j, im⟩ := s
  rfl

theorem jet_concat (w : List (ComplexDerivativeSlot d)) (s : ComplexDerivativeSlot d) (f : ComplexSpace d → ℂ) :
    complexIndependentJet (w ++ [s]) f = complexIndependentJet w (slotD s f) := by
  induction w with
  | nil => exact jet_cons s [] f
  | cons t w ih => rw [List.cons_append, jet_cons, jet_cons, ih]

/-! ### One function near one point -/

abbrev SmoothAt (f : ComplexSpace d → ℂ) (x : ComplexSpace d) : Prop := ContDiffAt ℝ (⊤ : ℕ∞) f x

theorem SmoothAt.near {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have one : ContDiffAt ℝ 1 f x := h.of_le (by exact_mod_cast le_top)
  filter_upwards [one.eventually (by simp)] with y hy
  exact hy.differentiableAt (by simp)

theorem SmoothAt.slotD {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x)
    (s : ComplexDerivativeSlot d) : SmoothAt (slotD s f) x :=
  (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const

theorem slotD_congr {f g : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : f =ᶠ[𝓝 x] g) (s : ComplexDerivativeSlot d) :
    slotD s f =ᶠ[𝓝 x] slotD s g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  simp only [slotD, hy]

theorem slotD_add {f g : ComplexSpace d → ℂ} {x : ComplexSpace d} (hf : SmoothAt f x) (hg : SmoothAt g x)
    (s : ComplexDerivativeSlot d) : slotD s (f + g) =ᶠ[𝓝 x] slotD s f + slotD s g := by
  filter_upwards [hf.near, hg.near] with y fy gy
  simp only [slotD, Pi.add_apply, fderiv_add fy gy, add_apply]

theorem slotD_neg (f : ComplexSpace d → ℂ) (s : ComplexDerivativeSlot d) : slotD s (-f) = -slotD s f := by
  funext y
  simp only [slotD, Pi.neg_apply, fderiv_neg, neg_apply]

theorem slotD_mul {f g : ComplexSpace d → ℂ} {x : ComplexSpace d} (hf : SmoothAt f x) (hg : SmoothAt g x)
    (s : ComplexDerivativeSlot d) : slotD s (f * g) =ᶠ[𝓝 x] slotD s f * g + f * slotD s g := by
  filter_upwards [hf.near, hg.near] with y fy gy
  have h : fderiv ℝ (f * g) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y := fderiv_mul fy gy
  simp only [slotD, h, Pi.add_apply, Pi.mul_apply, add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem slotD_const (c : ℂ) (s : ComplexDerivativeSlot d) : slotD s (fun _ : ComplexSpace d => c) = 0 := by
  funext y
  simp only [slotD, fderiv_fun_const, Pi.zero_apply, zero_apply]

/-- Independent derivatives commute. Source: `04-calculus.tex:101–109`. -/
theorem slotD_comm {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (hf : SmoothAt f x)
    (s t : ComplexDerivativeSlot d) : slotD s (slotD t f) =ᶠ[𝓝 x] slotD t (slotD s f) := by
  have two : ContDiffAt ℝ 2 f x := hf.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.mpr le_top)
  filter_upwards [two.eventually (by simp)] with y hy
  have der : DifferentiableAt ℝ (fderiv ℝ f) y := (hy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have sym : IsSymmSndFDerivAt ℝ f y := hy.isSymmSndFDerivAt (by simp)
  have apply (v w : ComplexSpace d) :
      fderiv ℝ (fun z => fderiv ℝ f z v) y w = fderiv ℝ (fderiv ℝ f) y w v := by
    rw [fderiv_clm_apply der (differentiableAt_const v)]
    simp
  unfold slotD
  rw [apply, apply]
  exact sym _ _

/-! ### Orders along a filter -/

variable (H : Filter I) (Λ : I → ℝ) (X : I → ComplexSpace d)

/-- Order `M` of a family with its derivatives of length at most `N`.
Source: `04-calculus.tex:101–109,291–306`. -/
structure JetOrder (N : ℕ) (M : ℝ) (u : I → ComplexSpace d → ℂ) : Prop where
  smooth : ∀ᶠ i in H, SmoothAt (u i) (X i)
  word : ∀ w : List (ComplexDerivativeSlot d), w.length ≤ N → ∀ M' < M,
    ∀ᶠ i in H, ‖complexIndependentJet w (u i) (X i)‖ ≤ Real.exp (-M' * Λ i)

variable {H Λ X}

theorem JetOrder.base {M : ℝ} {u : I → ComplexSpace d → ℂ} (smooth : ∀ᶠ i in H, SmoothAt (u i) (X i))
    (bound : ∀ M' < M, ∀ᶠ i in H, ‖u i (X i)‖ ≤ Real.exp (-M' * Λ i)) : JetOrder H Λ X 0 M u where
  smooth := smooth
  word w hw := by
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    exact bound

theorem JetOrder.value {N : ℕ} {M : ℝ} {u : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X N M u) :
    ∀ M' < M, ∀ᶠ i in H, ‖u i (X i)‖ ≤ Real.exp (-M' * Λ i) := h.word [] (Nat.zero_le _)

theorem JetOrder.zero_le {N : ℕ} {M : ℝ} {u : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X N M u) :
    JetOrder H Λ X 0 M u := .base h.smooth h.value

theorem JetOrder.slot {N : ℕ} {M : ℝ} {u : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X (N + 1) M u)
    (s : ComplexDerivativeSlot d) : JetOrder H Λ X N M fun i => slotD s (u i) where
  smooth := h.smooth.mono fun i hi => hi.slotD s
  word w hw L hL := by
    simpa only [jet_concat] using h.word (w ++ [s]) (by simpa using hw) L hL

theorem JetOrder.step {N : ℕ} {M : ℝ} {u : I → ComplexSpace d → ℂ} (value : JetOrder H Λ X 0 M u)
    (slots : ∀ s, JetOrder H Λ X N M fun i => slotD s (u i)) : JetOrder H Λ X (N + 1) M u where
  smooth := value.smooth
  word w hw L hL := by
    induction w using List.reverseRecOn with
    | nil => exact value.value L hL
    | append_singleton w s =>
      simp only [jet_concat]
      exact (slots s).word w (by simpa using hw) L hL

theorem JetOrder.mono {N : ℕ} {M M' : ℝ} {u : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X N M u) (le : M' ≤ M) :
    JetOrder H Λ X N M' u := ⟨h.smooth, fun w hw L hL => h.word w hw L (hL.trans_le le)⟩

theorem JetOrder.lower {N N' : ℕ} {M : ℝ} {u : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X N M u) (le : N' ≤ N) :
    JetOrder H Λ X N' M u := ⟨h.smooth, fun w hw => h.word w (hw.trans le)⟩

theorem JetOrder.weaken {N : ℕ} {M : ℝ} {u : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X (N + 1) M u) :
    JetOrder H Λ X N M u := h.lower (Nat.le_succ N)

theorem JetOrder.congr {N : ℕ} {M : ℝ} {u v : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X N M u)
    (eq : ∀ᶠ i in H, u i =ᶠ[𝓝 (X i)] v i) : JetOrder H Λ X N M v := by
  have base {u v : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X 0 M u) (eq : ∀ᶠ i in H, u i =ᶠ[𝓝 (X i)] v i) :
      JetOrder H Λ X 0 M v := by
    refine .base ?_ fun L hL => ?_
    · filter_upwards [h.smooth, eq] with i hi e
      exact hi.congr_of_eventuallyEq e.symm
    · filter_upwards [h.value L hL, eq] with i hi e
      rwa [← e.self_of_nhds]
  induction N generalizing u v with
  | zero => exact base h eq
  | succ N ih => exact .step (base h.zero_le eq) fun s => ih (h.slot s) (eq.mono fun i e => slotD_congr e s)

/-- A fixed factor is absorbed by the scale. Source: `04-calculus.tex:291–306`. -/
theorem absorb (large : Tendsto Λ H atTop) (C : ℝ) {L L' : ℝ} (lt : L' < L) :
    ∀ᶠ i in H, C * Real.exp (-L * Λ i) ≤ Real.exp (-L' * Λ i) := by
  filter_upwards [large.eventually_ge_atTop (Real.log (max C 1) / (L - L'))] with i hi
  have pos : 0 < L - L' := sub_pos.mpr lt
  have big : Real.log (max C 1) ≤ (L - L') * Λ i := by
    rw [div_le_iff₀ pos] at hi
    linarith
  calc C * Real.exp (-L * Λ i) ≤ max C 1 * Real.exp (-L * Λ i) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ = Real.exp (Real.log (max C 1)) * Real.exp (-L * Λ i) := by rw [Real.exp_log (by positivity)]
    _ = Real.exp (Real.log (max C 1) + -L * Λ i) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-L' * Λ i) := Real.exp_le_exp.mpr (by linarith)

theorem JetOrder.zero (N : ℕ) (M : ℝ) : JetOrder H Λ X N M 0 := by
  have base : JetOrder H Λ X 0 M (0 : I → ComplexSpace d → ℂ) :=
    .base (Eventually.of_forall fun i => contDiffAt_const) fun L _ => Eventually.of_forall fun i => by
      simpa using (Real.exp_pos _).le
  induction N with
  | zero => exact base
  | succ N ih =>
    refine .step base fun s => ?_
    have : (fun i => slotD s ((0 : I → ComplexSpace d → ℂ) i)) = 0 := funext fun i => slotD_const 0 s
    rw [this]
    exact ih

theorem JetOrder.neg {N : ℕ} {M : ℝ} {u : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X N M u) :
    JetOrder H Λ X N M (-u) := by
  induction N generalizing u with
  | zero => exact .base (h.smooth.mono fun i hi => hi.neg) fun L hL => by simpa using h.value L hL
  | succ N ih =>
    refine .step (.base (h.smooth.mono fun i hi => hi.neg) fun L hL => by simpa using h.value L hL) fun s => ?_
    have : (fun i => slotD s ((-u) i)) = -fun i => slotD s (u i) := funext fun i => slotD_neg (u i) s
    rw [this]
    exact ih (h.slot s)

theorem JetOrder.add (large : Tendsto Λ H atTop) {N : ℕ} {M : ℝ} {u v : I → ComplexSpace d → ℂ}
    (hu : JetOrder H Λ X N M u) (hv : JetOrder H Λ X N M v) : JetOrder H Λ X N M (u + v) := by
  have base {u v : I → ComplexSpace d → ℂ} (hu : JetOrder H Λ X 0 M u) (hv : JetOrder H Λ X 0 M v) :
      JetOrder H Λ X 0 M (u + v) := by
    refine .base (by filter_upwards [hu.smooth, hv.smooth] with i a b using a.add b) fun L hL => ?_
    obtain ⟨L', h1, h2⟩ := exists_between hL
    filter_upwards [hu.value L' h2, hv.value L' h2, absorb large 2 h1] with i a b c
    calc ‖(u + v) i (X i)‖ ≤ ‖u i (X i)‖ + ‖v i (X i)‖ := norm_add_le _ _
      _ ≤ 2 * Real.exp (-L' * Λ i) := by linarith
      _ ≤ _ := c
  induction N generalizing u v with
  | zero => exact base hu hv
  | succ N ih =>
    refine .step (base hu.zero_le hv.zero_le) fun s => (ih (hu.slot s) (hv.slot s)).congr ?_
    filter_upwards [hu.smooth, hv.smooth] with i a b
    exact (slotD_add a b s).symm

theorem JetOrder.sub (large : Tendsto Λ H atTop) {N : ℕ} {M : ℝ} {u v : I → ComplexSpace d → ℂ}
    (hu : JetOrder H Λ X N M u) (hv : JetOrder H Λ X N M v) : JetOrder H Λ X N M (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add large hv.neg

theorem JetOrder.sum (large : Tendsto Λ H atTop) {N : ℕ} {M : ℝ} {ι : Type*} (S : Finset ι)
    {u : ι → I → ComplexSpace d → ℂ} (h : ∀ j ∈ S, JetOrder H Λ X N M (u j)) :
    JetOrder H Λ X N M (∑ j ∈ S, u j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact JetOrder.zero N M
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j S)).add large (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

/-- Orders add under products, with all derivatives. Source: `04-calculus.tex:245–268,291–306`. -/
theorem JetOrder.mul (large : Tendsto Λ H atTop) {N : ℕ} {M M' : ℝ} {u v : I → ComplexSpace d → ℂ}
    (hu : JetOrder H Λ X N M u) (hv : JetOrder H Λ X N M' v) : JetOrder H Λ X N (M + M') (u * v) := by
  have base {u v : I → ComplexSpace d → ℂ} (hu : JetOrder H Λ X 0 M u) (hv : JetOrder H Λ X 0 M' v) :
      JetOrder H Λ X 0 (M + M') (u * v) := by
    refine .base (by filter_upwards [hu.smooth, hv.smooth] with i a b using a.mul b) fun L hL => ?_
    have pos : 0 < (M + M' - L) / 2 := by linarith
    filter_upwards [hu.value (M - (M + M' - L) / 2) (by linarith), hv.value (M' - (M + M' - L) / 2) (by linarith)] with i a b
    calc ‖(u * v) i (X i)‖ = ‖u i (X i)‖ * ‖v i (X i)‖ := norm_mul _ _
      _ ≤ Real.exp (-(M - (M + M' - L) / 2) * Λ i) * Real.exp (-(M' - (M + M' - L) / 2) * Λ i) :=
        mul_le_mul a b (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-L * Λ i) := by
        rw [← Real.exp_add]
        congr 1
        ring
  induction N generalizing u v with
  | zero => exact base hu hv
  | succ N ih =>
    refine .step (base hu.zero_le hv.zero_le) fun s => ((ih (hu.slot s) hv.weaken).add large (ih hu.weaken (hv.slot s))).congr ?_
    filter_upwards [hu.smooth, hv.smooth] with i a b
    exact (slotD_mul a b s).symm

/-- Bounded constants have order zero. -/
theorem JetOrder.bounded (large : Tendsto Λ H atTop) (N : ℕ) {c : I → ℂ} {C : ℝ} (bound : ∀ᶠ i in H, ‖c i‖ ≤ C) :
    JetOrder H Λ X N 0 fun i _ => c i := by
  have base : JetOrder H Λ X 0 0 fun i (_ : ComplexSpace d) => c i := by
    refine .base (Eventually.of_forall fun i => contDiffAt_const) fun L hL => ?_
    filter_upwards [bound, absorb large C hL] with i a b
    refine a.trans (le_trans ?_ b)
    simp
  cases N with
  | zero => exact base
  | succ N =>
    refine .step base fun s => ?_
    have : (fun i => slotD s ((fun i (_ : ComplexSpace d) => c i) i)) = 0 := funext fun i => slotD_const (c i) s
    rw [this]
    exact JetOrder.zero N 0

/-! ### Real parts, exponentials and substitutions -/

/-- The part of a derivative in a complex direction. -/
theorem direction_sum (w : ComplexSpace e) :
    w = ∑ c, ((w c).re • (Pi.single c 1 : ComplexSpace e) + (w c).im • (Pi.single c Complex.I : ComplexSpace e)) := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Complex.real_smul, mul_one]
    exact (Complex.re_add_im (w j)).symm
  · intro c _ hc
    simp [Pi.single_eq_of_ne (Ne.symm hc)]
  · exact fun h => (h (Finset.mem_univ j)).elim

theorem direction_apply (L : ComplexSpace e →L[ℝ] ℂ) (w : ComplexSpace e) :
    L w = ∑ c, (((w c).re : ℂ) * L (Pi.single c 1) + ((w c).im : ℂ) * L (Pi.single c Complex.I)) := by
  conv_lhs => rw [direction_sum w]
  simp only [map_sum, map_add, map_smul, Complex.real_smul]

theorem SmoothAt.re {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) :
    SmoothAt (fun y => ((f y).re : ℂ)) x :=
  (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).contDiffAt.comp x h

theorem slotD_re {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) (s : ComplexDerivativeSlot d) :
    slotD s (fun y => ((f y).re : ℂ)) =ᶠ[𝓝 x] fun y => ((slotD s f y).re : ℂ) := by
  filter_upwards [h.near] with y hy
  have := ((Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => ((f y).re : ℂ)) y _ = _
  rw [show (fun y => ((f y).re : ℂ)) = (Complex.ofRealCLM.comp Complex.reCLM) ∘ f from rfl, this]
  rfl

theorem JetOrder.re {N : ℕ} {M : ℝ} {u : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X N M u) :
    JetOrder H Λ X N M fun i y => ((u i y).re : ℂ) := by
  have base {u : I → ComplexSpace d → ℂ} (h : JetOrder H Λ X 0 M u) :
      JetOrder H Λ X 0 M fun i y => ((u i y).re : ℂ) := by
    refine .base (h.smooth.mono fun i hi => hi.re) fun L hL => (h.value L hL).mono fun i hi => ?_
    refine le_trans ?_ hi
    rw [Complex.norm_real]
    exact Complex.abs_re_le_norm _
  induction N generalizing u with
  | zero => exact base h
  | succ N ih =>
    refine .step (base h.zero_le) fun s => (ih (h.slot s)).congr ?_
    exact h.smooth.mono fun i hi => (slotD_re hi s).symm

/-- A fixed multiple keeps the order. -/
theorem JetOrder.smul (large : Tendsto Λ H atTop) {N : ℕ} {M : ℝ} {u : I → ComplexSpace d → ℂ}
    (h : JetOrder H Λ X N M u) (c : ℂ) : JetOrder H Λ X N M fun i y => c * u i y := by
  have := (JetOrder.bounded (H := H) (Λ := Λ) (X := X) large N (c := fun _ => c)
    (Eventually.of_forall fun _ => le_rfl)).mul large h
  rwa [zero_add] at this

theorem JetOrder.im (large : Tendsto Λ H atTop) {N : ℕ} {M : ℝ} {u : I → ComplexSpace d → ℂ}
    (h : JetOrder H Λ X N M u) : JetOrder H Λ X N M fun i y => ((u i y).im : ℂ) := by
  have := (h.smul large (-Complex.I)).re
  simpa using this

theorem JetOrder.conj (large : Tendsto Λ H atTop) {N : ℕ} {M : ℝ} {u : I → ComplexSpace d → ℂ}
    (h : JetOrder H Λ X N M u) : JetOrder H Λ X N M fun i y => (starRingEnd ℂ) (u i y) := by
  have := h.re.sub large ((h.im large).smul large Complex.I)
  refine this.congr (Eventually.of_forall fun i => Eventually.of_forall fun y => ?_)
  apply Complex.ext <;> simp

theorem SmoothAt.cexp {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) :
    SmoothAt (fun y => Complex.exp (f y)) x := ContDiffAt.cexp h

theorem slotD_exp {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : SmoothAt f x) (s : ComplexDerivativeSlot d) :
    slotD s (fun y => Complex.exp (f y)) =ᶠ[𝓝 x] slotD s f * fun y => Complex.exp (f y) := by
  filter_upwards [h.near] with y hy
  simp only [slotD, hy.hasFDerivAt.cexp.fderiv, Pi.mul_apply, smul_apply, smul_eq_mul]
  ring

/-- The extracted symbol `exp (-a Z)` has order `a` with all derivatives, when the scale is the real part of `Z` and
the derivatives of `Z` have order zero. Source: `04-calculus.tex:337–354,356–402`. -/
theorem JetOrder.exp (large : Tendsto Λ H atTop) {Z : I → ComplexSpace d → ℂ} {N : ℕ}
    (tame : JetOrder H Λ X N 0 Z) (rate : ∀ᶠ i in H, (Z i (X i)).re = Λ i) (a : ℝ) :
    JetOrder H Λ X N a fun i y => Complex.exp (-(a : ℂ) * Z i y) := by
  have smooth : ∀ᶠ i in H, SmoothAt (fun y => -(a : ℂ) * Z i y) (X i) :=
    tame.smooth.mono fun i hi => contDiffAt_const.mul hi
  have base : JetOrder H Λ X 0 a fun i y => Complex.exp (-(a : ℂ) * Z i y) := by
    refine .base (smooth.mono fun i hi => hi.cexp) fun L hL => ?_
    filter_upwards [rate, large.eventually_ge_atTop 0] with i r pos
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have : (-(a : ℂ) * Z i (X i)).re = -a * Λ i := by
      rw [← Complex.ofReal_neg, Complex.re_ofReal_mul, r]
    rw [this]
    nlinarith
  induction N with
  | zero => exact base
  | succ N ih =>
    refine .step base fun s => ?_
    have part := ((tame.slot s).smul large (-(a : ℂ))).mul large (ih tame.weaken)
    rw [zero_add] at part
    refine part.congr ?_
    filter_upwards [smooth, tame.smooth] with i hi hz
    refine EventuallyEq.symm ((slotD_exp hi s).trans ?_)
    have : slotD s (fun y => -(a : ℂ) * Z i y) =ᶠ[𝓝 (X i)] fun y => -(a : ℂ) * slotD s (Z i) y := by
      filter_upwards [slotD_mul (f := fun _ => -(a : ℂ)) contDiffAt_const hz s] with y hy
      refine hy.trans ?_
      simp [slotD_const]
    filter_upwards [this] with y hy
    simp only [Pi.mul_apply, hy]

/-- The chain rule in the independent real directions. -/
theorem slotD_comp {u : ComplexSpace e → ℂ} {φ : ComplexSpace d → ComplexSpace e} {x : ComplexSpace d}
    (hu : SmoothAt u (φ x)) (hφ : ∀ c, SmoothAt (fun y => φ y c) x) (s : ComplexDerivativeSlot d) :
    slotD s (fun y => u (φ y)) =ᶠ[𝓝 x] fun y => ∑ c,
      (((slotD s (fun y => φ y c) y).re : ℂ) * slotD (c, false) u (φ y) +
        ((slotD s (fun y => φ y c) y).im : ℂ) * slotD (c, true) u (φ y)) := by
  have cont : ContinuousAt φ x := continuousAt_pi.mpr fun c => (hφ c).continuousAt
  filter_upwards [cont.eventually hu.near, eventually_all.mpr fun c => (hφ c).near] with y uy φy
  have inner : HasFDerivAt φ (ContinuousLinearMap.pi fun c => fderiv ℝ (fun y => φ y c) y) y :=
    hasFDerivAt_pi.mpr fun c => (φy c).hasFDerivAt
  have chain := (uy.hasFDerivAt.comp y inner).fderiv
  change fderiv ℝ (u ∘ φ) y _ = _
  rw [chain]
  refine (direction_apply (fderiv ℝ u (φ y)) fun c => slotD s (fun y => φ y c) y).trans ?_
  rfl

/-- Substitution of functions with derivatives of order zero keeps the order.
Source: `04-calculus.tex:905–941,1012–1031`. -/
theorem JetOrder.comp (large : Tendsto Λ H atTop) {N : ℕ} {M : ℝ} {u : I → ComplexSpace e → ℂ}
    {φ : I → ComplexSpace d → ComplexSpace e} (hu : JetOrder H Λ (fun i => φ i (X i)) N M u)
    (smooth : ∀ᶠ i in H, ∀ c, SmoothAt (fun y => φ i y c) (X i))
    (tame : ∀ c s, JetOrder H Λ X N 0 fun i => slotD s fun y => φ i y c) :
    JetOrder H Λ X N M fun i y => u i (φ i y) := by
  have base {u : I → ComplexSpace e → ℂ} (hu : JetOrder H Λ (fun i => φ i (X i)) 0 M u) :
      JetOrder H Λ X 0 M fun i y => u i (φ i y) := by
    refine .base ?_ hu.value
    filter_upwards [hu.smooth, smooth] with i a b
    exact a.comp (X i) (contDiffAt_pi.mpr b)
  induction N generalizing u with
  | zero => exact base hu
  | succ N ih =>
    refine .step (base hu.zero_le) fun s => ?_
    have part : JetOrder H Λ X N M (∑ c,
        ((fun i y => ((slotD s (fun y => φ i y c) y).re : ℂ)) * (fun i y => slotD (c, false) (u i) (φ i y)) +
          (fun i y => ((slotD s (fun y => φ i y c) y).im : ℂ)) * fun i y => slotD (c, true) (u i) (φ i y))) := by
      refine JetOrder.sum large _ fun c _ => ?_
      have t := (tame c s).weaken
      have first := t.re.mul large (ih (hu.slot (c, false)) fun c s => (tame c s).weaken)
      have second := (t.im large).mul large (ih (hu.slot (c, true)) fun c s => (tame c s).weaken)
      rw [zero_add] at first second
      exact first.add large second
    refine part.congr ?_
    filter_upwards [hu.smooth, smooth] with i a b
    refine EventuallyEq.symm ((slotD_comp a b s).trans (Eventually.of_forall fun y => ?_))
    simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply]

#print axioms JetOrder.mul
#print axioms JetOrder.exp
#print axioms JetOrder.comp

end Hilbert16.CleanRoom.Series

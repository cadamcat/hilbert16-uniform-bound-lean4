import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
/-! # Two determinations at one point

The backgrounds of all bands are Taylor realizations of one real background, at the Taylor order of the request. At a point
of two rooms they differ by a high power of the angle, also above the side of the earlier band. The exact rows lose one power
of the logarithm of the earlier band for each dependent node. So the logarithms of the two determinations agree up to any
prescribed inverse power, once the Taylor order exceeds it by the number of nodes.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–57,110–127,141–173`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PrefixLeadModulus
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

theorem background_taylor (A : ControlledPacketTests F b R ι) {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (l : Fin m) :
    ‖((A.test i).geometry.determination sign j).background z l -
        realTaylor R.taylorOrder (fun u => ((A.test i).path.referenceBackground u l : ℂ)) z.re z.im‖ ≤
      bound A * |z.im| ^ (R.taylorOrder + 1) := by
  let B := A.backgroundControl i sign j l
  have hdom : z ∈ B.domain := A.background_domain i sign j l ⟨hz, (A.test i).cut_le_re_of_mem_room hz⟩
  have hsplit : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    apply Complex.ext <;> simp
  have h := B.comparison 0 (Nat.zero_le _) z.re z.im (by rwa [hsplit])
  have href : B.reference = fun u => ((A.test i).path.referenceBackground u l : ℂ) :=
    funext fun u => A.background_reference i sign j l u
  have hval : B.value z = ((A.test i).geometry.determination sign j).background z l := A.background_value i sign j l hz
  simp only [realJet, Function.iterate_zero, id_eq, Nat.sub_zero, hsplit, href, hval] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((A.background_bound i sign j l).trans (le_max_right _ _)) (by positivity))

theorem background_difference (A : ControlledPacketTests F b R ι) {i : ι} {sign : Bool} {p j : Fin m} {z : ℂ}
    (hp : z ∈ ((A.test i).geometry.room sign p).domain) (hj : z ∈ ((A.test i).geometry.room sign j).domain) (l : Fin m) :
    ‖((A.test i).geometry.determination sign p).background z l - ((A.test i).geometry.determination sign j).background z l‖ ≤
      2 * bound A * |z.im| ^ (R.taylorOrder + 1) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (realTaylor R.taylorOrder (fun u => ((A.test i).path.referenceBackground u l : ℂ)) z.re z.im) _).trans ?_
  have h1 := background_taylor A hp l
  have h2 := background_taylor A hj l
  rw [norm_sub_rev] at h2
  linarith

/-- A high power of the angle pays the powers of the logarithm. -/
theorem exists_power (A : ControlledPacketTests F b R ι) {q : ℕ} (order : m + q ≤ R.taylorOrder) (K : ℝ) :
    ∃ L, ∀ i sign p z, z ∈ ((A.test i).geometry.room sign p).domain → Far (A.test i).path L z.re →
      K * (A.test i).path.referenceLog p z.re ^ m * |z.im| ^ (R.taylorOrder + 1) *
        (A.test i).path.referenceLog p z.re ^ q ≤ 1 := by
  refine ⟨max 1 (|K| * (bound A ^ 2) ^ (R.taylorOrder + 1)), fun i sign p z hz far => ?_⟩
  let x := (A.test i).path.referenceLog p z.re
  have x1 : 1 ≤ x := (le_max_left _ _).trans (far.log p)
  have x0 : 0 < x := zero_lt_one.trans_le x1
  have big : |K| * (bound A ^ 2) ^ (R.taylorOrder + 1) ≤ x := (le_max_right _ _).trans (far.log p)
  have h1 : (|z.im| * x) ^ (R.taylorOrder + 1) ≤ (bound A ^ 2) ^ (R.taylorOrder + 1) :=
    pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) x0.le) (angle_log_le hz le_rfl) _
  have h2 : x ^ (m + q) * x ≤ x ^ (R.taylorOrder + 1) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ x1 (by omega)
  have t0 : 0 ≤ |z.im| ^ (R.taylorOrder + 1) := by positivity
  have h3 : (|K| * (x ^ (m + q) * |z.im| ^ (R.taylorOrder + 1))) * x ≤ 1 * x := by
    calc (|K| * (x ^ (m + q) * |z.im| ^ (R.taylorOrder + 1))) * x
        = |K| * ((x ^ (m + q) * x) * |z.im| ^ (R.taylorOrder + 1)) := by ring
      _ ≤ |K| * (x ^ (R.taylorOrder + 1) * |z.im| ^ (R.taylorOrder + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 t0) (abs_nonneg _)
      _ = |K| * (|z.im| * x) ^ (R.taylorOrder + 1) := by rw [mul_pow]; ring
      _ ≤ |K| * (bound A ^ 2) ^ (R.taylorOrder + 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ 1 * x := by rw [one_mul]; exact big
  have h4 := le_of_mul_le_mul_right h3 x0
  refine le_trans ?_ h4
  change K * x ^ m * |z.im| ^ (R.taylorOrder + 1) * x ^ q ≤ _
  have : K * x ^ m * |z.im| ^ (R.taylorOrder + 1) * x ^ q = K * (x ^ (m + q) * |z.im| ^ (R.taylorOrder + 1)) := by
    rw [pow_add]
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)

/-- The logarithms of two determinations at one point, for all nodes which the earlier band retains.
Source: `02-flags.tex:352–364`; `04-calculus.tex:141–173`. -/
theorem exists_comparison (A : ControlledPacketTests F b R ι) {q : ℕ} (order : m + q ≤ R.taylorOrder) :
    ∃ L, ∀ i sign p j z, z ∈ ((A.test i).geometry.room sign p).domain → z ∈ ((A.test i).geometry.room sign j).domain →
      Far (A.test i).path L z.re → ∀ l, p ≤ l →
        ‖((A.test i).geometry.determination sign p).logarithm l z - ((A.test i).geometry.determination sign j).logarithm l z‖ *
          (A.test i).path.referenceLog p z.re ^ q ≤ 1 := by
  suffices each : ∀ l : Fin m, ∃ L, 0 ≤ L ∧ ∀ i sign p j z, z ∈ ((A.test i).geometry.room sign p).domain →
      z ∈ ((A.test i).geometry.room sign j).domain → Far (A.test i).path L z.re → p ≤ l →
        ‖((A.test i).geometry.determination sign p).logarithm l z - ((A.test i).geometry.determination sign j).logarithm l z‖ ≤
          L * (A.test i).path.referenceLog p z.re ^ (m - l.val) * |z.im| ^ (R.taylorOrder + 1) by
    choose L L0 hL using each
    obtain ⟨T, hT⟩ := (Set.finite_range L).bddAbove
    obtain ⟨L', h'⟩ := exists_power A order (max T 0)
    refine ⟨max (max T 1) L', fun i sign p j z hp hj far l hl => ?_⟩
    have x1 : 1 ≤ (A.test i).path.referenceLog p z.re := ((le_max_right T 1).trans (le_max_left _ _)).trans (far.log p)
    refine le_trans ?_ (h' i sign p z hp (far.mono (le_max_right _ _)))
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (hL l i sign p j z hp hj (far.mono ((hT (mem_range_self l)).trans ((le_max_left _ _).trans (le_max_left _ _)))) hl).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul ((hT (mem_range_self l)).trans (le_max_left _ _)) (pow_le_pow_right₀ x1 (Nat.sub_le _ _)) (by positivity)
      (le_max_right _ _)
  intro l
  induction l using WellFoundedGT.induction with
  | ind l ih =>
  by_cases free : l ∈ Set.range F.freeNode
  · obtain ⟨a, rfl⟩ := free
    refine ⟨1, zero_le_one, fun i sign p j z hp hj far _ => ?_⟩
    have x1 := far.log p
    rw [((A.test i).geometry.determination sign p).free_identity z ((A.test i).geometry.domain_inside sign p hp) a,
      ((A.test i).geometry.determination sign j).free_identity z ((A.test i).geometry.domain_inside sign j hj) a, sub_self, norm_zero]
    positivity
  · obtain ⟨s, hls, ha, hzero⟩ := F.leading l free
    have each : ∀ x : Fin m, ∃ L, 0 ≤ L ∧ (l < x → ∀ i sign p j z, z ∈ ((A.test i).geometry.room sign p).domain →
      z ∈ ((A.test i).geometry.room sign j).domain → Far (A.test i).path L z.re → p ≤ x →
        ‖((A.test i).geometry.determination sign p).logarithm x z - ((A.test i).geometry.determination sign j).logarithm x z‖ ≤
          L * (A.test i).path.referenceLog p z.re ^ (m - x.val) * |z.im| ^ (R.taylorOrder + 1)) := fun x => by
      by_cases lx : l < x
      · obtain ⟨L, L0, hL⟩ := ih x lx
        exact ⟨L, L0, fun _ => hL⟩
      · exact ⟨0, le_rfl, fun h => (lx h).elim⟩
    choose L L0 hL using each
    obtain ⟨T', hT'⟩ := (Set.finite_range L).bddAbove
    let T := max T' 1
    have T1 : 1 ≤ T := le_max_right _ _
    have T0 : 0 < T := zero_lt_one.trans_le T1
    have hT (x : Fin m) : L x ≤ T := (hT' (mem_range_self x)).trans (le_max_left _ _)
    obtain ⟨L₁, h₁⟩ := exists_error A one_pos
    obtain ⟨L₂, h₂⟩ := exists_row A free ha hzero
    obtain ⟨L₃, h₃⟩ := exists_power A (q := 0) (by omega) T
    let W := ∑ x, |F.coefficient l x|
    have W0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let K := 2 * (1 + bound A) / F.coefficient l s
    have K0 : 0 < K := by have := bound_pos A; dsimp only [K]; positivity
    let C := W * (3 * K * (2 * T)) + 2 * bound A
    have C0 : 0 ≤ C := by have := bound_pos A; dsimp only [C]; positivity
    refine ⟨max (max (max L₁ L₂) (max L₃ T)) (max C 1), le_trans C0 ((le_max_left _ _).trans (le_max_right _ _)),
      fun i sign p j z hp hj far hpl => ?_⟩
    have f₁ := far.mono (((le_max_left L₁ L₂).trans (le_max_left _ _)).trans (le_max_left _ _))
    have f₂ := far.mono (((le_max_right L₁ L₂).trans (le_max_left _ _)).trans (le_max_left _ _))
    have f₃ := far.mono (((le_max_left L₃ T).trans (le_max_right _ _)).trans (le_max_left _ _))
    have f₄ := far.mono (((le_max_right L₃ T).trans (le_max_right _ _)).trans (le_max_left _ _))
    have f₅ := far.mono ((le_max_right C 1).trans (le_max_right _ _))
    have cC : C ≤ max (max (max L₁ L₂) (max L₃ T)) (max C 1) := (le_max_left _ _).trans (le_max_right _ _)
    let P := (A.test i).path
    let D := (A.test i).geometry.determination sign p
    let D' := (A.test i).geometry.determination sign j
    let x := P.referenceLog p z.re
    let t := |z.im| ^ (R.taylorOrder + 1)
    have t0 : 0 ≤ t := by positivity
    have x1 : 1 ≤ x := f₅.log p
    have x0 : 0 < x := zero_lt_one.trans_le x1
    have xl : P.referenceLog l z.re ≤ x := by
      rcases eq_or_lt_of_le hpl with rfl | h
      · exact le_rfl
      · have := f₅.gap p l h
        change _ ≤ P.referenceLog p z.re
        linarith
    have big : Real.exp (P.referenceLog s z.re) ≤ K * x := by
      obtain ⟨lower, _, _⟩ := h₂ i sign p z hp f₂
      dsimp only [K]
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      have := mul_le_mul_of_nonneg_left x1 (bound_pos A).le
      change F.coefficient l s / 2 * Real.exp (P.referenceLog s z.re) - _ ≤ P.referenceLog l z.re at lower
      nlinarith
    -- the scales of the children
    have child (y : Fin m) : ‖(F.coefficient l y : ℂ) * (Complex.exp (D.logarithm y z) - Complex.exp (D'.logarithm y z))‖ ≤
        |F.coefficient l y| * (3 * K * (2 * T) * x ^ (m - l.val) * t) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hy : y < s
      · simp [hzero y hy]
      · have hsy : s ≤ y := le_of_not_gt hy
        have hly : l < y := hls.trans_le hsy
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have near := hL y hly i sign p j z hp hj (f₄.mono (hT y)) (hpl.trans hly.le)
        have near' : ‖D'.logarithm y z - D.logarithm y z‖ ≤ T * x ^ (m - y.val) * t := by
          rw [norm_sub_rev]
          exact near.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hT y) (by positivity)) t0)
        have small : ‖D'.logarithm y z - D.logarithm y z‖ ≤ 1 := by
          refine near'.trans (le_trans ?_ (h₃ i sign p z hp f₃))
          rw [pow_zero, mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 (Nat.sub_le _ _)) T0.le) t0
        have size : ‖Complex.exp (D.logarithm y z)‖ ≤ 3 * (K * x) := by
          rw [Complex.norm_exp]
          have h1 := (abs_le.mp ((A.test i).geometry.angular_real sign p y z (hpl.trans hly.le) hp)).2
          have h2 := h₁ i sign p z hp f₁
          have h3 : P.referenceLog y z.re ≤ P.referenceLog s z.re := by
            rcases eq_or_lt_of_le hsy with rfl | h
            · exact le_rfl
            · linarith [f₅.gap s y h]
          calc Real.exp (D.logarithm y z).re ≤ Real.exp (P.referenceLog s z.re + 1) := Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp 1 * Real.exp (P.referenceLog s z.re) := by rw [Real.exp_add, mul_comm]
            _ ≤ 3 * (K * x) := mul_le_mul (Real.exp_one_lt_d9.le.trans (by norm_num)) big (Real.exp_pos _).le (by norm_num)
        have split : Complex.exp (D.logarithm y z) - Complex.exp (D'.logarithm y z) =
            -(Complex.exp (D.logarithm y z) * (Complex.exp (D'.logarithm y z - D.logarithm y z) - 1)) := by
          rw [mul_sub, ← Complex.exp_add, add_sub_cancel, mul_one]
          ring
        rw [split, norm_neg, norm_mul]
        have h4 : ‖Complex.exp (D'.logarithm y z - D.logarithm y z) - 1‖ ≤ 2 * (T * x ^ (m - y.val) * t) :=
          (Complex.norm_exp_sub_one_le small).trans (mul_le_mul_of_nonneg_left near' (by norm_num))
        have deg : x * x ^ (m - y.val) ≤ x ^ (m - l.val) := by
          rw [← pow_succ']
          refine pow_le_pow_right₀ x1 ?_
          have h1 := y.isLt
          have h2 := Fin.lt_def.mp hly
          omega
        calc _ ≤ 3 * (K * x) * (2 * (T * x ^ (m - y.val) * t)) :=
              mul_le_mul size h4 (norm_nonneg _) (by positivity)
          _ = 3 * K * (2 * T) * (x * x ^ (m - y.val)) * t := by ring
          _ ≤ 3 * K * (2 * T) * x ^ (m - l.val) * t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left deg (by positivity)) t0
    have row : D.logarithm l z - D'.logarithm l z =
        ∑ y, (F.coefficient l y : ℂ) * (Complex.exp (D.logarithm y z) - Complex.exp (D'.logarithm y z)) +
          (D.background z l - D'.background z l) := by
      rw [D.dependency_identity z ((A.test i).geometry.domain_inside sign p hp) l free,
        D'.dependency_identity z ((A.test i).geometry.domain_inside sign j hj) l free]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have xd : 1 ≤ x ^ (m - l.val) := one_le_pow₀ x1
    calc ‖D.logarithm l z - D'.logarithm l z‖ ≤ W * (3 * K * (2 * T) * x ^ (m - l.val) * t) + 2 * bound A * t := by
          rw [row]
          refine (norm_add_le _ _).trans (add_le_add ?_ (background_difference A hp hj l))
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => child y).trans (le_of_eq ?_))
          rw [← Finset.sum_mul]
      _ ≤ C * x ^ (m - l.val) * t := by
          have : 2 * bound A * t ≤ 2 * bound A * x ^ (m - l.val) * t := by
            refine mul_le_mul_of_nonneg_right ?_ t0
            exact le_mul_of_one_le_right (by have := bound_pos A; positivity) xd
          calc _ ≤ W * (3 * K * (2 * T) * x ^ (m - l.val) * t) + 2 * bound A * x ^ (m - l.val) * t := by linarith
            _ = _ := by dsimp only [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cC (by positivity)) t0

#print axioms exists_comparison

end Hilbert16.CleanRoom.ScaleLoss

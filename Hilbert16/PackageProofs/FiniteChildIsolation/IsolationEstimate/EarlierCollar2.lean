import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar1
/-!
# EarlierCollar

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem ec_norm_exp_sub_exp_le {x y : ℂ} {R : ℝ} (hx : x.re ≤ R) (hy : y.re ≤ R) :
    ‖Complex.exp x - Complex.exp y‖ ≤ Real.exp R * ‖x - y‖ := by
  have hbound : ∀ z ∈ segment ℝ x y, ‖Complex.exp z‖ ≤ Real.exp R := by
    intro z hz
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
    rw [hre]
    calc a * x.re + b * y.re
        ≤ a * R + b * R := by
          exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * R := by ring
      _ = R := by rw [hab, one_mul]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt) hbound (convex_segment x y)
    (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)

theorem ec_norm_realJet_reference
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R Unit)
    (hm : 0 < m) (i : Fin m) (a : ℕ) (ha : a ≤ R.taylorOrder + 1) {u : ℝ}
    (hu : (A.test ()).geometry.commonStart < u) :
    ‖realJet a (fun v => ((A.test ()).path.referenceBackground v i : ℂ)) u‖ ≤
      A.commonBound := by
  let j0 : Fin m := ⟨0, hm⟩
  have hstart : ((A.test ()).geometry.room true j0).start < u := by
    rw [(A.test ()).geometry.common_start]; exact hu
  have hray := (A.test ()).geometry.root_ray j0 rfl true u hstart
  have hdom := A.background_domain () true j0 i ⟨hray, (A.test ()).cut_le_re_of_mem_room hray⟩
  have hjet := (A.backgroundControl () true j0 i).real_jet_bound a ha u ⟨0, by simpa using hdom⟩
  have href : (A.backgroundControl () true j0 i).reference =
      fun v => ((A.test ()).path.referenceBackground v i : ℂ) := by
    funext v; exact A.background_reference () true j0 i v
  rw [href] at hjet
  exact hjet.trans (A.background_bound () true j0 i)

theorem ec_abs_deriv_background
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R Unit)
    (hm : 0 < m) (i : Fin m) {u : ℝ}
    (hu : (A.test ()).geometry.commonStart < u) :
    |deriv (fun v => (A.test ()).path.referenceBackground v i) u| ≤ A.commonBound := by
  have hjet := ec_norm_realJet_reference A hm i 1 (by omega) hu
  simp only [realJet, Function.iterate_one] at hjet
  set g := fun v => (A.test ()).path.referenceBackground v i
  have hdiff : Differentiable ℝ g :=
    ((contDiff_pi.mp (A.test ()).path.referenceBackground_smooth) i).differentiable (by simp)
  have hd := (hdiff u).hasDerivAt.ofReal_comp
  rw [hd.deriv] at hjet
  simpa [Complex.norm_real] using hjet

theorem ec_realTaylor_tail {N : ℕ} (hN : 2 ≤ N) (ref : ℝ → ℂ) (u v : ℝ) {B : ℝ}
    (hjet : ∀ h, 3 ≤ h → h ≤ N → ‖realJet h ref u‖ ≤ B) (hv : |v| ≤ 1) (hB : 0 ≤ B) :
    ‖realTaylor N ref u v - realTaylor 2 ref u v‖ ≤ (N : ℝ) * B * |v| ^ 3 := by
  let term : ℕ → ℂ := fun h =>
    (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h ref u
  have hsplit : Finset.range (N + 1) = Finset.range 3 ∪ Finset.Ico 3 (N + 1) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range 3) (Finset.Ico 3 (N + 1)) := by
    rw [Finset.disjoint_left]
    intro t ht hs
    simp only [Finset.mem_range, Finset.mem_Ico] at ht hs
    omega
  have hEq : realTaylor N ref u v - realTaylor 2 ref u v =
      ∑ h ∈ Finset.Ico 3 (N + 1), term h := by
    unfold realTaylor term
    have hthree : Finset.range (2 + 1) = Finset.range 3 := by decide
    rw [hthree, hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hEq]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ h ∈ Finset.Ico 3 (N + 1), ‖term h‖ ≤ B * |v| ^ 3 := by
    intro h hh
    have hh3 : 3 ≤ h := (Finset.mem_Ico.mp hh).1
    have hhN : h ≤ N := by
      have := (Finset.mem_Ico.mp hh).2
      omega
    have hpow : ‖(Complex.I * (v : ℂ)) ^ h‖ = |v| ^ h := by
      rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hfac : (0 : ℝ) < (h.factorial : ℝ) := by positivity
    have hone : (1 : ℝ) ≤ h.factorial := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos h)
    have hvh : |v| ^ h ≤ |v| ^ 3 :=
      pow_le_pow_of_le_one (abs_nonneg _) hv hh3
    calc ‖term h‖
        = ‖(Complex.I * (v : ℂ)) ^ h‖ / (h.factorial : ℝ) * ‖realJet h ref u‖ := by
          rw [norm_mul, norm_div, Complex.norm_natCast]
      _ ≤ |v| ^ h * B := by
          rw [hpow]
          have hdiv : |v| ^ h / (h.factorial : ℝ) ≤ |v| ^ h := by
            rw [div_le_iff₀ hfac]
            exact le_mul_of_one_le_right (pow_nonneg (abs_nonneg v) _) hone
          have hjb := hjet h hh3 hhN
          exact mul_le_mul hdiv hjb (norm_nonneg _) (pow_nonneg (abs_nonneg _) _)
      _ ≤ B * |v| ^ 3 := by
          calc |v| ^ h * B
              = B * |v| ^ h := by ring
            _ ≤ B * |v| ^ 3 := mul_le_mul_of_nonneg_left hvh hB
  calc ∑ h ∈ Finset.Ico 3 (N + 1), ‖term h‖
      ≤ ∑ h ∈ Finset.Ico 3 (N + 1), B * |v| ^ 3 := Finset.sum_le_sum hterm
    _ = ((Finset.Ico 3 (N + 1)).card : ℝ) * (B * |v| ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * B * |v| ^ 3 := by
        have hcard : (Finset.Ico 3 (N + 1)).card ≤ N := by
          have hIco : (Finset.Ico 3 (N + 1)).card = (N + 1) - 3 := by
            simpa using Nat.card_Ico (a := 3) (b := N + 1)
          omega
        have hcard' : ((Finset.Ico 3 (N + 1)).card : ℝ) ≤ N := by exact_mod_cast hcard
        calc ((Finset.Ico 3 (N + 1)).card : ℝ) * (B * |v| ^ 3)
            ≤ (N : ℝ) * (B * |v| ^ 3) :=
              mul_le_mul_of_nonneg_right hcard' (by positivity)
          _ = (N : ℝ) * B * |v| ^ 3 := by ring

theorem ec_background_near_quadratic
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R Unit)
    (hm : 0 < m) (hN : 2 ≤ R.taylorOrder) {sign : Bool} {j l : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test ()).geometry.room sign j).domain) (hv : |z.im| ≤ 1) :
    ‖((A.test ()).geometry.determination sign j).background z l -
        realTaylor 2 (fun v => ((A.test ()).path.referenceBackground v l : ℂ)) z.re z.im‖ ≤
      ((R.taylorOrder + 1 : ℕ) : ℝ) * A.commonBound * |z.im| ^ 3 := by
  let ctrl := A.backgroundControl () sign j l
  let ref := fun v => ((A.test ()).path.referenceBackground v l : ℂ)
  have href : ctrl.reference = ref := by
    funext v; exact A.background_reference () sign j l v
  have hval : ctrl.value z = ((A.test ()).geometry.determination sign j).background z l :=
    A.background_value () sign j l hz
  have hdom : z ∈ ctrl.domain := A.background_domain () sign j l ⟨hz, (A.test ()).cut_le_re_of_mem_room hz⟩
  have hzpt : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm]
    exact Complex.re_add_im z
  have hmem : (z.re : ℂ) + Complex.I * z.im ∈ ctrl.domain := by
    simpa [hzpt] using hdom
  have hcmp := ctrl.comparison 0 (by omega) z.re z.im hmem
  have hnear : ‖ctrl.value z - realTaylor R.taylorOrder ctrl.reference z.re z.im‖ ≤
      ctrl.constant * |z.im| ^ (R.taylorOrder + 1) := by
    simpa [realJet, hzpt] using hcmp
  have hpow : |z.im| ^ (R.taylorOrder + 1) ≤ |z.im| ^ 3 :=
    pow_le_pow_of_le_one (abs_nonneg _) hv (by omega)
  have hconst : ctrl.constant ≤ A.commonBound := A.background_bound () sign j l
  have hB : 0 ≤ A.commonBound := A.commonBound_positive.le
  have htail := ec_realTaylor_tail hN ref z.re z.im
    (fun h hh hle => by
      have hju := ec_norm_realJet_reference A hm l h (by omega) (by
        have hstart := hz.1
        rwa [(A.test ()).geometry.common_start] at hstart)
      exact hju)
    hv hB
  rw [href] at hnear
  have h1 : ‖((A.test ()).geometry.determination sign j).background z l -
      realTaylor R.taylorOrder ref z.re z.im‖ ≤ A.commonBound * |z.im| ^ 3 := by
    rw [← hval]
    have hconst_mul : ctrl.constant * |z.im| ^ (R.taylorOrder + 1) ≤
        A.commonBound * |z.im| ^ 3 := by
      have hstep : ctrl.constant * |z.im| ^ (R.taylorOrder + 1) ≤
          A.commonBound * |z.im| ^ (R.taylorOrder + 1) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)
      have hstep2 : A.commonBound * |z.im| ^ (R.taylorOrder + 1) ≤
          A.commonBound * |z.im| ^ 3 :=
        mul_le_mul_of_nonneg_left hpow hB
      exact hstep.trans hstep2
    exact hnear.trans hconst_mul
  have hsplit : ((A.test ()).geometry.determination sign j).background z l -
      realTaylor 2 ref z.re z.im =
      (((A.test ()).geometry.determination sign j).background z l -
        realTaylor R.taylorOrder ref z.re z.im) +
      (realTaylor R.taylorOrder ref z.re z.im - realTaylor 2 ref z.re z.im) := by
    ring
  calc ‖((A.test ()).geometry.determination sign j).background z l -
        realTaylor 2 ref z.re z.im‖
      = ‖((A.test ()).geometry.determination sign j).background z l -
          realTaylor R.taylorOrder ref z.re z.im +
          (realTaylor R.taylorOrder ref z.re z.im - realTaylor 2 ref z.re z.im)‖ := by
        rw [hsplit]
    _ ≤ ‖((A.test ()).geometry.determination sign j).background z l -
          realTaylor R.taylorOrder ref z.re z.im‖ +
        ‖realTaylor R.taylorOrder ref z.re z.im - realTaylor 2 ref z.re z.im‖ :=
        norm_add_le _ _
    _ ≤ A.commonBound * |z.im| ^ 3 + (R.taylorOrder : ℝ) * A.commonBound * |z.im| ^ 3 :=
          add_le_add h1 htail
    _ = ((R.taylorOrder + 1 : ℕ) : ℝ) * A.commonBound * |z.im| ^ 3 := by
          simp [Nat.cast_add, Nat.cast_one]
          ring

theorem ec_background_cubic
    {R R' : PacketRequest m n k b}
    (A : ControlledPacketTests F b R Unit) (A' : ControlledPacketTests F b R' Unit)
    (hm : 0 < m) (hN : 2 ≤ R.taylorOrder) (hN' : 2 ≤ R'.taylorOrder)
    (hsame : (A.test ()).path.referenceBackground = (A'.test ()).path.referenceBackground)
    {sign : Bool} {j l : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test ()).geometry.room sign j).domain)
    (hz' : z ∈ ((A'.test ()).geometry.room sign j).domain) (hv : |z.im| ≤ 1) :
    ‖((A.test ()).geometry.determination sign j).background z l -
        ((A'.test ()).geometry.determination sign j).background z l‖ ≤
      (((R.taylorOrder + 1 : ℕ) : ℝ) * A.commonBound +
        ((R'.taylorOrder + 1 : ℕ) : ℝ) * A'.commonBound) * |z.im| ^ 3 := by
  let ref := fun v => ((A.test ()).path.referenceBackground v l : ℂ)
  have href' : (fun v => ((A'.test ()).path.referenceBackground v l : ℂ)) = ref := by
    funext v; rw [← hsame]
  have h1 := ec_background_near_quadratic (l := l) A hm hN hz hv
  have h2 := ec_background_near_quadratic (l := l) A' hm hN' hz' hv
  rw [href'] at h2
  have hsplit : ((A.test ()).geometry.determination sign j).background z l -
      ((A'.test ()).geometry.determination sign j).background z l =
      (((A.test ()).geometry.determination sign j).background z l - realTaylor 2 ref z.re z.im) +
      (realTaylor 2 ref z.re z.im -
        ((A'.test ()).geometry.determination sign j).background z l) := by
    ring
  rw [norm_sub_rev] at h2
  calc ‖((A.test ()).geometry.determination sign j).background z l -
        ((A'.test ()).geometry.determination sign j).background z l‖
      = ‖((A.test ()).geometry.determination sign j).background z l - realTaylor 2 ref z.re z.im +
          (realTaylor 2 ref z.re z.im -
            ((A'.test ()).geometry.determination sign j).background z l)‖ := by
        rw [hsplit]
    _ ≤ ‖((A.test ()).geometry.determination sign j).background z l - realTaylor 2 ref z.re z.im‖ +
        ‖realTaylor 2 ref z.re z.im -
          ((A'.test ()).geometry.determination sign j).background z l‖ :=
        norm_add_le _ _
    _ ≤ (((R.taylorOrder + 1 : ℕ) : ℝ) * A.commonBound +
          ((R'.taylorOrder + 1 : ℕ) : ℝ) * A'.commonBound) * |z.im| ^ 3 := by
        nlinarith

theorem ec_rate_eq_of_dependent {i : Fin m} (hi : i ∉ Set.range F.freeNode)
    {u : ℝ} (hu : P.start < u) :
    P.rate i u = ∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) +
      deriv (fun v => P.referenceBackground v i) u := by
  have hdl : ∀ l, Differentiable ℝ (P.referenceLog l) := fun l =>
    (P.referenceLog_smooth l).differentiable (by simp)
  have hb : Differentiable ℝ (fun v => P.referenceBackground v i) :=
    ((contDiff_pi.mp P.referenceBackground_smooth) i).differentiable (by simp)
  have heq : P.referenceLog i =ᶠ[𝓝 u]
      (fun v => ∑ l, F.coefficient i l * Real.exp (P.referenceLog l v) +
        P.referenceBackground v i) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact P.dependent_agreement i v hv hi
  have hder : HasDerivAt
      (fun v => ∑ l, F.coefficient i l * Real.exp (P.referenceLog l v) +
        P.referenceBackground v i)
      (∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) +
        deriv (fun v => P.referenceBackground v i) u) u := by
    refine (HasDerivAt.fun_sum fun l _ => ?_).add (hb u).hasDerivAt
    exact ((hdl l u).hasDerivAt.exp).const_mul _
  unfold FreePath.rate
  rw [heq.deriv_eq, hder.deriv]
  rfl

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Common cubic background remainder on the actual domains

Source: 02-flags.tex:735–760; 03-separation.tex:1080–1092,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem norm_realJet_reference {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (hm : 0 < m) (l : Fin m) (a : ℕ)
    (ha : a ≤ R.taylorOrder + 1) {u : ℝ} (hu : (A.test i).geometry.commonStart < u) :
    ‖realJet a (fun v => ((A.test i).path.referenceBackground v l : ℂ)) u‖ ≤
      A.commonBound := by
  let j0 : Fin m := ⟨0, hm⟩
  have hstart : ((A.test i).geometry.room true j0).start < u := by
    rw [(A.test i).geometry.common_start]; exact hu
  have hray := (A.test i).geometry.root_ray j0 rfl true u hstart
  have hdom := A.room_subset_background_domain i true j0 l hray
  have hjet := (A.backgroundControl i true j0 l).real_jet_bound a ha u ⟨0, by simpa using hdom⟩
  have href : (A.backgroundControl i true j0 l).reference =
      fun v => ((A.test i).path.referenceBackground v l : ℂ) := by
    funext v; exact A.background_reference i true j0 l v
  rw [href] at hjet
  exact hjet.trans (A.background_bound i true j0 l)

theorem abs_deriv_background {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (hm : 0 < m) (l : Fin m) {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) :
    |deriv (fun v => (A.test i).path.referenceBackground v l) u| ≤ A.commonBound := by
  have hjet := norm_realJet_reference A i hm l 1 (by omega) hu
  simp only [realJet, Function.iterate_one] at hjet
  have hdiff : Differentiable ℝ (fun v => (A.test i).path.referenceBackground v l) :=
    ((contDiff_pi.mp (A.test i).path.referenceBackground_smooth) l).differentiable (by simp)
  have hd := (hdiff u).hasDerivAt.ofReal_comp
  rw [hd.deriv] at hjet
  simpa [Complex.norm_real] using hjet

theorem realTaylor_tail {N : ℕ} (hN : 2 ≤ N) (ref : ℝ → ℂ) (u v : ℝ) {B : ℝ}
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

theorem background_near_quadratic {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (hm : 0 < m) (hN : 2 ≤ R.taylorOrder)
    {sign : Bool} {j l : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hv : |z.im| ≤ 1) :
    ‖((A.test i).geometry.determination sign j).background z l -
        realTaylor 2 (fun v => ((A.test i).path.referenceBackground v l : ℂ)) z.re z.im‖ ≤
      ((R.taylorOrder + 1 : ℕ) : ℝ) * A.commonBound * |z.im| ^ 3 := by
  let ctrl := A.backgroundControl i sign j l
  let ref := fun v => ((A.test i).path.referenceBackground v l : ℂ)
  have href : ctrl.reference = ref := by
    funext v; exact A.background_reference i sign j l v
  have hval : ctrl.value z = ((A.test i).geometry.determination sign j).background z l :=
    A.background_value i sign j l hz
  have hdom : z ∈ ctrl.domain := A.room_subset_background_domain i sign j l hz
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
  have hconst : ctrl.constant ≤ A.commonBound := A.background_bound i sign j l
  have hB : 0 ≤ A.commonBound := A.commonBound_positive.le
  have htail := realTaylor_tail hN ref z.re z.im
    (fun h hh hle => by
      have hju := norm_realJet_reference A i hm l h (by omega) (by
        have hstart := hz.1
        rwa [(A.test i).geometry.common_start] at hstart)
      exact hju)
    hv hB
  rw [href] at hnear
  have h1 : ‖((A.test i).geometry.determination sign j).background z l -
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
  have hsplit : ((A.test i).geometry.determination sign j).background z l -
      realTaylor 2 ref z.re z.im =
      (((A.test i).geometry.determination sign j).background z l -
        realTaylor R.taylorOrder ref z.re z.im) +
      (realTaylor R.taylorOrder ref z.re z.im - realTaylor 2 ref z.re z.im) := by
    ring
  calc ‖((A.test i).geometry.determination sign j).background z l -
        realTaylor 2 ref z.re z.im‖
      = ‖((A.test i).geometry.determination sign j).background z l -
          realTaylor R.taylorOrder ref z.re z.im +
          (realTaylor R.taylorOrder ref z.re z.im - realTaylor 2 ref z.re z.im)‖ := by
        rw [hsplit]
    _ ≤ ‖((A.test i).geometry.determination sign j).background z l -
          realTaylor R.taylorOrder ref z.re z.im‖ +
        ‖realTaylor R.taylorOrder ref z.re z.im - realTaylor 2 ref z.re z.im‖ :=
        norm_add_le _ _
    _ ≤ A.commonBound * |z.im| ^ 3 + (R.taylorOrder : ℝ) * A.commonBound * |z.im| ^ 3 :=
          add_le_add h1 htail
    _ = ((R.taylorOrder + 1 : ℕ) : ℝ) * A.commonBound * |z.im| ^ 3 := by
          simp [Nat.cast_add, Nat.cast_one]
          ring

theorem background_cubic {R R' : PacketRequest m n k b} {ι ι' : Type}
    (A : ControlledPacketTests F b R ι) (i : ι)
    (A' : ControlledPacketTests F b R' ι') (i' : ι')
    (hm : 0 < m) (hN : 2 ≤ R.taylorOrder) (hN' : 2 ≤ R'.taylorOrder)
    (hsame : (A.test i).path.referenceBackground = (A'.test i').path.referenceBackground)
    {sign : Bool} {j l : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hz' : z ∈ ((A'.test i').geometry.room sign j).domain) (hv : |z.im| ≤ 1) :
    ‖((A.test i).geometry.determination sign j).background z l -
        ((A'.test i').geometry.determination sign j).background z l‖ ≤
      (((R.taylorOrder + 1 : ℕ) : ℝ) * A.commonBound +
        ((R'.taylorOrder + 1 : ℕ) : ℝ) * A'.commonBound) * |z.im| ^ 3 := by
  let ref := fun v => ((A.test i).path.referenceBackground v l : ℂ)
  have href' : (fun v => ((A'.test i').path.referenceBackground v l : ℂ)) = ref := by
    funext v; rw [← hsame]
  have h1 := background_near_quadratic (l := l) A i hm hN hz hv
  have h2 := background_near_quadratic (l := l) A' i' hm hN' hz' hv
  rw [href'] at h2
  have hsplit : ((A.test i).geometry.determination sign j).background z l -
      ((A'.test i').geometry.determination sign j).background z l =
      (((A.test i).geometry.determination sign j).background z l - realTaylor 2 ref z.re z.im) +
      (realTaylor 2 ref z.re z.im -
        ((A'.test i').geometry.determination sign j).background z l) := by
    ring
  rw [norm_sub_rev] at h2
  calc ‖((A.test i).geometry.determination sign j).background z l -
        ((A'.test i').geometry.determination sign j).background z l‖
      = ‖((A.test i).geometry.determination sign j).background z l - realTaylor 2 ref z.re z.im +
          (realTaylor 2 ref z.re z.im -
            ((A'.test i').geometry.determination sign j).background z l)‖ := by
        rw [hsplit]
    _ ≤ ‖((A.test i).geometry.determination sign j).background z l - realTaylor 2 ref z.re z.im‖ +
        ‖realTaylor 2 ref z.re z.im -
          ((A'.test i').geometry.determination sign j).background z l‖ :=
        norm_add_le _ _
    _ ≤ (((R.taylorOrder + 1 : ℕ) : ℝ) * A.commonBound +
          ((R'.taylorOrder + 1 : ℕ) : ℝ) * A'.commonBound) * |z.im| ^ 3 := by
        nlinarith

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.Pending.UniformCollarClears
import Hilbert16.Separation.Pending.UniformGoodsUnderSides
import Hilbert16.Separation.Pending.UniformLogSensitivity
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# The new collars of a successor family lie in the regions of an earlier upgrade, uniformly

Along a successor family whose band-`p` parameter is at most half the common lower bound of an
earlier child's selected collars, every member's new collar lies in the fringe of its selected
collar and above it, at every point ready for one gated threshold of the successor family.
Source: 03-separation.tex:1080–1092; 02-flags.tex:581–597,735–760.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-! ## Same paths and rate expressions

Two tests on the same packet path evaluate every rate expression identically, so threshold
readiness moves between them; heterogeneous equalities of tests move the path facts. -/

/-- Rate expressions read only the reference logarithms and the anchor. -/
private theorem rateExpression_eval_eq_of_referenceLog {P Q : FreePath F}
    (hlog : P.referenceLog = Q.referenceLog) (hanchor : P.anchor = Q.anchor) :
    ∀ (e : RateExpression m) (u : ℝ), e.eval P u = e.eval Q u := by
  intro e
  induction e with
  | constant c => intro u; rfl
  | logarithm j => intro u; simp only [RateExpression.eval]; exact congrFun (congrFun hlog j) u
  | scale j =>
      intro u
      simp only [RateExpression.eval, FreePath.scale]
      rw [congrFun hlog j]
  | speed j =>
      intro u
      simp only [RateExpression.eval, FreePath.rate]
      rw [congrFun hlog j]
  | sinceAnchor =>
      intro u
      simp only [RateExpression.eval]
      rw [hanchor]
  | add a c ha hc => intro u; simp only [RateExpression.eval, ha u, hc u]
  | mul a c ha hc => intro u; simp only [RateExpression.eval, ha u, hc u]
  | inv a ha => intro u; simp only [RateExpression.eval, ha u]
  | exp a ha => intro u; simp only [RateExpression.eval, ha u]
  | log a ha => intro u; simp only [RateExpression.eval, ha u]

namespace SamePacketPath

private theorem refl {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    SamePacketPath T T :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem symm {R R' : PacketRequest m n k b} {T : PacketTest F n b R}
    {U : PacketTest F n b R'} (h : SamePacketPath T U) : SamePacketPath U T :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

private theorem trans {R R' R'' : PacketRequest m n k b} {T : PacketTest F n b R}
    {U : PacketTest F n b R'} {V : PacketTest F n b R''}
    (h : SamePacketPath T U) (h' : SamePacketPath U V) : SamePacketPath T V :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1,
    h.2.2.2.1.trans h'.2.2.2.1, h.2.2.2.2.1.trans h'.2.2.2.2.1,
    h.2.2.2.2.2.trans h'.2.2.2.2.2⟩

end SamePacketPath

private theorem path_eq_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'} (e : R = R') (h : HEq T T') :
    T.path = T'.path := by
  cases e
  exact congrArg PacketTest.path (eq_of_heq h)

private theorem commonStart_eq_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'} (e : R = R') (h : HEq T T') :
    T.geometry.commonStart = T'.geometry.commonStart := by
  cases e
  exact congrArg (fun t => t.geometry.commonStart) (eq_of_heq h)

private theorem room_domain_eq_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'} (e : R = R') (h : HEq T T')
    (sign : Bool) (j : Fin m) :
    (T.geometry.room sign j).domain = (T'.geometry.room sign j).domain := by
  cases e
  rw [eq_of_heq h]

private theorem background_eq_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'} (e : R = R') (h : HEq T T')
    (sign : Bool) (j : Fin m) :
    (T.geometry.determination sign j).background =
      (T'.geometry.determination sign j).background := by
  cases e
  rw [eq_of_heq h]

/-- Two tests related by a request equality and a heterogeneous equality share their path. -/
private theorem samePacketPath_of_heq_left {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    (e : R₀ = R₁) (h : HEq T₀ T₁) : SamePacketPath T₀ T₁ := by
  cases e
  rw [eq_of_heq h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `SamePacketPath` is invariant under heterogeneous equalities of its two ends. -/
private theorem samePacketPath_of_heq_ends {R₀ R₁ R₂ R₃ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    {T₂ : PacketTest F n b R₂} {T₃ : PacketTest F n b R₃}
    (e₀ : R₀ = R₁) (h₀ : HEq T₀ T₁) (h : SamePacketPath T₁ T₂)
    (e₁ : R₃ = R₂) (h₁ : HEq T₃ T₂) : SamePacketPath T₀ T₃ := by
  cases e₀
  cases e₁
  rw [eq_of_heq h₀, eq_of_heq h₁]
  exact h

/-! ## The ready filter dominates large times -/

/-- A statement for all large times holds along the ready filter past each member's path start.
Source: 02-flags.tex:286–291; 03-separation.tex:91–112,1335–1374. -/
private theorem readyFilter_of_atTop {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {Q : ℝ → Prop} (hQ : ∀ᶠ u in atTop, Q u) :
    ∀ᶠ x in readyFilter A, (A.test x.1).path.start < x.2 → Q x.2 := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hm : 0 < m := by
      have h := (A.test i₀).path.smallest_last
      omega
    let last : Fin m := ⟨m - 1, by omega⟩
    have hlast : ∀ P : FreePath F, P.smallestNode = last := by
      intro P
      apply Fin.ext
      show P.smallestNode.val = m - 1
      have h := P.smallest_last
      omega
    obtain ⟨e, he_mem, he_eq⟩ := A.logarithm_comparisons last
    obtain ⟨T, hT⟩ := eventually_atTop.1 hQ
    have hgate : familyGate A (⟨[(.logarithm last, Real.exp T)]⟩ : RateThreshold m) := by
      intro e' he'
      rw [List.mem_singleton] at he'
      exact ⟨e, he_mem, by rw [he', he_eq]⟩
    refine readyFilter_mem_of _ (⟨[(.logarithm last, Real.exp T)]⟩ : RateThreshold m) hgate (clockFree_singleton trivial) ?_
    intro i u _ _ hx
    simp only [Set.mem_setOf_eq]
    intro hstart
    simp only [RateThreshold.Ready, List.mem_singleton, forall_eq] at hx
    have hc : Real.exp T ≤ (A.test i).path.referenceLog last u := hx
    have hlog : (A.test i).path.referenceLog last u = Real.exp u := by
      rw [← hlast (A.test i).path]
      exact (A.test i).path.smallest_log u hstart
    rw [hlog] at hc
    exact hT u (Real.exp_le_exp.mp hc)
  · refine Eventually.of_forall (fun x => ?_)
    exact absurd ⟨x.1⟩ hι

/-! ## Cubic background comparison of one controlled family with a second one

The band-`p` backgrounds of two controlled families on the same paths agree with the real
reference background through order two, so they differ by `O(|v|³)` with one constant. -/

private theorem norm_realJet_reference {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (hm : 0 < m) (l : Fin m) (a : ℕ)
    (ha : a ≤ R.taylorOrder + 1) {u : ℝ} (hu : (A.test i).geometry.commonStart < u) :
    ‖realJet a (fun v => ((A.test i).path.referenceBackground v l : ℂ)) u‖ ≤
      A.commonBound := by
  let j0 : Fin m := ⟨0, hm⟩
  have hstart : ((A.test i).geometry.room true j0).start < u := by
    rw [(A.test i).geometry.common_start]; exact hu
  have hray := (A.test i).geometry.root_ray j0 rfl true u hstart
  have hdom := A.background_domain i true j0 l ⟨hray, (A.test i).cut_le_re_of_mem_room hray⟩
  have hjet := (A.backgroundControl i true j0 l).real_jet_bound a ha u ⟨0, by simpa using hdom⟩
  have href : (A.backgroundControl i true j0 l).reference =
      fun v => ((A.test i).path.referenceBackground v l : ℂ) := by
    funext v; exact A.background_reference i true j0 l v
  rw [href] at hjet
  exact hjet.trans (A.background_bound i true j0 l)

private theorem abs_deriv_background {R : PacketRequest m n k b} {ι : Type}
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

private theorem realTaylor_tail {N : ℕ} (hN : 2 ≤ N) (ref : ℝ → ℂ) (u v : ℝ) {B : ℝ}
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

private theorem background_near_quadratic {R : PacketRequest m n k b} {ι : Type}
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
  have hdom : z ∈ ctrl.domain := A.background_domain i sign j l ⟨hz, (A.test i).cut_le_re_of_mem_room hz⟩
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

private theorem background_cubic {R R' : PacketRequest m n k b} {ι ι' : Type}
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

/-- The far threshold of a selected earlier-child upgrade is ready along the ready filter of a successor
family past one position after the anchor: its clock-free comparisons along the filter, its clock
comparisons (the upgrade's margin past the working anchors) below that position.
Source: 03-separation.tex:901–907,1080–1092,1396–1407; 04-calculus.tex:59–68. -/
theorem uniform_child_far_ready {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) {c : ℝ} (Uc : UniformChildUpgrade P c)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    (hexpr : ExpressionsKept P.source.family S'.family) :
    ∀ᶠ x in readyFilter S'.family, (S'.family.test x.1).path.anchor + clockValue Uc.far ≤ x.2 →
      Uc.far.Ready (S'.family.test x.1).path x.2 := by
  classical
  have hgate : familyGate S'.family Uc.far := by
    intro e he
    obtain ⟨t, ht, hte⟩ := Uc.far_gate e he
    obtain ⟨t', ht', ht'e⟩ := hexpr t ht
    exact ⟨t', ht', hte.trans ht'e⟩
  let Hfree : RateThreshold m := ⟨Uc.far.comparisons.filter (fun e => e.1.ClockFree)⟩
  have hfreeGate : familyGate S'.family Hfree := fun e he => hgate e (List.mem_filter.mp he).1
  have hfreeCF : Hfree.ClockFree := fun e he => of_decide_eq_true (List.mem_filter.mp he).2
  filter_upwards [readyFilter_ready_of_clockFree S'.family Hfree hfreeGate hfreeCF] with x hx hxc e he
  by_cases hcf : e.1.ClockFree
  · exact hx e (List.mem_filter.mpr ⟨he, decide_eq_true hcf⟩)
  · obtain ⟨t, ht, hte⟩ := Uc.far_gate e he
    rcases P.source.clock_split t ht with htf | htc
    · exact absurd (by rw [hte]; exact htf) hcf
    · have hec : e.1 = .sinceAnchor := hte.trans htc
      have hle := le_clockValue he hec
      show e.2 ≤ e.1.eval (S'.family.test x.1).path x.2
      rw [hec]
      change e.2 ≤ x.2 - (S'.family.test x.1).path.anchor
      linarith

/-- At a band, past one position after each member's anchor, all eventual estimates of the chain hold
along the ready filter. -/
private theorem placement_of_clock {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) {c : ℝ} (Uc : UniformChildUpgrade P c)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    {shift : ℝ} (hshift : 0 ≤ shift)
    (hrel : P.source.Successor shift S') (hexpr : ExpressionsKept P.source.family S'.family)
    (horder : 2 ≤ R''.taylorOrder) (heps : 2 * S'.geometry.epsilon p ≤ Uc.epsilon)
    (hm : 1 < m) :
    ∃ c : ℝ, ∀ᶠ x in readyFilter S'.family, (S'.family.test x.1).path.anchor + c ≤ x.2 →
      ∀ sign (z : ℂ), z.re = x.2 →
      z ∈ ((S'.family.test x.1).geometry.room sign p).collar →
      z ∈ ((Uc.upgrade x.1).selected.geometry.room sign p).fringe ∧
        ((Uc.upgrade x.1).selected.geometry.room sign p).good z.re +
          ((Uc.upgrade x.1).selected.geometry.room sign p).collarWidth z.re <
            signedHeight sign z := by
  classical
  let A : ControlledPacketTests F b R'' ℕ := S'.family
  -- one position after the anchor: the member starts of the successor and the clock positions of
  -- the selected upgrades' far threshold (the upgrades hold a fixed margin past their anchors)
  obtain ⟨Manch, hManch⟩ := P.anchor_offset
  have hManch0 : 0 ≤ Manch := by
    have h1 := hManch 0
    have h2 := (P.source.family.test 0).working_anchor_after_tuning
    linarith
  let ca : ℝ := Manch + shift + R''.backstep + 2
  have hca : 0 < ca := by
    have hbs := R''.backstep_nonnegative
    unfold ca
    linarith
  let c : ℝ := max ca (clockValue Uc.far)
  refine ⟨c, Filter.eventually_inf_principal.mp ?_⟩
  let Fl : Filter (ℕ × ℝ) := readyFilter A ⊓ 𝓟 {x | (A.test x.1).path.anchor + c ≤ x.2}
  change ∀ᶠ x in Fl, _
  have hFle : Fl ≤ readyFilter A := inf_le_left
  have hpos : ∀ᶠ x in Fl, (A.test x.1).path.anchor + c ≤ x.2 :=
    mem_inf_of_right (mem_principal_self _)
  have hmem : 0 < m := p.pos
  -- paths: the successor member, the source member and the contour state agree
  have hmemSrc : ∀ q, SamePacketPath (P.member q).test (P.source.family.test q) :=
    fun q => samePacketPath_of_heq_left (P.coupling.selection.request q)
      (P.coupling.selection.tests q)
  have hcontA : ∀ q, SamePacketPath (P.source.family.test q)
      ((D.pathSupply.state (Uc.upgrade q).contourHistory).family.test ()) := by
    intro q
    exact SamePacketPath.symm (SamePacketPath.trans
      (SamePacketPath.symm ((Uc.upgrade q).contour_path)) (hmemSrc q))
  have hfl : ∀ q, (A.test q).path.freeLog =
      ((D.pathSupply.state (Uc.upgrade q).contourHistory).family.test ()).path.freeLog :=
    fun q => ((hrel q).1).1.symm.trans (hcontA q).1
  have hlog : ∀ q, (A.test q).path.referenceLog =
      ((D.pathSupply.state (Uc.upgrade q).contourHistory).family.test ()).path.referenceLog :=
    fun q => ((hrel q).1).2.1.symm.trans (hcontA q).2.1
  have hbg : ∀ q, (A.test q).path.referenceBackground =
      ((D.pathSupply.state (Uc.upgrade q).contourHistory).family.test ()).path.referenceBackground :=
    fun q => ((hrel q).1).2.2.1.symm.trans (hcontA q).2.2.1
  have hpathC : ∀ q,
      ((D.pathSupply.state (Uc.upgrade q).contourHistory).family.test ()).path =
      (Uc.contour.test q).path :=
    fun q => path_eq_of_heq (Uc.contour_request q) (Uc.contour_test q)
  have hbgC : ∀ q, (A.test q).path.referenceBackground =
      (Uc.contour.test q).path.referenceBackground :=
    fun q => (hbg q).trans (congrArg FreePath.referenceBackground (hpathC q))
  -- the cubic background comparison with one constant
  let Lc : ℝ := ((R''.taylorOrder + 1 : ℕ) : ℝ) * A.commonBound +
    ((Uc.contourRequest.taylorOrder + 1 : ℕ) : ℝ) * Uc.contour.commonBound
  have hL0 : 0 ≤ Lc := by
    have h1 : (0 : ℝ) ≤ A.commonBound := A.commonBound_positive.le
    have h2 : (0 : ℝ) ≤ Uc.contour.commonBound := Uc.contour.commonBound_positive.le
    unfold Lc
    positivity
  have hdiff : ∀ q sign (j l : Fin m) z, z ∈ ((A.test q).geometry.room sign j).domain →
      z ∈ ((Uc.upgrade q).selected.geometry.room sign j).domain → |z.im| ≤ 1 →
      ‖((Uc.upgrade q).selected.geometry.determination sign j).background z l -
        ((A.test q).geometry.determination sign j).background z l‖ ≤ Lc * |z.im| ^ 3 := by
    intro q sign j l z hzA hzG hv
    have hzState : z ∈ (((D.pathSupply.state (Uc.upgrade q).contourHistory).family.test
        ()).geometry.room sign j).domain :=
      (Uc.upgrade q).selected.domains sign j hzG
    have hzC : z ∈ ((Uc.contour.test q).geometry.room sign j).domain := by
      rw [← room_domain_eq_of_heq (Uc.contour_request q) (Uc.contour_test q) sign j]
      exact hzState
    have hN' : 2 ≤ Uc.contourRequest.taylorOrder := by
      rw [← Uc.contour_request q]
      exact (Uc.upgrade q).contour_order
    have hcubic := background_cubic (l := l) A q Uc.contour q hmem horder hN' (hbgC q) hzA hzC hv
    rw [(Uc.upgrade q).selected.backgrounds sign j,
      background_eq_of_heq (Uc.contour_request q) (Uc.contour_test q) sign j, norm_sub_rev]
    exact hcubic
  have hM : ∀ q (i : Fin m) u, (A.test q).geometry.commonStart < u →
      |deriv (fun v => (A.test q).path.referenceBackground v i) u| ≤ A.commonBound :=
    fun q i u hu => abs_deriv_background A q hmem i hu
  obtain ⟨Csens, hCpos, hsens⟩ :=
    uniform_log_sensitivity A (fun q => (Uc.upgrade q).selected.geometry) hfl hlog hL0 hdiff hM
      Uc.selectedError Uc.selected_bound Uc.selected_polylog Uc.selected_error
  -- the anchor position of the successor family, below the time
  have hclock : ∀ᶠ x in Fl, (A.test x.1).path.anchor + ca ≤ x.2 :=
    hpos.mono fun x hx => le_trans (by linarith [le_max_left ca (clockValue Uc.far)]) hx
  have hsrcstart : ∀ᶠ x in Fl,
      (P.source.family.test x.1).geometry.commonStart < x.2 := by
    filter_upwards [hclock] with x hx
    apply (P.source.family.test x.1).commonStart_lt_workingAnchor.trans_le
    refine (hManch x.1).trans ?_
    rw [((hrel x.1).1).2.2.2.2.1]
    change (S'.family.test x.1).path.anchor + ca ≤ x.2 at hx
    dsimp [ca] at hx
    linarith [R''.backstep_nonnegative]
  -- far readiness of the selected upgrades, on the source paths
  have hfar : ∀ᶠ x in Fl, Uc.far.Ready (P.source.family.test x.1).path x.2 := by
    have hgate : familyGate A Uc.far := by
      intro e he
      obtain ⟨t, ht, hte⟩ := Uc.far_gate e he
      obtain ⟨t', ht', ht'e⟩ := hexpr t ht
      exact ⟨t', ht', hte.trans ht'e⟩
    have hwithin : ∀ᶠ x in Fl, Uc.far.Ready (A.test x.1).path x.2 := by
      filter_upwards [(uniform_child_far_ready P Uc S' hexpr).filter_mono hFle, hpos] with x hx hxc
      exact hx (le_trans (by linarith [le_max_right ca (clockValue Uc.far)]) hxc)
    filter_upwards [hwithin] with x hx e he
    obtain ⟨q, u⟩ := x
    have heq := rateExpression_eval_eq_of_referenceLog (P := (A.test q).path)
      (Q := (P.source.family.test q).path) ((hrel q).1).2.1.symm ((hrel q).1).2.2.2.2.1.symm
      e.1 u
    rw [← heq]
    exact hx e he
  -- starts of the member rooms and of the selected rooms
  have hAstarts : ∀ᶠ x in Fl, ∀ sign (i : Fin m),
      ((A.test x.1).geometry.room sign i).start < x.2 := by
    filter_upwards [hclock] with x hcl
    intro sign i
    rw [(A.test x.1).geometry.common_start]
    apply (S'.family.test x.1).commonStart_lt_workingAnchor.trans_le
    change (S'.family.test x.1).path.anchor + ca ≤ x.2 at hcl
    dsimp [ca] at hcl
    linarith [(hrel x.1).2.1, hManch x.1, ((hrel x.1).1).2.2.2.2.1, R''.backstep_nonnegative]
  have hselstart : ∀ᶠ x in Fl, ∀ sign (i : Fin m),
      ((Uc.upgrade x.1).selected.geometry.room sign i).start < x.2 := by
    filter_upwards [hfar, hsrcstart] with x hxf hxs sign i
    refine (Uc.upgrade x.1).selected_ready x.2 ?_ ?_ sign i
    · rw [commonStart_eq_of_heq (P.coupling.selection.request x.1) (P.coupling.selection.tests x.1)]
      exact hxs
    · exact Uc.far_ready x.1 x.2 hxf
  have hstartAll : ∀ (j : Fin m), ∀ᶠ x in Fl, ∀ sign (i : Fin m), i ≤ j →
      ((A.test x.1).geometry.room sign i).start < x.2 ∧
        ((Uc.upgrade x.1).selected.geometry.room sign i).start < x.2 := by
    intro j
    filter_upwards [hAstarts, hselstart] with x h1 h2 sign i _
    exact ⟨h1 sign i, h2 sign i⟩
  -- the common parameters
  let ε₀ : ℝ := Finset.univ.inf' ⟨p, Finset.mem_univ p⟩ (fun i => S'.controls.epsilon i)
  have hε₀pos : 0 < ε₀ :=
    (Finset.lt_inf'_iff ⟨p, Finset.mem_univ p⟩).2 (fun i _ => S'.controls.epsilon_positive i)
  have hε₀le : ∀ i : Fin m, ε₀ ≤ S'.controls.epsilon i :=
    fun i => Finset.inf'_le _ (Finset.mem_univ i)
  let εlow : ℝ := min Uc.epsilon ε₀
  have hεlow : 0 < εlow := lt_min Uc.epsilon_positive hε₀pos
  have hεA : ∀ q (i : Fin m), i ≤ p → εlow ≤ (A.test q).geometry.epsilon i := by
    intro q i _
    have h1 : εlow ≤ ε₀ := min_le_right _ _
    rw [S'.controls.epsilon_fixed q i]
    exact h1.trans (hε₀le i)
  have hεG : ∀ q (i : Fin m), i ≤ p →
      εlow ≤ ((Uc.upgrade q).selected.geometry).epsilon i := by
    intro q i hi
    have h1 : εlow ≤ Uc.epsilon := min_le_left _ _
    rcases lt_or_eq_of_le hi with hlt | heq
    · exact h1.trans (Uc.epsilon_inner q i hlt)
    · subst heq; exact h1.trans (Uc.epsilon_bound q)
  have hεGp : ∀ q, εlow ≤ ((Uc.upgrade q).selected.geometry).epsilon p := fun q => hεG q p le_rfl
  have hepsq : ∀ q, 2 * (A.test q).geometry.epsilon p ≤
      ((Uc.upgrade q).selected.geometry).epsilon p := by
    intro q
    rw [S'.controls.epsilon_fixed q p]
    exact heps.trans (Uc.epsilon_bound q)
  have hW : ∀ q, ((Uc.upgrade q).selected.geometry).sideWeight ≤
      max S'.controls.sideWeight Uc.selectedBound :=
    fun q => (Uc.selected_weight q).trans (le_max_right _ _)
  have hWA : ∀ q, (A.test q).geometry.sideWeight ≤
      max S'.controls.sideWeight Uc.selectedBound :=
    fun q => (S'.controls.side_weight_bound q).trans (le_max_left _ _)
  -- goods under sides at every band below `p`
  have hunder : ∀ᶠ x in Fl, ∀ sign (i : Fin m), i ≤ p →
      ((A.test x.1).geometry.room sign i).good x.2 <
        ((Uc.upgrade x.1).selected.geometry.room sign i).side x.2 ∧
      ((Uc.upgrade x.1).selected.geometry.room sign i).good x.2 <
        ((A.test x.1).geometry.room sign i).side x.2 := by
    have hall : ∀ (i : {i : Fin m // i ≤ p}), ∀ᶠ x in Fl, ∀ sign,
        ((A.test x.1).geometry.room sign i.1).good x.2 <
          ((Uc.upgrade x.1).selected.geometry.room sign i.1).side x.2 ∧
        ((Uc.upgrade x.1).selected.geometry.room sign i.1).good x.2 <
          ((A.test x.1).geometry.room sign i.1).side x.2 := by
      intro i
      exact uniform_goods_under_sides (A := A) (hl := hFle) (G1 := fun q => (Uc.upgrade q).selected.geometry)
        (fun q => (hlog q).symm) i.1 (e := Uc.selectedError) (K := Uc.selectedBound)
        (W := max S'.controls.sideWeight Uc.selectedBound) (εlow := εlow)
        (N := Uc.selectedPolylog) Uc.selected_bound hW hWA Uc.selected_polylog
        Uc.selected_error hεlow (fun q i' hi' => hεA q i' (hi'.trans i.2))
        (fun q i' hi' => hεG q i' (hi'.trans i.2)) (hstartAll i.1) hCpos.le (hsens.filter_mono hFle)
    filter_upwards [Filter.eventually_all.mpr hall] with x hx sign i hi
    exact hx ⟨i, hi⟩ sign
  -- the collars clear
  have hstartp : ∀ᶠ x in Fl, ∀ sign,
      ((A.test x.1).geometry.room sign p).start < x.2 ∧
        ((Uc.upgrade x.1).selected.geometry.room sign p).start < x.2 := by
    filter_upwards [hstartAll p] with x hx sign
    exact hx sign p le_rfl
  have hclear := uniform_collar_clears (A := A) (hl := hFle) (G1 := fun q => (Uc.upgrade q).selected.geometry)
    (fun q => (hlog q).symm) p (e := Uc.selectedError) (K := Uc.selectedBound)
    (W := max S'.controls.sideWeight Uc.selectedBound) (εlow := εlow)
    (N := Uc.selectedPolylog) Uc.selected_bound hW hWA Uc.selected_polylog Uc.selected_error
    hεlow hεGp hepsq hstartp hCpos.le (hsens.filter_mono hFle) hunder (fun q => hεA q p le_rfl)
  -- the final placement paragraph
  filter_upwards [hclear, hselstart] with x hxc hxs
  intro sign z hre hz
  set v : ℝ := signedHeight sign z with hv
  have habs : |v - ((A.test x.1).geometry.room sign p).good x.2| <
      ((A.test x.1).geometry.room sign p).collarWidth x.2 := by
    simpa [v, hre] using hz.2
  rcases abs_lt.mp habs with ⟨hlowv, hupv⟩
  have hstartG : ((Uc.upgrade x.1).selected.geometry.room sign p).start < x.2 := hxs sign p
  obtain ⟨hloword, -, hupord⟩ :=
    ((Uc.upgrade x.1).selected.geometry.room sign p).ordered x.2 hstartG
  have hcw := ((Uc.upgrade x.1).selected.geometry.room sign p).collar_positive x.2 hstartG
  have hsw := ((Uc.upgrade x.1).selected.geometry.room sign p).side_positive x.2 hstartG
  have habove : ((Uc.upgrade x.1).selected.geometry.room sign p).good x.2 +
      ((Uc.upgrade x.1).selected.geometry.room sign p).collarWidth x.2 < v := by
    have h := (hxc sign).1
    linarith
  have hbelow : v < ((Uc.upgrade x.1).selected.geometry.room sign p).side x.2 := by
    have h := (hxc sign).2
    linarith
  have hdomL : ((Uc.upgrade x.1).selected.geometry.room sign p).lower x.2 < v := by linarith
  have hdomU : v < ((Uc.upgrade x.1).selected.geometry.room sign p).upper x.2 := by linarith
  have hfrL : ((Uc.upgrade x.1).selected.geometry.room sign p).good x.2 -
      ((Uc.upgrade x.1).selected.geometry.room sign p).collarWidth x.2 < v := by linarith
  refine ⟨?_, ?_⟩
  · simp only [BandRoom.fringe, BandRoom.domain, Set.mem_ofPred_eq]
    rw [hre]
    exact ⟨⟨hstartG, hdomL, hdomU⟩, hfrL, hbelow.le⟩
  · rw [hre]
    simpa [hv] using habove

/-- The new collars lie in the fringe of an earlier child's selected collars and above them,
along `readyFilter`. With at least two scales the anchor clock bounds every member's starts
along the filter; the earlier children exist only below the last band, so there are always two.
Source: 03-separation.tex:1080–1092; 02-flags.tex:581–597,735–760. -/
theorem uniform_earlier_collar_placement {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) {c : ℝ} (Uc : UniformChildUpgrade P c)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    {shift : ℝ} (hshift : 0 ≤ shift)
    (hrel : P.source.Successor shift S') (hexpr : ExpressionsKept P.source.family S'.family)
    (horder : 2 ≤ R''.taylorOrder) (heps : 2 * S'.geometry.epsilon p ≤ Uc.epsilon)
    (hm : 1 < m) :
    ∃ c : ℝ, ∀ᶠ x in readyFilter S'.family, (S'.family.test x.1).path.anchor + c ≤ x.2 →
      ∀ sign (z : ℂ), z.re = x.2 →
      z ∈ ((S'.family.test x.1).geometry.room sign p).collar →
      z ∈ ((Uc.upgrade x.1).selected.geometry.room sign p).fringe ∧
        ((Uc.upgrade x.1).selected.geometry.room sign p).good z.re +
          ((Uc.upgrade x.1).selected.geometry.room sign p).collarWidth z.re <
            signedHeight sign z :=
  placement_of_clock P Uc S' hshift hrel hexpr horder heps hm

end Hilbert16.Separation

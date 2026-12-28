import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DeterminationComparison
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.TaylorJetGap
/-! # Two tests with the same real reference jets

An old test through a point of a sheet and the test of the new variables run over one free path, and their real backgrounds have the
same jets at the column. Then the backgrounds of a band of the two tests at the point agree up to a high power of the angle, and so do
the logarithms of the retained nodes. On the band proper the own scales agree up to a factor two.
Source: `02-flags.tex:352–364,389–404`; `03-separation.tex:149–172`; `04-calculus.tex:46–57,95–127,223–241,663–709`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PrefixLeadModulus
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- A high power of the angle pays the powers of the logarithm. -/
theorem exists_power_at (A : ControlledPacketTests F b R ι) {q T : ℕ} (order : m + q ≤ T) (K : ℝ) :
    ∃ L, ∀ i sign p z, z ∈ ((A.test i).geometry.room sign p).domain → Far (A.test i).path L z.re →
      K * (A.test i).path.referenceLog p z.re ^ m * |z.im| ^ (T + 1) *
        (A.test i).path.referenceLog p z.re ^ q ≤ 1 := by
  refine ⟨max 1 (|K| * (bound A ^ 2) ^ (T + 1)), fun i sign p z hz far => ?_⟩
  let x := (A.test i).path.referenceLog p z.re
  have x1 : 1 ≤ x := (le_max_left _ _).trans (far.log p)
  have x0 : 0 < x := zero_lt_one.trans_le x1
  have big : |K| * (bound A ^ 2) ^ (T + 1) ≤ x := (le_max_right _ _).trans (far.log p)
  have h1 : (|z.im| * x) ^ (T + 1) ≤ (bound A ^ 2) ^ (T + 1) :=
    pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) x0.le) (angle_log_le hz le_rfl) _
  have h2 : x ^ (m + q) * x ≤ x ^ (T + 1) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ x1 (by omega)
  have t0 : 0 ≤ |z.im| ^ (T + 1) := by positivity
  have h3 : (|K| * (x ^ (m + q) * |z.im| ^ (T + 1))) * x ≤ 1 * x := by
    calc (|K| * (x ^ (m + q) * |z.im| ^ (T + 1))) * x
        = |K| * ((x ^ (m + q) * x) * |z.im| ^ (T + 1)) := by ring
      _ ≤ |K| * (x ^ (T + 1) * |z.im| ^ (T + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 t0) (abs_nonneg _)
      _ = |K| * (|z.im| * x) ^ (T + 1) := by rw [mul_pow]; ring
      _ ≤ |K| * (bound A ^ 2) ^ (T + 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ 1 * x := by rw [one_mul]; exact big
  have h4 := le_of_mul_le_mul_right h3 x0
  refine le_trans ?_ h4
  change K * x ^ m * |z.im| ^ (T + 1) * x ^ q ≤ _
  have : K * x ^ m * |z.im| ^ (T + 1) * x ^ q = K * (x ^ (m + q) * |z.im| ^ (T + 1)) := by
    rw [pow_add]
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)

/-- The logarithms of a band of a family and of any determination over the same free logarithms, whose backgrounds agree up to a high
power of the angle, for all nodes which the band retains.
Source: `02-flags.tex:352–364`; `04-calculus.tex:141–173`. -/
theorem exists_close (A : ControlledPacketTests F b R ι) {q Ω : ℕ} (order : m + q ≤ Ω) {K₁ : ℝ} (K₁0 : 0 ≤ K₁) :
    ∃ L, ∀ i sign p z, z ∈ ((A.test i).geometry.room sign p).domain → Far (A.test i).path L z.re →
      ∀ (P' : FreePath F) (D' : BandDetermination P'), z ∈ D'.domain → (∀ a, P'.freeLog z a = (A.test i).path.freeLog z a) →
      (∀ l, ‖((A.test i).geometry.determination sign p).background z l - D'.background z l‖ ≤ K₁ * |z.im| ^ (Ω + 1)) → ∀ l, p ≤ l →
        ‖((A.test i).geometry.determination sign p).logarithm l z - D'.logarithm l z‖ *
          (A.test i).path.referenceLog p z.re ^ q ≤ 1 := by
  suffices each : ∀ l : Fin m, ∃ L, 0 ≤ L ∧ ∀ i sign p z, z ∈ ((A.test i).geometry.room sign p).domain → Far (A.test i).path L z.re →
      ∀ (P' : FreePath F) (D' : BandDetermination P'), z ∈ D'.domain → (∀ a, P'.freeLog z a = (A.test i).path.freeLog z a) →
      (∀ l, ‖((A.test i).geometry.determination sign p).background z l - D'.background z l‖ ≤ K₁ * |z.im| ^ (Ω + 1)) → p ≤ l →
        ‖((A.test i).geometry.determination sign p).logarithm l z - D'.logarithm l z‖ ≤
          L * (A.test i).path.referenceLog p z.re ^ (m - l.val) * |z.im| ^ (Ω + 1) by
    choose L L0 hL using each
    obtain ⟨T, hT⟩ := (Set.finite_range L).bddAbove
    obtain ⟨L', h'⟩ := exists_power_at A order (max T 0)
    refine ⟨max (max T 1) L', fun i sign p z hp far P' D' hj free back l hl => ?_⟩
    have x1 : 1 ≤ (A.test i).path.referenceLog p z.re := ((le_max_right T 1).trans (le_max_left _ _)).trans (far.log p)
    refine le_trans ?_ (h' i sign p z hp (far.mono (le_max_right _ _)))
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (hL l i sign p z hp (far.mono ((hT (mem_range_self l)).trans ((le_max_left _ _).trans (le_max_left _ _)))) P' D' hj free back hl).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul ((hT (mem_range_self l)).trans (le_max_left _ _)) (pow_le_pow_right₀ x1 (Nat.sub_le _ _)) (by positivity)
      (le_max_right _ _)
  intro l
  induction l using WellFoundedGT.induction with
  | ind l ih =>
  by_cases free : l ∈ Set.range F.freeNode
  · obtain ⟨a, rfl⟩ := free
    refine ⟨1, zero_le_one, fun i sign p z hp far P' D' hj same _ _ => ?_⟩
    have x1 := far.log p
    rw [((A.test i).geometry.determination sign p).free_identity z ((A.test i).geometry.domain_inside sign p hp) a,
      D'.free_identity z hj a, same a, sub_self, norm_zero]
    positivity
  · obtain ⟨s, hls, ha, hzero⟩ := F.leading l free
    have each : ∀ x : Fin m, ∃ L, 0 ≤ L ∧ (l < x → ∀ i sign p z, z ∈ ((A.test i).geometry.room sign p).domain → Far (A.test i).path L z.re →
      ∀ (P' : FreePath F) (D' : BandDetermination P'), z ∈ D'.domain → (∀ a, P'.freeLog z a = (A.test i).path.freeLog z a) →
      (∀ l, ‖((A.test i).geometry.determination sign p).background z l - D'.background z l‖ ≤ K₁ * |z.im| ^ (Ω + 1)) → p ≤ x →
        ‖((A.test i).geometry.determination sign p).logarithm x z - D'.logarithm x z‖ ≤
          L * (A.test i).path.referenceLog p z.re ^ (m - x.val) * |z.im| ^ (Ω + 1)) := fun x => by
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
    obtain ⟨L₃, h₃⟩ := exists_power_at A (q := 0) (T := Ω) (by omega) T
    let W := ∑ x, |F.coefficient l x|
    have W0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let K := 2 * (1 + bound A) / F.coefficient l s
    have K0 : 0 < K := by have := bound_pos A; dsimp only [K]; positivity
    let C := W * (3 * K * (2 * T)) + K₁
    have C0 : 0 ≤ C := by dsimp only [C]; positivity
    refine ⟨max (max (max L₁ L₂) (max L₃ T)) (max C 1), le_trans C0 ((le_max_left _ _).trans (le_max_right _ _)),
      fun i sign p z hp far P' D' hj same back hpl => ?_⟩
    have f₁ := far.mono (((le_max_left L₁ L₂).trans (le_max_left _ _)).trans (le_max_left _ _))
    have f₂ := far.mono (((le_max_right L₁ L₂).trans (le_max_left _ _)).trans (le_max_left _ _))
    have f₃ := far.mono (((le_max_left L₃ T).trans (le_max_right _ _)).trans (le_max_left _ _))
    have f₄ := far.mono (((le_max_right L₃ T).trans (le_max_right _ _)).trans (le_max_left _ _))
    have f₅ := far.mono ((le_max_right C 1).trans (le_max_right _ _))
    have cC : C ≤ max (max (max L₁ L₂) (max L₃ T)) (max C 1) := (le_max_left _ _).trans (le_max_right _ _)
    let P := (A.test i).path
    let D := (A.test i).geometry.determination sign p
    let x := P.referenceLog p z.re
    let t := |z.im| ^ (Ω + 1)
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
        have near := hL y hly i sign p z hp (f₄.mono (hT y)) P' D' hj same back (hpl.trans hly.le)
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
        D'.dependency_identity z hj l free]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have xd : 1 ≤ x ^ (m - l.val) := one_le_pow₀ x1
    calc ‖D.logarithm l z - D'.logarithm l z‖ ≤ W * (3 * K * (2 * T) * x ^ (m - l.val) * t) + K₁ * t := by
          rw [row]
          refine (norm_add_le _ _).trans (add_le_add ?_ (back l))
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ => child y).trans (le_of_eq ?_))
          rw [← Finset.sum_mul]
      _ ≤ C * x ^ (m - l.val) * t := by
          have : K₁ * t ≤ K₁ * x ^ (m - l.val) * t := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right K₁0 xd) t0
          calc _ ≤ W * (3 * K * (2 * T) * x ^ (m - l.val) * t) + K₁ * x ^ (m - l.val) * t := by linarith
            _ = _ := by dsimp only [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cC (by positivity)) t0

/-! ### Shared reference jets -/

/-- The background of a band and a lower Taylor polynomial of its reference. Source: `04-calculus.tex:46–57,141–173`. -/
theorem background_low (A : ControlledPacketTests F b R ι) {Ω : ℕ} (low : Ω ≤ R.taylorOrder) {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (unit : |z.im| ≤ 1) (l : Fin m) :
    ‖((A.test i).geometry.determination sign j).background z l -
        realTaylor Ω (fun u => ((A.test i).path.referenceBackground u l : ℂ)) z.re z.im‖ ≤
      bound A * (1 + R.taylorOrder) * |z.im| ^ (Ω + 1) := by
  let B := A.backgroundControl i sign j l
  have hdom : z ∈ B.domain := A.background_domain i sign j l ⟨hz, (A.test i).cut_le_re_of_mem_room hz⟩
  have hsplit : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    apply Complex.ext <;> simp
  have href : B.reference = fun u => ((A.test i).path.referenceBackground u l : ℂ) :=
    funext fun u => A.background_reference i sign j l u
  have size : B.constant ≤ bound A := (A.background_bound i sign j l).trans (le_max_right _ _)
  have gap := realJet_realTaylor_gap (fun u => ((A.test i).path.referenceBackground u l : ℂ)) z.re (a := 0) (Nat.zero_le _) low unit
    (bound_pos A).le fun e _ he => by
      rw [← href]
      exact (B.real_jet_bound e (he.trans (Nat.le_succ _)) z.re ⟨z.im, by rwa [hsplit]⟩).trans size
  simp only [realJet, Function.iterate_zero, id_eq, Nat.sub_zero] at gap
  have top := background_taylor A hz l
  have t0 : 0 ≤ |z.im| ^ (Ω + 1) := by positivity
  have power : |z.im| ^ (R.taylorOrder + 1) ≤ |z.im| ^ (Ω + 1) := pow_le_pow_of_le_one (abs_nonneg _) unit (by omega)
  have count : ((R.taylorOrder - Ω : ℕ) : ℝ) ≤ R.taylorOrder := by exact_mod_cast Nat.sub_le _ _
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (realTaylor R.taylorOrder (fun u => ((A.test i).path.referenceBackground u l : ℂ)) z.re z.im) _).trans ?_
  calc _ ≤ bound A * |z.im| ^ (R.taylorOrder + 1) + ((R.taylorOrder - Ω : ℕ) : ℝ) * bound A * |z.im| ^ (Ω + 1) := add_le_add top gap
    _ ≤ bound A * |z.im| ^ (Ω + 1) + R.taylorOrder * bound A * |z.im| ^ (Ω + 1) := by
        have := bound_pos A
        gcongr
    _ = _ := by ring

variable {n' : ℕ} {b' : Space n'} {R' : PacketRequest m n' k b'} {ι' : Type}

/-- Two tests over one free path have at a column the same reference logarithms and rates, and the same jets of the reference backgrounds
up to an order. Source: `04-calculus.tex:46–77,223–241,663–709`. -/
structure Shares (T : PacketTest F n b R) (T' : PacketTest F n' b' R') (Ω : ℕ) (u : ℝ) : Prop where
  free : T'.path.freeLog = T.path.freeLog
  logarithm : ∀ l, T'.path.referenceLog l u = T.path.referenceLog l u
  rate : ∀ l, T'.path.rate l u = T.path.rate l u
  jets : ∀ l e, e ≤ Ω → realJet e (fun t => (T'.path.referenceBackground t l : ℂ)) u = realJet e (fun t => (T.path.referenceBackground t l : ℂ)) u

theorem Shares.far {T : PacketTest F n b R} {T' : PacketTest F n' b' R'} {Ω : ℕ} {u L : ℝ} (h : Shares T T' Ω u) (far : Far T.path L u) :
    Far T'.path L u :=
  ⟨fun j => (far.log j).trans_eq (h.logarithm j).symm, fun j => (far.rate j).trans_eq (h.rate j).symm,
    fun i j ij => (far.gap i j ij).trans_eq (by rw [h.logarithm, h.logarithm])⟩

/-- On the band proper the own scales of two tests with shared reference jets agree up to a factor two.
Source: `02-flags.tex:352–364,389–404,581–634`; `03-separation.tex:114–147`; `04-calculus.tex:46–57,95–127`. -/
theorem exists_shared_scale (A : ControlledPacketTests F b R ι) (A' : ControlledPacketTests F b' R' ι') {Ω : ℕ} (order : m + 6 ≤ Ω)
    (low : Ω ≤ R.taylorOrder) (low' : Ω ≤ R'.taylorOrder) :
    ∃ L, ∀ i i' sign j z, z ∈ ((A.test i).geometry.room sign j).belowSide → z ∈ ((A'.test i').geometry.room sign j).domain →
      Shares (A.test i) (A'.test i') Ω z.re → Far (A.test i).path L z.re →
        (((A.test i).geometry.determination sign j).scale j z).re ≤ 2 * (((A'.test i').geometry.determination sign j).scale j z).re ∧
        (((A'.test i').geometry.determination sign j).scale j z).re ≤ 2 * (((A.test i).geometry.determination sign j).scale j z).re := by
  let K₁ := bound A * (1 + R.taylorOrder) + bound A' * (1 + R'.taylorOrder)
  have K₁0 : 0 ≤ K₁ := by
    have := bound_pos A
    have := bound_pos A'
    positivity
  obtain ⟨L₁, close⟩ := exists_close A (q := 6) order K₁0
  obtain ⟨L₂, error⟩ := exists_error A one_pos
  refine ⟨max (max L₁ L₂) (max (bound A) (12 * bound A)), fun i i' sign j z below room' shares far => ?_⟩
  have hz := BandRoom.belowSide_subset_domain _ below
  have f₁ := far.mono ((le_max_left L₁ L₂).trans (le_max_left _ _))
  have f₂ := far.mono ((le_max_right L₁ L₂).trans (le_max_left _ _))
  have f₃ := far.mono ((le_max_left (bound A) (12 * bound A)).trans (le_max_right _ _))
  have f₄ := far.mono ((le_max_right (bound A) (12 * bound A)).trans (le_max_right _ _))
  have unit : |z.im| ≤ 1 := abs_im_le_one le_rfl hz f₃
  let T := A.test i
  let D := T.geometry.determination sign j
  let D' := (A'.test i').geometry.determination sign j
  let x := T.path.referenceLog j z.re
  have c1 := one_le_bound A
  have x12 : 12 * bound A ≤ x := f₄.log j
  have x1 : 1 ≤ x := by linarith
  have x0 : 0 < x := zero_lt_one.trans_le x1
  have back (l : Fin m) : ‖D.background z l - D'.background z l‖ ≤ K₁ * |z.im| ^ (Ω + 1) := by
    have h1 := background_low A low hz unit l
    have h2 := background_low A' low' room' unit l
    have same : realTaylor Ω (fun u => ((A'.test i').path.referenceBackground u l : ℂ)) z.re =
        realTaylor Ω (fun u => ((A.test i).path.referenceBackground u l : ℂ)) z.re := by
      funext w
      unfold realTaylor
      refine Finset.sum_congr rfl fun e he => ?_
      rw [shares.jets l e (Nat.lt_succ_iff.mp (Finset.mem_range.mp he))]
    rw [same, norm_sub_rev] at h2
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    dsimp only [K₁]
    ring
  have near := close i sign j z hz f₁ _ D' ((A'.test i').geometry.domain_inside sign j room') (fun a => by rw [shares.free]) back j le_rfl
  let d := D.logarithm j z - D'.logarithm j z
  have small : ‖d‖ ≤ 1 / x ^ 6 := by
    rw [le_div_iff₀ (by positivity)]
    exact near
  have tiny : ‖d‖ ≤ 1 := small.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ x1))
  -- the size of the scale
  have real := (abs_le.mp (T.geometry.angular_real sign j j z le_rfl hz)).2
  have err := error i sign j z hz f₂
  have size : ‖D.scale j z‖ ≤ 3 * Real.exp x := by
    change ‖Complex.exp (D.logarithm j z)‖ ≤ _
    rw [Complex.norm_exp]
    calc Real.exp (D.logarithm j z).re ≤ Real.exp (1 + x) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * Real.exp x := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num)) (Real.exp_pos _).le
  have difference : ‖D.scale j z - D'.scale j z‖ ≤ 6 * Real.exp x / x ^ 6 := by
    have split : D.scale j z - D'.scale j z = -(D.scale j z * (Complex.exp (-d) - 1)) := by
      change Complex.exp (D.logarithm j z) - Complex.exp (D'.logarithm j z) = -(Complex.exp (D.logarithm j z) * (Complex.exp (-d) - 1))
      rw [mul_sub, ← Complex.exp_add, mul_one]
      have : D.logarithm j z + -d = D'.logarithm j z := by
        dsimp only [d]
        ring
      rw [this]
      ring
    have h : ‖Complex.exp (-d) - 1‖ ≤ 2 * ‖d‖ := by
      have := Complex.norm_exp_sub_one_le (x := -d) (by rwa [norm_neg])
      rwa [norm_neg] at this
    rw [split, norm_neg, norm_mul]
    calc _ ≤ 3 * Real.exp x * (2 * (1 / x ^ 6)) :=
          mul_le_mul size (h.trans (mul_le_mul_of_nonneg_left small (by norm_num))) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- the buffer below the side
  have buffer : Real.exp x / (bound A * x ^ 5) ≤ (D.scale j z).re := by
    have h := T.geometry.inward_buffer sign j z hz below.2
    have positive : 0 ≤ T.geometry.sideWeight * ∑ l ∈ Finset.univ.filter (j < ·), (D.scale l z).re :=
      mul_nonneg T.geometry.sideWeight_positive.le (Finset.sum_nonneg fun l hl =>
        (T.geometry.scale_re_positive (Finset.mem_filter.mp hl).2.le hz).le)
    have power : Real.rpow x (T.geometry.sidePower + 1) ≤ x ^ 5 := by
      have : Real.rpow x (T.geometry.sidePower + 1) ≤ Real.rpow x (5 : ℕ) :=
        Real.rpow_le_rpow_of_exponent_le x1 (by have := T.geometry.sidePower_upper; push_cast; linarith)
      exact this.trans_eq (Real.rpow_natCast x 5)
    have rp : 0 < Real.rpow x (T.geometry.sidePower + 1) := Real.rpow_pos_of_pos x0 _
    have den : T.geometry.constant * Real.rpow x (T.geometry.sidePower + 1) ≤ bound A * x ^ 5 :=
      mul_le_mul (constant_le A i) power rp.le (bound_pos A).le
    have base : Real.exp x / (bound A * x ^ 5) ≤ T.path.scale j z.re / (T.geometry.constant * Real.rpow x (T.geometry.sidePower + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos T.geometry.constant_positive rp) den
    linarith
  have half : 6 * Real.exp x / x ^ 6 ≤ (D.scale j z).re / 2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right buffer (by norm_num))
    have B0 := bound_pos A
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 6 * (bound A * x ^ 5 * 2) ≤ x ^ 6 := by
      calc 6 * (bound A * x ^ 5 * 2) = (12 * bound A) * x ^ 5 := by ring
        _ ≤ x * x ^ 5 := mul_le_mul_of_nonneg_right x12 (by positivity)
        _ = x ^ 6 := by ring
    calc 6 * Real.exp x * (bound A * x ^ 5 * 2) = Real.exp x * (6 * (bound A * x ^ 5 * 2)) := by ring
      _ ≤ Real.exp x * x ^ 6 := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  have re := abs_le.mp ((Complex.abs_re_le_norm (D.scale j z - D'.scale j z)).trans (difference.trans half))
  rw [Complex.sub_re] at re
  have own := T.geometry.scale_re_positive le_rfl hz (sign := sign) (j := j)
  change 0 < (D.scale j z).re at own
  constructor
  · change (D.scale j z).re ≤ 2 * (D'.scale j z).re
    linarith [re.2]
  · change (D'.scale j z).re ≤ 2 * (D.scale j z).re
    linarith [re.1]

#print axioms exists_close
#print axioms exists_shared_scale

end Hilbert16.CleanRoom.ScaleLoss

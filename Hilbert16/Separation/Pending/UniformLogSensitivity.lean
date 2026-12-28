import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.UniformFamilies
/-!
# One logarithm-sensitivity constant for two families of geometries on the same paths

Two determinations on the same path whose backgrounds agree to third order in the height have
logarithms differing by `O(Λ_l |v|³)`; for the members of a family and a second family of
geometries on the same paths with common controls, one constant serves every member at every
point ready for one gated threshold.
Source: 02-flags.tex:735–760; 03-separation.tex:1080–1092.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A statement for all large times holds along the ready filter past each member's path start. -/
private theorem ulog_readyFilter_of_atTop {R : PacketRequest m n k b} {ι : Type}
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

/-- The exponential is Lipschitz on a real segment whose real parts stay at most `R`. -/
private theorem ulog_norm_exp_sub_exp_le {x y : ℂ} {R : ℝ} (hx : x.re ≤ R) (hy : y.re ≤ R) :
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

private theorem ulog_rate_eq_of_dependent {P : FreePath F} {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) {u : ℝ} (hu : P.start < u) :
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

private theorem ulog_leading_derivative {P : FreePath F} (G : AngularGeometry P) {M : ℝ}
    (hM : ∀ i u, G.commonStart < u → |deriv (fun v => P.referenceBackground v i) u| ≤ M)
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) {u : ℝ}
    (hus : G.commonStart < u) (hPs : P.start < u) :
    let j₀ := Classical.choose (F.leading i hi)
    let c := F.coefficient i j₀
    let S := ∑ l, |F.coefficient i l|
    let ε := c / (2 * (S + 1))
    4 * M / c ≤ P.rate j₀ u →
    (∀ l, j₀ < l → Real.exp (P.referenceLog l u) ≤ ε * Real.exp (P.referenceLog j₀ u)) →
    ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u) ≤
      (4 * S / c) * P.rate i u := by
  intro j₀ c S ε hAu hgu
  have hm : 0 < m := by have hlt := i.isLt; omega
  let j0 : Fin m := ⟨0, hm⟩
  have hc : 0 < c := (Classical.choose_spec (F.leading i hi)).2.1
  have hzero : ∀ l, l < j₀ → F.coefficient i l = 0 :=
    (Classical.choose_spec (F.leading i hi)).2.2
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hcS : c ≤ S := by
    have := Finset.single_le_sum (f := fun l => |F.coefficient i l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j₀)
    exact ((abs_of_pos hc).symm).le.trans this
  have hε : 0 < ε := by positivity
  have hεS : S * ε ≤ c / 2 := by
    have hfrac : S / (S + 1) ≤ 1 := by
      rw [div_le_one (by linarith : (0 : ℝ) < S + 1)]
      linarith
    calc S * ε
        = S * (c / (2 * (S + 1))) := by rfl
      _ = c / 2 * (S / (S + 1)) := by field_simp
      _ ≤ c / 2 * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = c / 2 := by ring
  have hε1 : ε ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hpos : ∀ l, 1 < P.referenceLog l u ∧ 0 < P.rate l u := fun l =>
    ⟨G.reference_positive true j0 l u (by rwa [G.common_start]),
      G.rates_positive true l u (by rwa [G.common_start])⟩
  set A := Real.exp (P.referenceLog j₀ u) * P.rate j₀ u
  have hA0 : 0 < A := mul_pos (Real.exp_pos _) (hpos j₀).2
  have hAge : 4 * M / c ≤ A := by
    have : P.rate j₀ u ≤ A :=
      le_mul_of_one_le_left (hpos j₀).2.le (Real.one_le_exp (by linarith [(hpos j₀).1]))
    linarith [hAu]
  have hterm : ∀ l, l ≠ j₀ → F.coefficient i l ≠ 0 →
      Real.exp (P.referenceLog l u) * P.rate l u ≤ ε * A := by
    intro l hl hcl
    have hjl : j₀ < l := by
      rcases lt_or_gt_of_ne hl with h | h
      · exact absurd (hzero l h) hcl
      · exact h
    have hr := G.real_rate_order true j0 j₀ l u (by rwa [G.common_start]) hjl
    calc Real.exp (P.referenceLog l u) * P.rate l u
        ≤ (ε * Real.exp (P.referenceLog j₀ u)) * P.rate j₀ u :=
          mul_le_mul (hgu l hjl) hr.le (hpos l).2.le (by positivity)
      _ = ε * A := by ring
  have hupper : ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u) ≤
      S * A := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    by_cases hcl : F.coefficient i l = 0
    · simp [hcl]
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      by_cases hl : l = j₀
      · rw [hl]
      · exact (hterm l hl hcl).trans (by nlinarith)
  have hlower : c * A / 4 ≤ P.rate i u := by
    rw [ulog_rate_eq_of_dependent hi hPs]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun l => F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u))
      (Finset.mem_univ j₀)
    have hrest : -(S * (ε * A)) ≤ ∑ l ∈ Finset.univ.erase j₀,
        F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) := by
      have h1 : -(S * (ε * A)) ≤
          ∑ l ∈ Finset.univ.erase j₀, -(|F.coefficient i l| * (ε * A)) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
        apply neg_le_neg
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      refine h1.trans (Finset.sum_le_sum fun l hl => ?_)
      have hl' := Finset.ne_of_mem_erase hl
      by_cases hcl : F.coefficient i l = 0
      · simp [hcl]
      · have h2 := hterm l hl' hcl
        have h4 := neg_abs_le (F.coefficient i l)
        have hprod : |F.coefficient i l| *
            (Real.exp (P.referenceLog l u) * P.rate l u) ≤
            |F.coefficient i l| * (ε * A) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        calc -(|F.coefficient i l| * (ε * A))
            ≤ -(|F.coefficient i l| *
                (Real.exp (P.referenceLog l u) * P.rate l u)) := neg_le_neg hprod
          _ = -|F.coefficient i l| *
              (Real.exp (P.referenceLog l u) * P.rate l u) := by ring
          _ ≤ F.coefficient i l *
              (Real.exp (P.referenceLog l u) * P.rate l u) :=
            mul_le_mul_of_nonneg_right h4
              (mul_nonneg (Real.exp_pos _).le (hpos l).2.le)
    have hb := (abs_le.mp (hM i u hus)).1
    have f1 : S * (ε * A) ≤ c * A / 2 := by
      have := mul_le_mul_of_nonneg_right hεS hA0.le
      nlinarith
    have f2 : M ≤ c * A / 4 := by
      rw [div_le_iff₀ hc] at hAge; linarith
    have hsum_eq : ∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) =
        c * A + ∑ l ∈ Finset.univ.erase j₀,
          F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) := by
      rw [← hsplit]
    rw [hsum_eq]
    linarith
  calc ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u)
      ≤ S * A := hupper
    _ ≤ 4 * S / c * P.rate i u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith

private def ulog_lead_speed (F : FlagSignature m k) (M : ℝ) (i : Fin m) : List (RateExpression m × ℝ) :=
  if hi : i ∈ Set.range F.freeNode then []
  else
    let j₀ := Classical.choose (F.leading i hi)
    let c := F.coefficient i j₀
    [(RateExpression.speed j₀, 4 * M / c)]

private def ulog_lead_gaps (F : FlagSignature m k) (i : Fin m) : List (RateExpression m × ℝ) :=
  if hi : i ∈ Set.range F.freeNode then []
  else
    let j₀ := Classical.choose (F.leading i hi)
    let c := F.coefficient i j₀
    let S := ∑ l, |F.coefficient i l|
    let ε := c / (2 * (S + 1))
    (Finset.univ.filter (fun l : Fin m => j₀ < l)).toList.map
      (fun l => (RateExpression.add (.logarithm j₀) (.mul (.constant (-1)) (.logarithm l)), Real.log (1 / ε)))

private def ulog_comparisons (F : FlagSignature m k) (M : ℝ) : List (RateExpression m × ℝ) :=
  ((Finset.univ : Finset (Fin m)).toList.map (fun j => (RateExpression.speed j, (1 : ℝ)))) ++
  ((Finset.univ : Finset (Fin m)).toList.flatMap (ulog_lead_speed F M)) ++
  ((Finset.univ : Finset (Fin m)).toList.flatMap (ulog_lead_gaps F))

private def ulog_threshold (F : FlagSignature m k) (M : ℝ) : RateThreshold m :=
  ⟨ulog_comparisons F M⟩

private theorem ulog_clockFree (F : FlagSignature m k) (M : ℝ) : (ulog_threshold F M).ClockFree := by
  intro e he
  change e ∈ ulog_comparisons F M at he
  simp only [ulog_comparisons, List.mem_append] at he
  rcases he with (h1 | h2) | h3
  · rw [List.mem_map] at h1
    obtain ⟨j, -, rfl⟩ := h1
    simp [RateExpression.ClockFree]
  · rw [List.mem_flatMap] at h2
    obtain ⟨i, -, hi⟩ := h2
    unfold ulog_lead_speed at hi
    split_ifs at hi with hfree
    · contradiction
    · simp only [List.mem_singleton] at hi
      obtain rfl := hi
      simp [RateExpression.ClockFree]
  · rw [List.mem_flatMap] at h3
    obtain ⟨i, -, hi⟩ := h3
    unfold ulog_lead_gaps at hi
    split_ifs at hi with hfree
    · contradiction
    · rw [List.mem_map] at hi
      obtain ⟨l, -, rfl⟩ := hi
      simp [RateExpression.ClockFree]

private theorem ulog_familyGate {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ) (M : ℝ) :
    familyGate A (ulog_threshold F M) := by
  intro e he
  change e ∈ ulog_comparisons F M at he
  simp only [ulog_comparisons, List.mem_append] at he
  rcases he with (h1 | h2) | h3
  · rw [List.mem_map] at h1
    obtain ⟨j, -, rfl⟩ := h1
    obtain ⟨t, ht, heq⟩ := A.speed_comparisons j
    exact ⟨t, ht, heq.symm⟩
  · rw [List.mem_flatMap] at h2
    obtain ⟨i, -, hi⟩ := h2
    unfold ulog_lead_speed at hi
    split_ifs at hi with hfree
    · contradiction
    · simp only [List.mem_singleton] at hi
      obtain rfl := hi
      let j₀ := Classical.choose (F.leading i hfree)
      obtain ⟨t, ht, heq⟩ := A.speed_comparisons j₀
      exact ⟨t, ht, heq.symm⟩
  · rw [List.mem_flatMap] at h3
    obtain ⟨i, -, hi⟩ := h3
    unfold ulog_lead_gaps at hi
    split_ifs at hi with hfree
    · contradiction
    · rw [List.mem_map] at hi
      obtain ⟨l, hl, rfl⟩ := hi
      rw [Finset.mem_toList, Finset.mem_filter] at hl
      let j₀ := Classical.choose (F.leading i hfree)
      obtain ⟨t, ht, heq⟩ := A.gap_comparisons j₀ l hl.2
      exact ⟨t, ht, heq.symm⟩

private theorem ulog_ready_rate {P : FreePath F} {M : ℝ} {u : ℝ}
    (hready : (ulog_threshold F M).Ready P u) (j : Fin m) :
    1 ≤ P.rate j u := by
  have hmem : (RateExpression.speed j, (1 : ℝ)) ∈ (ulog_threshold F M).comparisons := by
    change (RateExpression.speed j, (1 : ℝ)) ∈ ulog_comparisons F M
    simp only [ulog_comparisons, List.mem_append]
    left; left
    rw [List.mem_map]
    exact ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩
  exact hready (RateExpression.speed j, 1) hmem

set_option linter.deprecated false in
private theorem ulog_ready_lead_speed {P : FreePath F} {M : ℝ} {u : ℝ}
    (hready : (ulog_threshold F M).Ready P u) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    let j₀ := Classical.choose (F.leading i hi)
    let c := F.coefficient i j₀
    4 * M / c ≤ P.rate j₀ u := by
  intro j₀ c
  have hmem : (RateExpression.speed j₀, 4 * M / c) ∈ (ulog_threshold F M).comparisons := by
    change (RateExpression.speed j₀, 4 * M / c) ∈ ulog_comparisons F M
    simp only [ulog_comparisons, List.mem_append]
    left; right
    rw [List.mem_flatMap]
    refine ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), ?_⟩
    unfold ulog_lead_speed
    rw [dif_neg hi]
    exact List.mem_singleton_self _
  exact hready (RateExpression.speed j₀, 4 * M / c) hmem

set_option linter.deprecated false in
private theorem ulog_ready_gap {P : FreePath F} {M : ℝ} {u : ℝ}
    (hready : (ulog_threshold F M).Ready P u) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    let j₀ := Classical.choose (F.leading i hi)
    let c := F.coefficient i j₀
    let S := ∑ l, |F.coefficient i l|
    let ε := c / (2 * (S + 1))
    ∀ l, j₀ < l → Real.exp (P.referenceLog l u) ≤ ε * Real.exp (P.referenceLog j₀ u) := by
  intro j₀ c S ε l hjl
  have hmem : (RateExpression.add (.logarithm j₀) (.mul (.constant (-1)) (.logarithm l)), Real.log (1 / ε)) ∈
      (ulog_threshold F M).comparisons := by
    change _ ∈ ulog_comparisons F M
    simp only [ulog_comparisons, List.mem_append]
    right
    rw [List.mem_flatMap]
    refine ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), ?_⟩
    unfold ulog_lead_gaps
    rw [dif_neg hi]
    rw [List.mem_map]
    refine ⟨l, ?_, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ l, hjl⟩
  have heval := hready _ hmem
  dsimp [RateExpression.eval] at heval
  have h1 : Real.exp (P.referenceLog l u - P.referenceLog j₀ u) ≤ ε := by
    have hε_pos : 0 < ε := by
      have hc : 0 < F.coefficient i j₀ := (Classical.choose_spec (F.leading i hi)).2.1
      have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      positivity
    calc Real.exp (P.referenceLog l u - P.referenceLog j₀ u)
        ≤ Real.exp (-Real.log (1 / ε)) := by
          refine Real.exp_le_exp.mpr ?_
          linarith [heval]
      _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  calc Real.exp (P.referenceLog l u)
      = Real.exp (P.referenceLog l u - P.referenceLog j₀ u) * Real.exp (P.referenceLog j₀ u) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ ε * Real.exp (P.referenceLog j₀ u) := by gcongr

private def ulog_Kd (F : FlagSignature m k) (i : Fin m) : ℝ :=
  if hi : i ∈ Set.range F.freeNode then 0
  else
    let j₀ := Classical.choose (F.leading i hi)
    let c := F.coefficient i j₀
    let S := ∑ l, |F.coefficient i l|
    4 * S / c

private theorem ulog_Kd_nonneg (F : FlagSignature m k) (i : Fin m) : 0 ≤ ulog_Kd F i := by
  unfold ulog_Kd
  split_ifs with h
  · rfl
  · have hc : 0 < F.coefficient _ _ := (Classical.choose_spec (F.leading _ h)).2.1
    have hS : 0 ≤ ∑ l, |F.coefficient i l| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    positivity

private def ulog_K (F : FlagSignature m k) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if hn : n + 1 ≤ m then
      if ⟨m - (n + 1), by omega⟩ ∈ Set.range F.freeNode then
        ulog_K F n
      else
        ulog_K F n + 1 + Real.exp 1 * ulog_K F n * ulog_Kd F ⟨m - (n + 1), by omega⟩
    else
      ulog_K F n

private theorem ulog_K_nonneg (F : FlagSignature m k) (n : ℕ) : 0 ≤ ulog_K F n := by
  induction n with
  | zero => simp [ulog_K]
  | succ n ih =>
    unfold ulog_K
    split_ifs with hn hfree
    · exact ih
    · have := ulog_Kd_nonneg F ⟨m - (n + 1), by omega⟩
      positivity
    · exact ih

private theorem ulog_K_mono (F : FlagSignature m k) (n : ℕ) :
    ulog_K F n ≤ ulog_K F (n + 1) := by
  change ulog_K F n ≤ if hn : n + 1 ≤ m then
      if ⟨m - (n + 1), by omega⟩ ∈ Set.range F.freeNode then
        ulog_K F n
      else
        ulog_K F n + 1 + Real.exp 1 * ulog_K F n * ulog_Kd F ⟨m - (n + 1), by omega⟩
    else
      ulog_K F n
  split_ifs with hn hfree
  · rfl
  · have hK := ulog_K_nonneg F n
    have hKd := ulog_Kd_nonneg F ⟨m - (n + 1), by omega⟩
    have : (0 : ℝ) ≤ 1 + Real.exp 1 * ulog_K F n * ulog_Kd F ⟨m - (n + 1), by omega⟩ := by
      positivity
    linarith
  · rfl

set_option linter.deprecated false in
private theorem ulog_induction {P1 : ℕ → FreePath F} (G1 : ∀ q, AngularGeometry (P1 q))
    {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    (hfreeLog : ∀ q, (A.test q).path.freeLog = (P1 q).freeLog)
    (hlog : ∀ q, (A.test q).path.referenceLog = (P1 q).referenceLog)
    {L : ℝ} (hL : 0 ≤ L)
    (hdifference : ∀ q sign (j l : Fin m) z, z ∈ ((A.test q).geometry.room sign j).domain →
      z ∈ ((G1 q).room sign j).domain → |z.im| ≤ 1 →
      ‖((G1 q).determination sign j).background z l -
        ((A.test q).geometry.determination sign j).background z l‖ ≤ L * |z.im| ^ 3)
    {M : ℝ} (hM : ∀ q (i : Fin m) u, (A.test q).geometry.commonStart < u →
      |deriv (fun v => (A.test q).path.referenceBackground v i) u| ≤ M)
    (q : ℕ) (u : ℝ)
    (herr0 : (A.test q).geometry.error.value u ≤ 1)
    (herr1 : (G1 q).error.value u ≤ 1)
    (hready : (ulog_threshold F M).Ready (A.test q).path u)
    (step : ℕ) (i : Fin m) (hi : m ≤ i.val + step)
    (sign : Bool) (j : Fin m) (z : ℂ) (hji : j ≤ i)
    (hz0 : z ∈ ((A.test q).geometry.room sign j).domain)
    (hz1 : z ∈ ((G1 q).room sign j).domain)
    (hv : |z.im| ≤ 1) (hzu : z.re = u) :
    ‖((G1 q).determination sign j).logarithm i z -
        ((A.test q).geometry.determination sign j).logarithm i z‖ ≤
      ulog_K F step * (A.test q).path.rate i z.re * (L * |z.im| ^ 3) := by
  induction step generalizing i sign j z with
  | zero =>
    have := i.isLt
    omega
  | succ step ih =>
    have hus : (A.test q).geometry.commonStart < z.re := by
      have h0 : ((A.test q).geometry.room sign j).start < z.re := hz0.1
      rwa [(A.test q).geometry.common_start] at h0
    have hPs : (A.test q).path.start < z.re := (A.test q).geometry.path_start.trans_lt hus
    have hstart_i : ((A.test q).geometry.room sign i).start < z.re := by
      have : ((A.test q).geometry.room sign i).start = (A.test q).geometry.commonStart :=
        (A.test q).geometry.common_start sign i
      rwa [this]
    have hrate_pos : 0 ≤ (A.test q).path.rate i z.re :=
      ((A.test q).geometry.rates_positive sign i z.re hstart_i).le
    have hW : 0 ≤ L * |z.im| ^ 3 := by positivity
    by_cases hn : step + 1 ≤ m
    · set i₀ : Fin m := ⟨m - (step + 1), by omega⟩
      have hnode : ∀ i' : Fin m, m ≤ i'.val + (step + 1) → ¬ m ≤ i'.val + step → i' = i₀ :=
        fun i' h1 h2 => Fin.ext (by simp only [i₀]; omega)
      by_cases hin : m ≤ i.val + step
      · have hprev := ih i hin sign j z hji hz0 hz1 hv hzu
        have hgrow : ulog_K F step ≤ ulog_K F (step + 1) := ulog_K_mono F step
        calc ‖((G1 q).determination sign j).logarithm i z -
              ((A.test q).geometry.determination sign j).logarithm i z‖
            ≤ ulog_K F step * (A.test q).path.rate i z.re * (L * |z.im| ^ 3) := hprev
          _ ≤ ulog_K F (step + 1) * (A.test q).path.rate i z.re * (L * |z.im| ^ 3) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hgrow hrate_pos) hW
      · have hi_eq : i = i₀ := hnode i hi hin
        rw [hi_eq] at hji ⊢
        by_cases hfree : i₀ ∈ Set.range F.freeNode
        · obtain ⟨free_idx, hl⟩ := hfree
          have hzD0 := (A.test q).geometry.domain_inside sign j hz0
          have hzD1 := (G1 q).domain_inside sign j hz1
          rw [← hl, ((G1 q).determination sign j).free_identity z hzD1 free_idx,
            ((A.test q).geometry.determination sign j).free_identity z hzD0 free_idx]
          simp only [hfreeLog q, sub_self, norm_zero]
          rw [hl]
          have hK := ulog_K_nonneg F (step + 1)
          have hstart_i₀ : ((A.test q).geometry.room sign i₀).start < z.re := by
            have : ((A.test q).geometry.room sign i₀).start = (A.test q).geometry.commonStart :=
              (A.test q).geometry.common_start sign i₀
            rwa [this]
          have hrate_i₀ : 0 ≤ (A.test q).path.rate i₀ z.re :=
            ((A.test q).geometry.rates_positive sign i₀ z.re hstart_i₀).le
          exact mul_nonneg (mul_nonneg hK hrate_i₀) hW
        · set D1 := (G1 q).determination sign j
          set D0 := (A.test q).geometry.determination sign j
          have hzD0 := (A.test q).geometry.domain_inside sign j hz0
          have hzD1 := (G1 q).domain_inside sign j hz1
          set W := L * |z.im| ^ 3
          have hterm : ∀ l, ‖(F.coefficient i₀ l : ℂ) *
              (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))‖ ≤
                |F.coefficient i₀ l| * (Real.exp 1 * Real.exp ((A.test q).path.referenceLog l z.re)) *
                  (ulog_K F step * (A.test q).path.rate l z.re * W) := by
            intro l
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            by_cases hcl : F.coefficient i₀ l = 0
            · simp [hcl]
            · rw [mul_assoc]
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              have hil : i₀ < l := by
                by_contra hle
                exact hcl (F.triangular i₀ l (not_lt.mp hle))
              have hjl : j ≤ l := hji.trans hil.le
              have hl : m ≤ l.val + step := by
                have : i₀.val < l.val := hil
                simp only [i₀] at this
                omega
              have hih := ih l hl sign j z hjl hz0 hz1 hv hzu
              have hR1 : (D1.logarithm l z).re ≤ (A.test q).path.referenceLog l z.re + 1 := by
                have hreal := (G1 q).angular_real sign j l z hjl hz1
                rw [← hlog q] at hreal
                have := (abs_le.mp hreal).2
                have herr1' : (G1 q).error.value z.re ≤ 1 := by rwa [hzu]
                linarith
              have hR0 : (D0.logarithm l z).re ≤ (A.test q).path.referenceLog l z.re + 1 := by
                have hreal := (A.test q).geometry.angular_real sign j l z hjl hz0
                have := (abs_le.mp hreal).2
                have herr0' : (A.test q).geometry.error.value z.re ≤ 1 := by rwa [hzu]
                linarith
              calc ‖Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z)‖
                  ≤ Real.exp ((A.test q).path.referenceLog l z.re + 1) *
                      ‖D1.logarithm l z - D0.logarithm l z‖ :=
                    ulog_norm_exp_sub_exp_le hR1 hR0
                _ ≤ Real.exp ((A.test q).path.referenceLog l z.re + 1) * (ulog_K F step * (A.test q).path.rate l z.re * W) := by
                    gcongr
                _ = Real.exp 1 * Real.exp ((A.test q).path.referenceLog l z.re) *
                      (ulog_K F step * (A.test q).path.rate l z.re * W) := by
                    rw [Real.exp_add]
                    ring
          have hsum : ‖∑ l, (F.coefficient i₀ l : ℂ) *
              (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))‖ ≤
              ∑ l, |F.coefficient i₀ l| * (Real.exp 1 * Real.exp ((A.test q).path.referenceLog l z.re)) *
                (ulog_K F step * (A.test q).path.rate l z.re * W) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hterm l)
          have hsum_eq : ∑ l, |F.coefficient i₀ l| *
              (Real.exp 1 * Real.exp ((A.test q).path.referenceLog l z.re)) * (ulog_K F step * (A.test q).path.rate l z.re * W) =
                Real.exp 1 * ulog_K F step * W * ∑ l, |F.coefficient i₀ l| *
                  (Real.exp ((A.test q).path.referenceLog l z.re) * (A.test q).path.rate l z.re) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
          have hus_u : (A.test q).geometry.commonStart < u := by rwa [hzu] at hus
          have hPs_u : (A.test q).path.start < u := by rwa [hzu] at hPs
          have hready_speed := ulog_ready_lead_speed hready hfree
          have hready_gap := ulog_ready_gap hready hfree
          have hlead_u := ulog_leading_derivative (A.test q).geometry (hM q) hfree hus_u hPs_u hready_speed hready_gap
          have hlead : ∑ l, |F.coefficient i₀ l| * (Real.exp ((A.test q).path.referenceLog l z.re) * (A.test q).path.rate l z.re) ≤
              ulog_Kd F i₀ * (A.test q).path.rate i₀ z.re := by
            rw [hzu]
            have hKd_eq : ulog_Kd F i₀ = 4 * (∑ l, |F.coefficient i₀ l|) / (F.coefficient i₀ (Classical.choose (F.leading i₀ hfree))) := by
              unfold ulog_Kd
              rw [dif_neg hfree]
            rwa [hKd_eq]
          have hdiff : D1.logarithm i₀ z - D0.logarithm i₀ z =
              (∑ l, (F.coefficient i₀ l : ℂ) *
                (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))) +
              (D1.background z i₀ - D0.background z i₀) := by
            rw [D1.dependency_identity z hzD1 i₀ hfree, D0.dependency_identity z hzD0 i₀ hfree]
            simp only [mul_sub, Finset.sum_sub_distrib]
            ring
          have hbg := hdifference q sign j i₀ z hz0 hz1 hv
          have hrate1 : 1 ≤ (A.test q).path.rate i₀ z.re := by
            have := ulog_ready_rate hready i₀
            rwa [hzu]
          rw [hdiff]
          have hK_step : ulog_K F (step + 1) = ulog_K F step + 1 + Real.exp 1 * ulog_K F step * ulog_Kd F i₀ := by
            change (if hn : step + 1 ≤ m then
                if ⟨m - (step + 1), by omega⟩ ∈ Set.range F.freeNode then
                  ulog_K F step
                else
                  ulog_K F step + 1 + Real.exp 1 * ulog_K F step * ulog_Kd F ⟨m - (step + 1), by omega⟩
              else
                ulog_K F step) = _
            rw [dif_pos hn, if_neg hfree]
          rw [hK_step]
          calc ‖(∑ l, (F.coefficient i₀ l : ℂ) *
                (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))) +
                (D1.background z i₀ - D0.background z i₀)‖
              ≤ ‖∑ l, (F.coefficient i₀ l : ℂ) *
                  (Complex.exp (D1.logarithm l z) - Complex.exp (D0.logarithm l z))‖ +
                ‖D1.background z i₀ - D0.background z i₀‖ := norm_add_le _ _
            _ ≤ Real.exp 1 * ulog_K F step * W * (ulog_Kd F i₀ * (A.test q).path.rate i₀ z.re) + W := by
                refine add_le_add (hsum.trans ?_) hbg
                rw [hsum_eq]
                have : 0 ≤ Real.exp 1 * ulog_K F step * W := by
                  have := ulog_K_nonneg F step
                  positivity
                exact mul_le_mul_of_nonneg_left hlead this
            _ ≤ (ulog_K F step + 1 + Real.exp 1 * ulog_K F step * ulog_Kd F i₀) * (A.test q).path.rate i₀ z.re * W := by
                have h1 : Real.exp 1 * ulog_K F step * W * (ulog_Kd F i₀ * (A.test q).path.rate i₀ z.re) =
                    (Real.exp 1 * ulog_K F step * ulog_Kd F i₀) * ((A.test q).path.rate i₀ z.re * W) := by ring
                have h2 : W ≤ (A.test q).path.rate i₀ z.re * W := by
                  simpa using mul_le_mul_of_nonneg_right hrate1 hW
                have h3 : Real.exp 1 * ulog_K F step * W * (ulog_Kd F i₀ * (A.test q).path.rate i₀ z.re) + W ≤
                    (Real.exp 1 * ulog_K F step * ulog_Kd F i₀ + 1) * ((A.test q).path.rate i₀ z.re * W) := by
                  rw [h1]
                  calc (Real.exp 1 * ulog_K F step * ulog_Kd F i₀) * ((A.test q).path.rate i₀ z.re * W) + W
                      ≤ (Real.exp 1 * ulog_K F step * ulog_Kd F i₀) * ((A.test q).path.rate i₀ z.re * W) +
                          (A.test q).path.rate i₀ z.re * W := by linarith
                    _ = (Real.exp 1 * ulog_K F step * ulog_Kd F i₀ + 1) * ((A.test q).path.rate i₀ z.re * W) := by ring
                have h4 : (Real.exp 1 * ulog_K F step * ulog_Kd F i₀ + 1) * ((A.test q).path.rate i₀ z.re * W) ≤
                    (ulog_K F step + 1 + Real.exp 1 * ulog_K F step * ulog_Kd F i₀) * (A.test q).path.rate i₀ z.re * W := by
                  have hcoeff : Real.exp 1 * ulog_K F step * ulog_Kd F i₀ + 1 ≤
                      ulog_K F step + 1 + Real.exp 1 * ulog_K F step * ulog_Kd F i₀ := by
                    have := ulog_K_nonneg F step
                    linarith
                  calc (Real.exp 1 * ulog_K F step * ulog_Kd F i₀ + 1) * ((A.test q).path.rate i₀ z.re * W)
                      ≤ (ulog_K F step + 1 + Real.exp 1 * ulog_K F step * ulog_Kd F i₀) * ((A.test q).path.rate i₀ z.re * W) :=
                        mul_le_mul_of_nonneg_right hcoeff
                          (mul_nonneg (zero_le_one.trans hrate1) hW)
                    _ = (ulog_K F step + 1 + Real.exp 1 * ulog_K F step * ulog_Kd F i₀) * (A.test q).path.rate i₀ z.re * W := by ring
                exact h3.trans h4
    · have hin : m ≤ i.val + step := by omega
      have hprev := ih i hin sign j z hji hz0 hz1 hv hzu
      have hgrow : ulog_K F step ≤ ulog_K F (step + 1) := ulog_K_mono F step
      calc ‖((G1 q).determination sign j).logarithm i z -
            ((A.test q).geometry.determination sign j).logarithm i z‖
          ≤ ulog_K F step * (A.test q).path.rate i z.re * (L * |z.im| ^ 3) := hprev
        _ ≤ ulog_K F (step + 1) * (A.test q).path.rate i z.re * (L * |z.im| ^ 3) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hgrow hrate_pos) hW







/-- One logarithm-sensitivity constant for the members of a family and a second family of
geometries on the same paths, along `readyFilter`.
Source: 02-flags.tex:735–760; 03-separation.tex:1080–1092. -/
theorem uniform_log_sensitivity {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ℕ)
    {P1 : ℕ → FreePath F} (G1 : ∀ q, AngularGeometry (P1 q))
    (hfreeLog : ∀ q, (A.test q).path.freeLog = (P1 q).freeLog)
    (hlog : ∀ q, (A.test q).path.referenceLog = (P1 q).referenceLog)
    {L : ℝ} (hL : 0 ≤ L)
    (hdifference : ∀ q sign (j l : Fin m) z, z ∈ ((A.test q).geometry.room sign j).domain →
      z ∈ ((G1 q).room sign j).domain → |z.im| ≤ 1 →
      ‖((G1 q).determination sign j).background z l -
        ((A.test q).geometry.determination sign j).background z l‖ ≤ L * |z.im| ^ 3)
    {M : ℝ} (hM : ∀ q (i : Fin m) u, (A.test q).geometry.commonStart < u →
      |deriv (fun v => (A.test q).path.referenceBackground v i) u| ≤ M)
    {K : ℝ} {N : ℕ} (e : VanishingModulus) (hK : ∀ q, (G1 q).constant ≤ K)
    (hN : ∀ q, (G1 q).polylogPower ≤ N) (he : ∀ q u, (G1 q).commonStart < u → (G1 q).error.value u ≤ e.value u) :
    ∃ Csens : ℝ, 0 < Csens ∧ ∀ᶠ x in readyFilter A, ∀ sign (j l : Fin m) z, j ≤ l →
      z ∈ ((A.test x.1).geometry.room sign j).domain → z ∈ ((G1 x.1).room sign j).domain →
      |z.im| ≤ 1 → z.re = x.2 →
      ‖((G1 x.1).determination sign j).logarithm l z -
          ((A.test x.1).geometry.determination sign j).logarithm l z‖ ≤
        Csens * (A.test x.1).path.rate l x.2 * |z.im| ^ 3 := by
  have _ := hK
  have _ := hN
  set Csens := ulog_K F m * L + 1
  have hCsens : 0 < Csens := by
    have hK_nonneg := ulog_K_nonneg F m
    have : 0 ≤ ulog_K F m * L := mul_nonneg hK_nonneg hL
    linarith
  refine ⟨Csens, hCsens, ?_⟩
  have herr_ev : ∀ᶠ u in atTop, A.geometry_error.value u ≤ 1 ∧ e.value u ≤ 1 := by
    filter_upwards [A.geometry_error.tends_zero.eventually (Iio_mem_nhds one_pos),
      e.tends_zero.eventually (Iio_mem_nhds one_pos)] with u h0 h1
    exact ⟨h0.le, h1.le⟩
  have herr_filter := ulog_readyFilter_of_atTop A herr_ev
  have hgate := ulog_familyGate A M
  have hready_filter : ∀ᶠ x in readyFilter A, (ulog_threshold F M).Ready (A.test x.1).path x.2 := by
    exact readyFilter_ready_of_clockFree _ (ulog_threshold F M) hgate (ulog_clockFree F M)
  filter_upwards [herr_filter, hready_filter] with x herr_top hready
  intro sign j l z hjl hz0 hz1 hv hzu
  have hstart : (A.test x.1).geometry.commonStart < z.re := by
    have h0 : ((A.test x.1).geometry.room sign j).start < z.re := hz0.1
    rwa [(A.test x.1).geometry.common_start] at h0
  have hPstart : (A.test x.1).path.start < x.2 := by
    have : (A.test x.1).path.start < z.re :=
      (A.test x.1).geometry.path_start.trans_lt hstart
    rwa [hzu] at this
  have herr_top_u := herr_top hPstart
  have herr0 : (A.test x.1).geometry.error.value x.2 ≤ 1 :=
    (A.geometry_error_bound x.1 x.2 ((A.test x.1).cut_lt_of_commonStart_lt
      (hzu ▸ hstart)).le).trans herr_top_u.1
  have herr1 : (G1 x.1).error.value x.2 ≤ 1 :=
    (he x.1 x.2 (by rw [← hzu, ← (G1 x.1).common_start sign j]; exact hz1.1)).trans herr_top_u.2
  have hl_le : m ≤ l.val + m := by omega
  have hbound := ulog_induction G1 A hfreeLog hlog hL hdifference hM x.1 x.2 herr0 herr1 hready m l hl_le sign j z hjl hz0 hz1 hv hzu
  have hrate : 0 ≤ (A.test x.1).path.rate l z.re := by
    have : 1 ≤ (A.test x.1).path.rate l x.2 := ulog_ready_rate hready l
    rw [hzu]
    linarith
  have hW : 0 ≤ L * |z.im| ^ 3 := by positivity
  calc ‖((G1 x.1).determination sign j).logarithm l z -
          ((A.test x.1).geometry.determination sign j).logarithm l z‖
      ≤ ulog_K F m * (A.test x.1).path.rate l z.re * (L * |z.im| ^ 3) := hbound
    _ = (ulog_K F m * L) * (A.test x.1).path.rate l z.re * |z.im| ^ 3 := by ring
    _ ≤ Csens * (A.test x.1).path.rate l x.2 * |z.im| ^ 3 := by
        rw [hzu]
        have hgrow : ulog_K F m * L ≤ Csens := by
          dsimp [Csens]
          linarith
        have : 0 ≤ (A.test x.1).path.rate l x.2 * |z.im| ^ 3 := mul_nonneg (by rw [← hzu]; exact hrate) (by positivity)
        calc (ulog_K F m * L) * (A.test x.1).path.rate l x.2 * |z.im| ^ 3
            = (ulog_K F m * L) * ((A.test x.1).path.rate l x.2 * |z.im| ^ 3) := by ring
          _ ≤ Csens * ((A.test x.1).path.rate l x.2 * |z.im| ^ 3) :=
              mul_le_mul_of_nonneg_right hgrow this
          _ = Csens * (A.test x.1).path.rate l x.2 * |z.im| ^ 3 := by ring


end Hilbert16.Separation

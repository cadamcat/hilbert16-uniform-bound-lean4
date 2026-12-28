import Hilbert16.Preparation.GermLocalRing
import Hilbert16.Preparation.GermMaximalIdeal
import Hilbert16.Preparation.GermMonomialDivision
import Hilbert16.Preparation.GermMonomialUniqueness
import Hilbert16.Preparation.GermNoetherian
import Hilbert16.Preparation.Germs
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.AnalyticDefs
/-!
# The finiteness theorem with unit multipliers

Near a point, an analytic function of `(x, t)` is a finite combination of
analytic coefficient functions of `x`, powers of `t − t₀`, and analytic units.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set Filter
open scoped Topology BigOperators

noncomputable def stepDivision {N : ℕ} (q : AnalyticGerm (N + 1)) :
    { p : AnalyticGerm (N + 1) × AnalyticGerm N //
      q = coordinateGerm (Fin.last N) * p.1 + analyticGermExtendLast N p.2 } := by
  classical
  have h := analyticGerm_monomialDivision N 1 q
  let q' := Classical.choose h
  have hq' := Classical.choose_spec h
  let c := Classical.choose hq'
  have hc := Classical.choose_spec hq'
  have hsum : (∑ j : Fin 1, analyticGermExtendLast N (c j) * coordinateGerm (Fin.last N) ^ (j : ℕ)) =
      analyticGermExtendLast N (c 0) := by
    rw [Fin.sum_univ_one]
    show analyticGermExtendLast N (c 0) * coordinateGerm (Fin.last N) ^ ((0 : Fin 1) : ℕ) = _
    rw [Fin.val_zero, pow_zero, mul_one]
  refine ⟨(q', c 0), ?_⟩
  dsimp
  rw [hc]
  have hpow : coordinateGerm (Fin.last N) ^ 1 * q' = coordinateGerm (Fin.last N) * q' :=
    congrArg (fun x => x * q') (pow_one _)
  exact congrArg₂ (· + ·) hpow hsum

noncomputable def quotSeq {N : ℕ} (a : AnalyticGerm (N + 1)) : ℕ → AnalyticGerm (N + 1)
  | 0 => a
  | k + 1 => (stepDivision (quotSeq a k)).1.1

noncomputable def coeffSeq {N : ℕ} (a : AnalyticGerm (N + 1)) (k : ℕ) : AnalyticGerm N :=
  (stepDivision (quotSeq a k)).1.2

theorem quotSeq_succ {N : ℕ} (a : AnalyticGerm (N + 1)) (k : ℕ) :
    quotSeq a k = coordinateGerm (Fin.last N) * quotSeq a (k + 1) +
      analyticGermExtendLast N (coeffSeq a k) :=
  (stepDivision (quotSeq a k)).2

theorem division_identity {N : ℕ} (a : AnalyticGerm (N + 1)) (k : ℕ) :
    a = coordinateGerm (Fin.last N) ^ k * quotSeq a k +
      ∑ j ∈ Finset.range k, analyticGermExtendLast N (coeffSeq a j) *
        coordinateGerm (Fin.last N) ^ j := by
  induction k with
  | zero =>
    simp [quotSeq]
  | succ k ih =>
    conv_lhs => rw [ih]
    rw [quotSeq_succ a k]
    rw [mul_add, ← mul_assoc, ← pow_succ, Finset.sum_range_succ]
    have hcomm : coordinateGerm (Fin.last N) ^ k * analyticGermExtendLast N (coeffSeq a k) =
        analyticGermExtendLast N (coeffSeq a k) * coordinateGerm (Fin.last N) ^ k := mul_comm _ _
    rw [hcomm]
    abel

theorem exists_degree_span {N : ℕ} (a : AnalyticGerm (N + 1)) :
    ∃ (d : ℕ), ∀ j, coeffSeq a j ∈ Ideal.span (coeffSeq a '' (Finset.range (d + 1) : Set ℕ)) := by
  classical
  let : IsNoetherianRing (AnalyticGerm N) := analyticGerm_isNoetherian N
  have hfg : (Submodule.span (AnalyticGerm N) (range (coeffSeq a))).FG :=
    Ideal.fg_of_isNoetherianRing (Ideal.span (range (coeffSeq a)))
  rw [Submodule.fg_span_iff_fg_span_finset_subset] at hfg
  obtain ⟨s, hs, hspan⟩ := hfg
  have h_ex : ∀ x ∈ s, ∃ j : ℕ, coeffSeq a j = x := by
    intro x hx
    have := hs hx
    rwa [mem_range] at this
  let idx : AnalyticGerm N → ℕ := fun x =>
    if hx : x ∈ s then (h_ex x hx).choose else 0
  have hidx : ∀ x ∈ s, coeffSeq a (idx x) = x := fun x hx => by
    dsimp [idx]
    split_ifs
    exact (h_ex x hx).choose_spec
  let d := s.sup idx
  refine ⟨d, ?_⟩
  intro j
  have hsub : (s : Set (AnalyticGerm N)) ⊆ coeffSeq a '' (Finset.range (d + 1) : Set ℕ) := by
    intro x hx
    refine ⟨idx x, ?_, hidx x hx⟩
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup hx)
  have hj : coeffSeq a j ∈ Submodule.span (AnalyticGerm N) (range (coeffSeq a)) :=
    Submodule.subset_span (mem_range_self j)
  rw [hspan] at hj
  exact Submodule.span_mono hsub hj

noncomputable def extendedIdeal {N : ℕ} (a : AnalyticGerm (N + 1)) (d : ℕ) :
    Ideal (AnalyticGerm (N + 1)) :=
  Ideal.span ((analyticGermExtendLast N) '' (coeffSeq a '' (Finset.range (d + 1) : Set ℕ)))

theorem mem_extendedIdeal {N : ℕ} (a : AnalyticGerm (N + 1)) (d : ℕ)
    (hd : ∀ j, coeffSeq a j ∈ Ideal.span (coeffSeq a '' (Finset.range (d + 1) : Set ℕ))) :
    a ∈ extendedIdeal a d := by
  classical
  let J := extendedIdeal a d
  change a ∈ J
  by_cases hJ : J = ⊤
  · rw [hJ]
    exact Submodule.mem_top
  let Q := (AnalyticGerm (N + 1)) ⧸ J
  have h1 : (1 : AnalyticGerm (N + 1)) ∉ J := fun h1 =>
    hJ (Ideal.eq_top_of_isUnit_mem J h1 isUnit_one)
  have : Nontrivial Q := ⟨⟨Ideal.Quotient.mk J 1, Ideal.Quotient.mk J 0, fun he =>
    h1 (Ideal.Quotient.eq_zero_iff_mem.mp he)⟩⟩
  have : IsLocalRing Q := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let : IsNoetherianRing (AnalyticGerm (N + 1)) := analyticGerm_isNoetherian (N + 1)
  have : IsNoetherianRing Q := Ideal.Quotient.isNoetherianRing J
  have h_krull := Ideal.iInf_pow_eq_bot_of_isLocalRing
    (IsLocalRing.maximalIdeal Q) (IsLocalRing.maximalIdeal.isMaximal Q).ne_top
  have h_coord_mem : coordinateGerm (Fin.last N) ∈ IsLocalRing.maximalIdeal (AnalyticGerm (N + 1)) := by
    rw [analyticGerm_mem_maximalIdeal_iff]
    exact analyticGermValue_coordinate (Fin.last N)
  have : IsLocalHom (Ideal.Quotient.mk J) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have h_map_max : (IsLocalRing.maximalIdeal (AnalyticGerm (N + 1))).map (Ideal.Quotient.mk J) ≤
      IsLocalRing.maximalIdeal Q :=
    IsLocalRing.map_maximalIdeal_le (Ideal.Quotient.mk J)
  have h_mem_pow (k : ℕ) : Ideal.Quotient.mk J a ∈ (IsLocalRing.maximalIdeal Q) ^ k := by
    rw [division_identity a k]
    have hsum_mem : (∑ j ∈ Finset.range k, analyticGermExtendLast N (coeffSeq a j) *
        coordinateGerm (Fin.last N) ^ j) ∈ J := by
      apply Submodule.sum_mem
      intro j _
      apply Ideal.mul_mem_right
      have hj := hd j
      have hmap : Ideal.map (analyticGermExtendLast N) (Ideal.span (coeffSeq a '' (Finset.range (d + 1) : Set ℕ))) ≤ J := by
        rw [Ideal.map_span]
        exact le_rfl
      exact hmap (Ideal.mem_map_of_mem _ hj)
    have h_quot_sum : Ideal.Quotient.mk J (∑ j ∈ Finset.range k, analyticGermExtendLast N (coeffSeq a j) *
        coordinateGerm (Fin.last N) ^ j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hsum_mem
    rw [map_add, h_quot_sum, add_zero, map_mul, map_pow]
    have h_coord_q : Ideal.Quotient.mk J (coordinateGerm (Fin.last N)) ∈ IsLocalRing.maximalIdeal Q :=
      h_map_max (Ideal.mem_map_of_mem _ h_coord_mem)
    apply Ideal.mul_mem_right
    exact Ideal.pow_mem_pow h_coord_q k
  have h_in_inf : Ideal.Quotient.mk J a ∈ ⨅ k : ℕ, (IsLocalRing.maximalIdeal Q) ^ k := by
    rw [Submodule.mem_iInf]
    exact h_mem_pow
  rw [h_krull, Submodule.mem_bot] at h_in_inf
  exact Ideal.Quotient.eq_zero_iff_mem.mp h_in_inf

theorem range_v_eq {N : ℕ} (a : AnalyticGerm (N + 1)) (d : ℕ) :
    range (fun i : Fin (d + 1) => analyticGermExtendLast N (coeffSeq a (i : ℕ))) =
      analyticGermExtendLast N '' (coeffSeq a '' (Finset.range (d + 1) : Set ℕ)) := by
  ext x
  simp only [mem_range, mem_image, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨coeffSeq a i, ⟨i, i.isLt, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

theorem exists_generators_combination {N : ℕ} (a : AnalyticGerm (N + 1)) (d : ℕ)
    (ha : a ∈ extendedIdeal a d) :
    ∃ (G : Fin (d + 1) → AnalyticGerm (N + 1)),
      a = ∑ i : Fin (d + 1), analyticGermExtendLast N (coeffSeq a (i : ℕ)) * G i := by
  classical
  let v : Fin (d + 1) → AnalyticGerm (N + 1) := fun i =>
    analyticGermExtendLast N (coeffSeq a (i : ℕ))
  have ha' : a ∈ Ideal.span (range v) := by
    rw [range_v_eq]
    exact ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha'
  have hc' : a = ∑ i : Fin (d + 1), v i * c i := by
    rw [← hc]
    apply Finset.sum_congr rfl
    intro i _
    apply mul_comm
  exact ⟨c, hc'⟩

theorem germ_finiteness_units {N : ℕ} (a : AnalyticGerm (N + 1)) :
    ∃ (d : ℕ) (FF : Fin (d + 1) → AnalyticGerm N) (UU : Fin (d + 1) → AnalyticGerm (N + 1)),
      (∀ i, analyticGermValue (N + 1) (UU i) ≠ 0) ∧
      a = ∑ i : Fin (d + 1), analyticGermExtendLast N (FF i) *
            coordinateGerm (Fin.last N) ^ (i : ℕ) * UU i := by
  classical
  obtain ⟨d, hd⟩ := exists_degree_span a
  have haJ := mem_extendedIdeal a d hd
  obtain ⟨G, haG⟩ := exists_generators_combination a d haJ
  have hdivG (i : Fin (d + 1)) := analyticGerm_monomialDivision N (d + 1) (G i)
  choose H cG hG using hdivG
  let T := coordinateGerm (Fin.last N)
  have ha_sum : a = T ^ (d + 1) * (∑ i : Fin (d + 1), analyticGermExtendLast N (coeffSeq a (i : ℕ)) * H i) +
      ∑ j : Fin (d + 1), analyticGermExtendLast N (∑ i : Fin (d + 1), coeffSeq a (i : ℕ) * cG i j) * T ^ (j : ℕ) := by
    calc
      a = ∑ i : Fin (d + 1), analyticGermExtendLast N (coeffSeq a (i : ℕ)) * G i := haG
      _ = ∑ i : Fin (d + 1), analyticGermExtendLast N (coeffSeq a (i : ℕ)) *
            (T ^ (d + 1) * H i + ∑ j : Fin (d + 1), analyticGermExtendLast N (cG i j) * T ^ (j : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hG i]
      _ = (∑ i : Fin (d + 1), analyticGermExtendLast N (coeffSeq a (i : ℕ)) * (T ^ (d + 1) * H i)) +
          ∑ i : Fin (d + 1), analyticGermExtendLast N (coeffSeq a (i : ℕ)) *
            (∑ j : Fin (d + 1), analyticGermExtendLast N (cG i j) * T ^ (j : ℕ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_add]
      _ = T ^ (d + 1) * (∑ i : Fin (d + 1), analyticGermExtendLast N (coeffSeq a (i : ℕ)) * H i) +
          ∑ j : Fin (d + 1), analyticGermExtendLast N (∑ i : Fin (d + 1), coeffSeq a (i : ℕ) * cG i j) * T ^ (j : ℕ) := by
        congr 1
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          congr 1
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_mul]
  have hdiv_a : a = T ^ (d + 1) * quotSeq a (d + 1) +
      ∑ j : Fin (d + 1), analyticGermExtendLast N (coeffSeq a (j : ℕ)) * T ^ (j : ℕ) := by
    have h_id := division_identity a (d + 1)
    have h_sum_range := (Fin.sum_univ_eq_sum_range
      (fun j => analyticGermExtendLast N (coeffSeq a j) * T ^ j) (d + 1)).symm
    rw [h_sum_range] at h_id
    exact h_id
  obtain ⟨hH_eq, -⟩ := analyticGerm_monomialDivision_unique (hdiv_a.symm.trans ha_sum)
  refine ⟨d, fun i => coeffSeq a (i : ℕ),
    fun i => 1 + T ^ (d + 1 - (i : ℕ)) * H i, ?_, ?_⟩
  · intro i
    have hlt : (i : ℕ) < d + 1 := i.isLt
    have hpos : 0 < d + 1 - (i : ℕ) := Nat.sub_pos_of_lt hlt
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hTval : analyticGermValue (N + 1) T = 0 := analyticGermValue_coordinate (Fin.last N)
    have hTpow : analyticGermValue (N + 1) (T ^ (d + 1 - (i : ℕ))) = 0 := by
      rw [hk, pow_succ, map_mul, hTval, mul_zero]
    rw [map_add, map_one, map_mul, hTpow, zero_mul, add_zero]
    exact one_ne_zero
  · have hterm (i : Fin (d + 1)) :
        analyticGermExtendLast N (coeffSeq a (i : ℕ)) * T ^ (i : ℕ) * (1 + T ^ (d + 1 - (i : ℕ)) * H i) =
        analyticGermExtendLast N (coeffSeq a (i : ℕ)) * T ^ (i : ℕ) +
          T ^ (d + 1) * (analyticGermExtendLast N (coeffSeq a (i : ℕ)) * H i) := by
      rw [mul_add, mul_one]
      congr 1
      have hpow : T ^ (i : ℕ) * (T ^ (d + 1 - (i : ℕ)) * H i) = T ^ (d + 1) * H i := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt i.isLt)]
      calc
        analyticGermExtendLast N (coeffSeq a (i : ℕ)) * T ^ (i : ℕ) * (T ^ (d + 1 - (i : ℕ)) * H i)
          = analyticGermExtendLast N (coeffSeq a (i : ℕ)) * (T ^ (i : ℕ) * (T ^ (d + 1 - (i : ℕ)) * H i)) := by
            ring
        _ = analyticGermExtendLast N (coeffSeq a (i : ℕ)) * (T ^ (d + 1) * H i) := by rw [hpow]
        _ = T ^ (d + 1) * (analyticGermExtendLast N (coeffSeq a (i : ℕ)) * H i) := by ring
    calc
      a = T ^ (d + 1) * quotSeq a (d + 1) +
          ∑ j : Fin (d + 1), analyticGermExtendLast N (coeffSeq a (j : ℕ)) * T ^ (j : ℕ) := hdiv_a
      _ = T ^ (d + 1) * (∑ i : Fin (d + 1), analyticGermExtendLast N (coeffSeq a (i : ℕ)) * H i) +
          ∑ j : Fin (d + 1), analyticGermExtendLast N (coeffSeq a (j : ℕ)) * T ^ (j : ℕ) := by rw [hH_eq]
      _ = (∑ i : Fin (d + 1), T ^ (d + 1) * (analyticGermExtendLast N (coeffSeq a (i : ℕ)) * H i)) +
          ∑ j : Fin (d + 1), analyticGermExtendLast N (coeffSeq a (j : ℕ)) * T ^ (j : ℕ) := by
        rw [Finset.mul_sum]
      _ = ∑ i : Fin (d + 1),
          (analyticGermExtendLast N (coeffSeq a (i : ℕ)) * T ^ (i : ℕ) +
            T ^ (d + 1) * (analyticGermExtendLast N (coeffSeq a (i : ℕ)) * H i)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i : Fin (d + 1),
          analyticGermExtendLast N (coeffSeq a (i : ℕ)) * T ^ (i : ℕ) * (1 + T ^ (d + 1 - (i : ℕ)) * H i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hterm i]


theorem snocBox_image_eq {N : ℕ} (A' : Set (Space N)) (I : Set ℝ) :
    snocBox '' (A' ×ˢ I) = {z : Space (N + 1) | Fin.init z ∈ A' ∧ z (Fin.last N) ∈ I} := by
  ext z
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    simp [snocBox, hx, ht]
  · intro hz
    refine ⟨(Fin.init z, z (Fin.last N)), ⟨hz.1, hz.2⟩, ?_⟩
    simp [snocBox, Fin.snoc_init_self]

theorem isOpen_snocBox_image {N : ℕ} {A' : Set (Space N)} {I : Set ℝ}
    (hA : IsOpen A') (hI : IsOpen I) :
    IsOpen (snocBox '' (A' ×ˢ I)) := by
  rw [snocBox_image_eq]
  have hinit : Continuous (fun z : Space (N + 1) => Fin.init z) := by fun_prop
  have hlast : Continuous (fun z : Space (N + 1) => z (Fin.last N)) := by fun_prop
  exact (hA.preimage hinit).inter (hI.preimage hlast)

theorem continuous_snocBox (N : ℕ) :
    Continuous (snocBox : Space N × ℝ → Space (N + 1)) := by
  exact Continuous.finSnoc (A := fun _ : Fin (N + 1) => ℝ) continuous_fst continuous_snd

theorem exists_open_snocBox_subset {N : ℕ} {m : Space (N + 1)} {V : Set (Space (N + 1))}
    (hV : V ∈ 𝓝 m) :
    ∃ (A' : Set (Space N)) (I : Set ℝ),
      Fin.init m ∈ A' ∧ m (Fin.last N) ∈ I ∧ IsOpen A' ∧ IsOpen I ∧
      snocBox '' (A' ×ˢ I) ⊆ V := by
  have hcont := continuous_snocBox N
  have hsm : snocBox (Fin.init m, m (Fin.last N)) = m := by
    simp [snocBox, Fin.snoc_init_self]
  have hpre : snocBox ⁻¹' V ∈ 𝓝 (Fin.init m, m (Fin.last N)) := by
    have htend := hcont.tendsto (Fin.init m, m (Fin.last N))
    rw [hsm] at htend
    exact htend hV
  rw [nhds_prod_eq, mem_prod_iff] at hpre
  obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hpre
  refine ⟨interior U₁, interior U₂, mem_interior_iff_mem_nhds.mpr hU₁,
    mem_interior_iff_mem_nhds.mpr hU₂, isOpen_interior, isOpen_interior, ?_⟩
  calc
    snocBox '' (interior U₁ ×ˢ interior U₂) ⊆ snocBox '' (U₁ ×ˢ U₂) := by
      gcongr <;> apply interior_subset
    _ ⊆ snocBox '' (snocBox ⁻¹' V) := by gcongr
    _ ⊆ V := image_preimage_subset _ _


theorem snocBox_add_snocBox {N : ℕ} (x₀ x' : Space N) (t₀ t' : ℝ) :
    snocBox (x₀ + x', t₀ + t') = snocBox (x₀, t₀) + snocBox (x', t') := by
  ext i
  simp only [snocBox, Pi.add_apply]
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
  · intro j
    simp only [Fin.snoc_castSucc, Pi.add_apply]

theorem snoc_sub_m {N : ℕ} (m : Space (N + 1)) (x : Space N) (t : ℝ) :
    Fin.snoc x t - m = snocBox (x - Fin.init m, t - m (Fin.last N)) := by
  ext i
  simp only [snocBox, Pi.sub_apply]
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
  · intro j
    simp only [Fin.snoc_castSucc, Pi.sub_apply, Fin.init_def]

theorem analyticAt_translation {n : ℕ} (f : Space n → ℝ) (m : Space n)
    (hf : AnalyticAt ℝ f m) :
    AnalyticAt ℝ (fun z => f (m + z)) 0 := by
  have haff : AnalyticAt ℝ (fun z : Space n => m + z) 0 := by
    have h1 : AnalyticAt ℝ (fun _ : Space n => m) 0 := analyticAt_const
    have h2 : AnalyticAt ℝ (fun z : Space n => z) 0 :=
      (ContinuousLinearMap.id ℝ (Space n)).analyticAt 0
    have : (fun z : Space n => m + z) = (fun _ => m) + (fun z => z) := rfl
    rw [this]
    exact h1.add h2
  have heq : (fun z => m + z) 0 = m := by simp
  exact hf.comp_of_eq haff heq

theorem analyticAt_sub_translation {n : ℕ} (g : Space n → ℝ) (m : Space n) (z₀ : Space n)
    (hg : AnalyticAt ℝ g z₀) :
    AnalyticAt ℝ (fun z => g (z - m)) (m + z₀) := by
  have haff : AnalyticAt ℝ (fun z : Space n => z - m) (m + z₀) := by
    have h1 : AnalyticAt ℝ (fun z : Space n => z) (m + z₀) :=
      (ContinuousLinearMap.id ℝ (Space n)).analyticAt (m + z₀)
    have h2 : AnalyticAt ℝ (fun _ : Space n => m) (m + z₀) := analyticAt_const
    have : (fun z : Space n => z - m) = (fun z => z) - (fun _ => m) := rfl
    rw [this]
    exact h1.sub h2
  have heq : (fun z => z - m) (m + z₀) = z₀ := by simp
  exact hg.comp_of_eq haff heq

theorem sum_germ_repr {n d : ℕ} (c : Fin (d + 1) → Space n → ℝ) (hc : ∀ i, AnalyticAt ℝ (c i) 0)
    (u : Fin (d + 1) → Space (n + 1) → ℝ) (hu : ∀ i, AnalyticAt ℝ (u i) 0) :
    (∑ i : Fin (d + 1),
      analyticGermExtendLast n (analyticGermOf (c i) (hc i)) *
      coordinateGerm (Fin.last n) ^ (i : ℕ) *
      analyticGermOf (u i) (hu i)).1 =
    ((fun z : Space (n + 1) =>
      ∑ i : Fin (d + 1), c i (Fin.init z) * z (Fin.last n) ^ (i : ℕ) * u i z) :
      Germ (𝓝 (0 : Space (n + 1))) ℝ) := by
  have hsum : ((fun z : Space (n + 1) =>
      ∑ i : Fin (d + 1), c i (Fin.init z) * z (Fin.last n) ^ (i : ℕ) * u i z) :
      Germ (𝓝 (0 : Space (n + 1))) ℝ) =
    ∑ i : Fin (d + 1), ((fun z : Space (n + 1) =>
      c i (Fin.init z) * z (Fin.last n) ^ (i : ℕ) * u i z) :
      Germ (𝓝 (0 : Space (n + 1))) ℝ) := by
    change (Germ.coeRingHom (R := ℝ) (𝓝 (0 : Space (n + 1))))
      (fun z => ∑ i, c i (Fin.init z) * z (Fin.last n) ^ (i : ℕ) * u i z) = _
    have hf : (fun z => ∑ i, c i (Fin.init z) * z (Fin.last n) ^ (i : ℕ) * u i z) =
        ∑ i : Fin (d + 1), (fun z => c i (Fin.init z) * z (Fin.last n) ^ (i : ℕ) * u i z) := by
      funext z
      simp only [Finset.sum_apply]
    rw [hf, map_sum]
    rfl
  rw [hsum]
  change (analyticGermRing (n + 1)).subtype (∑ i, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_mul, map_pow]
  rfl


theorem finiteness_units_at_of_mem_nhds {N : ℕ} {F : Space (N + 1) → ℝ} {U : Set (Space (N + 1))}
    (hF : AnalyticOnNhd ℝ F U) {m : Space (N + 1)} (hm : m ∈ U) (hU : U ∈ 𝓝 m) :
    ∃ (d : ℕ) (A' : Set (Space N)) (I : Set ℝ), Fin.init m ∈ A' ∧ m (Fin.last N) ∈ I ∧
      IsOpen A' ∧ IsOpen I ∧ (snocBox '' (A' ×ˢ I)) ⊆ U ∧
      ∃ (FF : Fin (d + 1) → Space N → ℝ) (UU : Fin (d + 1) → Space (N + 1) → ℝ),
        (∀ i, AnalyticOnNhd ℝ (FF i) A') ∧
        (∀ i, AnalyticOnNhd ℝ (UU i) (snocBox '' (A' ×ˢ I))) ∧
        (∀ i, ∀ w ∈ snocBox '' (A' ×ˢ I), UU i w ≠ 0) ∧
        ∀ x ∈ A', ∀ t ∈ I, F (Fin.snoc x t) =
          ∑ i, FF i x * (t - m (Fin.last N)) ^ (i : ℕ) * UU i (Fin.snoc x t) := by
  classical
  let g : Space (N + 1) → ℝ := fun z => F (m + z)
  have hg : AnalyticAt ℝ g 0 := analyticAt_translation F m (hF m hm)
  let a : AnalyticGerm (N + 1) := analyticGermOf g hg
  obtain ⟨d, FF_germ, UU_germ, hUU_val, ha_eq⟩ := germ_finiteness_units a
  have hf_ex (i : Fin (d + 1)) : ∃ f : Space N → ℝ, ∃ hf : AnalyticAt ℝ f 0,
      analyticGermOf f hf = FF_germ i := by
    obtain ⟨f, hf, heq⟩ := (FF_germ i).2
    refine ⟨f, hf, Subtype.ext heq⟩
  choose f hf hf_eq using hf_ex
  have hu_ex (i : Fin (d + 1)) : ∃ u : Space (N + 1) → ℝ, ∃ hu : AnalyticAt ℝ u 0,
      analyticGermOf u hu = UU_germ i := by
    obtain ⟨u, hu, heq⟩ := (UU_germ i).2
    refine ⟨u, hu, Subtype.ext heq⟩
  choose u hu hu_eq using hu_ex
  have hu_ne (i : Fin (d + 1)) : u i 0 ≠ 0 := by
    have := hUU_val i
    rw [← hu_eq i] at this
    exact this
  have ha_eq' : a = ∑ i : Fin (d + 1),
      analyticGermExtendLast N (analyticGermOf (f i) (hf i)) *
      coordinateGerm (Fin.last N) ^ (i : ℕ) *
      analyticGermOf (u i) (hu i) := by
    rw [ha_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [hf_eq i, hu_eq i]
  have h_germ_val : (a : Germ (𝓝 (0 : Space (N + 1))) ℝ) =
      ((fun z : Space (N + 1) =>
        ∑ i : Fin (d + 1), f i (Fin.init z) * z (Fin.last N) ^ (i : ℕ) * u i z) :
        Germ (𝓝 (0 : Space (N + 1))) ℝ) := by
    rw [ha_eq']
    exact sum_germ_repr f hf u hu
  have h_eq : ∀ᶠ z in 𝓝 (0 : Space (N + 1)),
      g z = ∑ i : Fin (d + 1), f i (Fin.init z) * z (Fin.last N) ^ (i : ℕ) * u i z :=
    Germ.coe_eq.mp h_germ_val
  have h_U : ∀ᶠ z in 𝓝 (0 : Space (N + 1)), m + z ∈ U := by
    have hcont : Continuous (fun z : Space (N + 1) => m + z) := by fun_prop
    have htend := hcont.tendsto 0
    have : m + (0 : Space (N + 1)) = m := add_zero m
    rw [this] at htend
    exact htend hU
  have h_u_ne : ∀ᶠ z in 𝓝 (0 : Space (N + 1)), ∀ i : Fin (d + 1), u i z ≠ 0 := by
    rw [eventually_all]
    intro i
    exact (hu i).continuousAt.eventually_ne (hu_ne i)
  have h_f_an : ∀ᶠ z in 𝓝 (0 : Space (N + 1)), ∀ i : Fin (d + 1), AnalyticAt ℝ (f i) (Fin.init z) := by
    rw [eventually_all]
    intro i
    have hopen : IsOpen {x : Space N | AnalyticAt ℝ (f i) x} := isOpen_analyticAt ℝ (f i)
    have hmem : 0 ∈ {x : Space N | AnalyticAt ℝ (f i) x} := hf i
    have hnhd : {x : Space N | AnalyticAt ℝ (f i) x} ∈ 𝓝 (0 : Space N) := hopen.mem_nhds hmem
    have hcont : Continuous (fun z : Space (N + 1) => Fin.init z) := by fun_prop
    have htend := hcont.tendsto (0 : Space (N + 1))
    have : Fin.init (0 : Space (N + 1)) = (0 : Space N) := rfl
    rw [this] at htend
    exact htend hnhd
  have h_u_an : ∀ᶠ z in 𝓝 (0 : Space (N + 1)), ∀ i : Fin (d + 1), AnalyticAt ℝ (u i) z := by
    rw [eventually_all]
    intro i
    have hopen : IsOpen {z : Space (N + 1) | AnalyticAt ℝ (u i) z} := isOpen_analyticAt ℝ (u i)
    have hmem : 0 ∈ {z : Space (N + 1) | AnalyticAt ℝ (u i) z} := hu i
    exact hopen.mem_nhds hmem
  let V := {z : Space (N + 1) |
    (g z = ∑ i : Fin (d + 1), f i (Fin.init z) * z (Fin.last N) ^ (i : ℕ) * u i z) ∧
    (m + z ∈ U) ∧ (∀ i, u i z ≠ 0) ∧
    (∀ i, AnalyticAt ℝ (f i) (Fin.init z)) ∧ (∀ i, AnalyticAt ℝ (u i) z)}
  have hV : V ∈ 𝓝 (0 : Space (N + 1)) :=
    h_eq.and (h_U.and (h_u_ne.and (h_f_an.and h_u_an)))
  obtain ⟨A'₀, I₀, hA'₀_mem, hI₀_mem, hA'₀_open, hI₀_open, hsub_box⟩ := exists_open_snocBox_subset hV
  let x₀ : Space N := Fin.init m
  let t₀ : ℝ := m (Fin.last N)
  let A' : Set (Space N) := (fun x => x - x₀) ⁻¹' A'₀
  let I : Set ℝ := (fun t => t - t₀) ⁻¹' I₀
  have hA'₀_zero : (0 : Space N) ∈ A'₀ := by
    have : Fin.init (0 : Space (N + 1)) = (0 : Space N) := rfl
    rw [← this]
    exact hA'₀_mem
  have hI₀_zero : (0 : ℝ) ∈ I₀ := by
    have : (0 : Space (N + 1)) (Fin.last N) = (0 : ℝ) := rfl
    rw [← this]
    exact hI₀_mem
  have hA'_init : Fin.init m ∈ A' := by
    change Fin.init m - x₀ ∈ A'₀
    have : Fin.init m - x₀ = 0 := sub_self x₀
    rw [this]
    exact hA'₀_zero
  have hI_last : m (Fin.last N) ∈ I := by
    change m (Fin.last N) - t₀ ∈ I₀
    have : m (Fin.last N) - t₀ = 0 := sub_self t₀
    rw [this]
    exact hI₀_zero
  have hA'_op : IsOpen A' := hA'₀_open.preimage (continuous_sub_right x₀)
  have hI_op : IsOpen I := hI₀_open.preimage (continuous_sub_right t₀)
  have hsnoc_sub (x : Space N) (hx : x ∈ A') (t : ℝ) (ht : t ∈ I) :
      Fin.snoc x t - m ∈ snocBox '' (A'₀ ×ˢ I₀) := by
    rw [snoc_sub_m]
    exact mem_image_of_mem snocBox ⟨hx, ht⟩
  have hsub_U : snocBox '' (A' ×ˢ I) ⊆ U := by
    rintro w ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have hmem : snocBox (x, t) - m ∈ V := hsub_box (hsnoc_sub x hx t ht)
    have hU_mem := hmem.2.1
    have : m + (snocBox (x, t) - m) = snocBox (x, t) := by abel
    rw [this] at hU_mem
    exact hU_mem
  let FF : Fin (d + 1) → Space N → ℝ := fun i x => f i (x - x₀)
  let UU : Fin (d + 1) → Space (N + 1) → ℝ := fun i w => u i (w - m)
  refine ⟨d, A', I, hA'_init, hI_last, hA'_op, hI_op, hsub_U, FF, UU, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    have hbox : snocBox (x - x₀, 0) ∈ snocBox '' (A'₀ ×ˢ I₀) :=
      mem_image_of_mem snocBox ⟨hx, hI₀_zero⟩
    have hV_mem := hsub_box hbox
    have han := hV_mem.2.2.2.1 i
    have hinit : Fin.init (snocBox (x - x₀, 0)) = x - x₀ := by
      simp [snocBox, Fin.init_snoc]
    rw [hinit] at han
    have htrans := analyticAt_sub_translation (f i) x₀ (x - x₀) han
    have : x₀ + (x - x₀) = x := by abel
    rw [this] at htrans
    exact htrans
  · intro i w hw
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hw
    have hmem : snocBox (x, t) - m ∈ V := hsub_box (hsnoc_sub x hx t ht)
    have han := hmem.2.2.2.2 i
    have htrans := analyticAt_sub_translation (u i) m (snocBox (x, t) - m) han
    have : m + (snocBox (x, t) - m) = snocBox (x, t) := by abel
    rw [this] at htrans
    exact htrans
  · intro i w hw
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hw
    have hmem : snocBox (x, t) - m ∈ V := hsub_box (hsnoc_sub x hx t ht)
    exact hmem.2.2.1 i
  · intro x hx t ht
    have hmem : Fin.snoc x t - m ∈ V := hsub_box (hsnoc_sub x hx t ht)
    have heq := hmem.1
    have hg : g (Fin.snoc x t - m) = F (Fin.snoc x t) := by
      dsimp [g]
      have : m + (Fin.snoc x t - m) = Fin.snoc x t := by abel
      rw [this]
    rw [hg] at heq
    rw [heq]
    have hinit : Fin.init (Fin.snoc x t - m : Space (N + 1)) = x - x₀ := by
      rw [snoc_sub_m]
      simp [snocBox, Fin.init_snoc, x₀]
    have hlast : (Fin.snoc x t - m : Space (N + 1)) (Fin.last N) = t - m (Fin.last N) := by
      rw [snoc_sub_m]
      simp [snocBox, Fin.snoc_last]
    apply Finset.sum_congr rfl
    intro i _
    rw [hinit, hlast]




/-- Finiteness theorem (Hörmander) at a point: near `m` an analytic function
is a polynomial combination of coefficient functions of the base variables
with analytic unit multipliers on a product neighborhood.
Source: refs/lion-rolin-1997-aif-1583.txt:597–610 (théorème de finitude).

Sketch (germs at the origin, then translate `m` to `0`). Let `a_j` be the
`t^j`-coefficient germ of `F` (from `analyticGerm_monomialDivision` with
degree `j + 1`; independent of the degree by
`analyticGerm_monomialDivision_unique`). By `analyticGerm_isNoetherian N`
the chain `span {a_0, …, a_k}` stabilizes at some `k = d + 1`. Let `J` be the
ideal of `AnalyticGerm (N + 1)` generated by the extended `a_0, …, a_d`.
Monomial division at degree `k` shows `F ∈ J + 𝔪 ^ k` for every `k`; the Krull
intersection theorem (`Ideal.iInf_pow_eq_bot_of_isLocalRing`) in the
Noetherian local ring `AnalyticGerm (N + 1) ⧸ J` (if `J ≠ ⊤`) gives `F ∈ J`,
`F = ∑ a_i G_i`. Divide each `G_i` by `t ^ (d + 1)`; uniqueness of the
remainder gives `F = ∑ a_i t ^ i (1 + t ^ (d + 1 - i) H_i)`, and the factors
`1 + t ^ (d + 1 - i) H_i` are units. Represent the germs by functions
analytic on a product box around the origin on which the identity holds and
the units do not vanish. -/
theorem finiteness_units_at {N : ℕ} {F : Space (N + 1) → ℝ} {U : Set (Space (N + 1))}
    (hF : AnalyticOnNhd ℝ F U) (hU : IsOpen U) {m : Space (N + 1)} (hm : m ∈ U) :
    ∃ (d : ℕ) (A' : Set (Space N)) (I : Set ℝ), Fin.init m ∈ A' ∧ m (Fin.last N) ∈ I ∧
      IsOpen A' ∧ IsOpen I ∧ (snocBox '' (A' ×ˢ I)) ⊆ U ∧
      ∃ (FF : Fin (d + 1) → Space N → ℝ) (UU : Fin (d + 1) → Space (N + 1) → ℝ),
        (∀ i, AnalyticOnNhd ℝ (FF i) A') ∧
        (∀ i, AnalyticOnNhd ℝ (UU i) (snocBox '' (A' ×ˢ I))) ∧
        (∀ i, ∀ w ∈ snocBox '' (A' ×ˢ I), UU i w ≠ 0) ∧
        ∀ x ∈ A', ∀ t ∈ I, F (Fin.snoc x t) =
          ∑ i, FF i x * (t - m (Fin.last N)) ^ (i : ℕ) * UU i (Fin.snoc x t) :=
  finiteness_units_at_of_mem_nhds hF hm (hU.mem_nhds hm)

end Hilbert16.SetCells.Reduced

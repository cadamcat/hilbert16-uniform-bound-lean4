import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Operations
/-!
# Faà di Bruno identities for implicit graphs

If `F (A y + B (v y)) = 0` on an open set, the iterated Faà di Bruno formula
isolates the top derivative of `v`, multiplied by the unknown derivative of
`F`; every other term involves lower derivatives of `v` only.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set

variable {E X W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Faà di Bruno formula on open sets, written with global iterated derivatives. -/
theorem iteratedFDeriv_comp_eq_sum {n : ℕ} {F : W → X} {Ψ : E → W} {U : Set E} {V : Set W}
    (hU : IsOpen U) (hV : IsOpen V) (hF : ContDiffOn ℝ n F V) (hΨ : ContDiffOn ℝ n Ψ U)
    (hmaps : MapsTo Ψ U V) {y : E} (hy : y ∈ U) {k : ℕ} (hk : k ≤ n) (m : Fin k → E) :
    iteratedFDeriv ℝ k (F ∘ Ψ) y m = ∑ c : OrderedFinpartition k,
      iteratedFDeriv ℝ c.length F (Ψ y)
        (fun i => iteratedFDeriv ℝ (c.partSize i) Ψ y (m ∘ c.emb i)) := by
  have hT := (hF.ftaylorSeriesWithin hV.uniqueDiffOn).comp
    (hΨ.ftaylorSeriesWithin hU.uniqueDiffOn) hmaps
  have h1 := hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by exact_mod_cast hk)
    hU.uniqueDiffOn hy
  rw [iteratedFDerivWithin_of_isOpen k hU hy] at h1
  rw [← h1]
  simp only [FormalMultilinearSeries.taylorComp, ContinuousMultilinearMap.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply, ftaylorSeriesWithin]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [iteratedFDerivWithin_of_isOpen _ hV (hmaps hy)]
  congr 1
  funext i
  simp only [OrderedFinpartition.applyOrderedFinpartition]
  rw [iteratedFDerivWithin_of_isOpen _ hU hy]

/-- Iterated derivatives of a continuous linear map. -/
theorem iteratedFDeriv_clm_apply (A : E →L[ℝ] W) (y : E) {j : ℕ} (m : Fin j → E) :
    iteratedFDeriv ℝ j (fun z => A z) y m =
      if h : j = 1 then A (m ⟨0, by omega⟩) else if j = 0 then A y else 0 := by
  rcases j with _ | _ | j
  · simp
  · simp [iteratedFDeriv_one_apply]
  · have hfd : (fun z => fderiv ℝ (fun z => A z) z) = fun _ => A := by
      funext z; exact A.fderiv
    rw [iteratedFDeriv_succ_apply_right, hfd, iteratedFDeriv_const_of_ne (by omega)]
    simp

/-- Iterated derivatives of a graph map `y ↦ A y + B (v y)`. -/
theorem iteratedFDeriv_graph_apply (A : E →L[ℝ] W) (B : X →L[ℝ] W) {v : E → X} {y : E}
    {j : ℕ} (hj : 1 ≤ j) (hv : ContDiffAt ℝ j v y) (m : Fin j → E) :
    iteratedFDeriv ℝ j (fun z => A z + B (v z)) y m =
      (if h : j = 1 then A (m ⟨0, by omega⟩) else 0) + B (iteratedFDeriv ℝ j v y m) := by
  have hA : ContDiffAt ℝ j (fun z => A z) y := A.contDiff.contDiffAt
  have hB : ContDiffAt ℝ j (fun z => B (v z)) y := B.contDiff.contDiffAt.comp y hv
  have hsum : (fun z => A z + B (v z)) = (fun z => A z) + (fun z => B (v z)) := rfl
  rw [hsum, iteratedFDeriv_add_apply hA hB]
  rw [ContinuousMultilinearMap.add_apply]
  rw [iteratedFDeriv_clm_apply]
  have hcomp : iteratedFDeriv ℝ j (fun z => B (v z)) y = B.compContinuousMultilinearMap
      (iteratedFDeriv ℝ j v y) := B.iteratedFDeriv_comp_left hv le_rfl
  rw [hcomp]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  congr 1
  by_cases h : j = 1
  · simp [h]
  · simp [h, show j ≠ 0 by omega]


/-- Block vectors of the graph map with the top derivative of `v` removed. -/
def lowerBlock (A : E →L[ℝ] W) (B : X →L[ℝ] W) (v : E → X) (k : ℕ) (y : E) (j : ℕ)
    (m : Fin j → E) : W :=
  (if h : j = 1 then A (m ⟨0, by omega⟩) else 0) +
    (if j < k then B (iteratedFDeriv ℝ j v y m) else 0)

theorem iteratedFDeriv_comp_strictMono_of_eq {f : E → X} {y : E} {j k : ℕ} (h : j = k)
    (e : Fin j → Fin k) (he : StrictMono e) (m : Fin k → E) :
    iteratedFDeriv ℝ j f y (m ∘ e) = iteratedFDeriv ℝ k f y m := by
  subst h
  rw [he.eq_id]
  rfl

theorem iteratedFDeriv_length_one {F : W → X} {z : W} {l : ℕ} (h : l = 1) (w : Fin l → W) :
    iteratedFDeriv ℝ l F z w = fderiv ℝ F z (w ⟨0, by omega⟩) := by
  subst h
  rw [iteratedFDeriv_one_apply]
  rfl

/-- In a partition with at least two parts, every part is smaller than the whole. -/
theorem partSize_lt_of_length_ne_one {k : ℕ} (c : OrderedFinpartition k)
    (hk : 1 ≤ k) (hc : c.length ≠ 1) (i : Fin c.length) : c.partSize i < k := by
  have hsum : ∑ m : Fin c.length, c.partSize m = k := by
    have := c.sum_sigma_eq_sum (fun _ => (1 : ℕ))
    simpa using this
  have hlen : 2 ≤ c.length := by
    have := c.length_pos (by omega)
    omega
  obtain ⟨i', hi'⟩ : ∃ i' : Fin c.length, i' ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by simp [Fin.ext_iff] at h; omega⟩
  have hle : c.partSize i + c.partSize i' ≤ ∑ m : Fin c.length, c.partSize m := by
    have := Finset.sum_le_sum_of_subset (f := c.partSize)
      (show ({i, i'} : Finset (Fin c.length)) ⊆ Finset.univ from Finset.subset_univ _)
    rw [Finset.sum_pair hi'.symm] at this
    exact this
  have := c.partSize_pos i'
  omega

theorem partSize_eq_of_length_eq_one {k : ℕ} (c : OrderedFinpartition k) (hc : c.length = 1)
    (i : Fin c.length) : c.partSize i = k := by
  have hsum : ∑ m : Fin c.length, c.partSize m = k := by
    have := c.sum_sigma_eq_sum (fun _ => (1 : ℕ))
    simpa using this
  have hfin : (Finset.univ : Finset (Fin c.length)) = {i} := by
    ext j; simp [Fin.ext_iff]; omega
  rw [hfin, Finset.sum_singleton] at hsum
  exact hsum

/-- The partition of `Fin k` into one part. -/
def singleBlock (k : ℕ) (hk : 0 < k) : OrderedFinpartition k where
  length := 1
  partSize _ := k
  partSize_pos _ := hk
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint := by
    intro i _ j _ hij
    exact absurd (Subsingleton.elim i j) hij
  cover x := ⟨0, x, rfl⟩

theorem eq_singleBlock {k : ℕ} (hk : 0 < k) (c : OrderedFinpartition k) (hc : c.length = 1) :
    c = singleBlock k hk := by
  have hsize := partSize_eq_of_length_eq_one c hc
  rcases c with ⟨length, partSize, pos, emb, mono, pmono, disj, cover⟩
  simp only at hc hsize
  subst hc
  obtain rfl : partSize = fun _ => k := funext hsize
  obtain rfl : emb = fun _ => id := funext fun i => (mono i).eq_id
  rfl

theorem card_length_eq_one {k : ℕ} (hk : 0 < k) :
    (Finset.univ.filter fun c : OrderedFinpartition k => c.length = 1).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨singleBlock k hk, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · exact eq_singleBlock hk c
  · rintro rfl; rfl

/-- The differentiated implicit equation: the unknown derivative of `F` applied to the top
derivative of `v`, plus Faà di Bruno terms in lower derivatives only, vanishes. -/
theorem implicit_faa_di_bruno {n : ℕ} (A : E →L[ℝ] W) (B : X →L[ℝ] W) {v : E → X}
    {F : W → X} {U : Set E} {V : Set W} (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ n F V) (hv : ContDiffOn ℝ n v U)
    (hmaps : ∀ y ∈ U, A y + B (v y) ∈ V) (hzero : ∀ y ∈ U, F (A y + B (v y)) = 0)
    {y : E} (hy : y ∈ U) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) (m : Fin k → E) :
    fderiv ℝ F (A y + B (v y)) (B (iteratedFDeriv ℝ k v y m)) +
      ∑ c : OrderedFinpartition k, iteratedFDeriv ℝ c.length F (A y + B (v y))
        (fun i => lowerBlock A B v k y (c.partSize i) (m ∘ c.emb i)) = 0 := by
  set Ψ : E → W := fun z => A z + B (v z) with hΨdef
  have hΨ : ContDiffOn ℝ n Ψ U :=
    (A.contDiff.contDiffOn).add ((B.contDiff.comp_contDiffOn hv))
  have hzero' : iteratedFDeriv ℝ k (F ∘ Ψ) y m = 0 := by
    have hev : F ∘ Ψ =ᶠ[nhds y] fun _ => (0 : X) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hzero z hz
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds,
      iteratedFDeriv_const_of_ne (by omega)]
    rfl
  rw [iteratedFDeriv_comp_eq_sum hU hV hF hΨ hmaps hy hk m] at hzero'
  rw [← hzero']
  have hvy : ∀ j, j ≤ n → ContDiffAt ℝ j v y := fun j hj =>
    (hv.contDiffAt (hU.mem_nhds hy)).of_le (by exact_mod_cast hj)
  have hblock : ∀ (c : OrderedFinpartition k) (i : Fin c.length),
      iteratedFDeriv ℝ (c.partSize i) Ψ y (m ∘ c.emb i) =
        lowerBlock A B v k y (c.partSize i) (m ∘ c.emb i) +
          (if c.partSize i = k then B (iteratedFDeriv ℝ k v y m) else 0) := by
    intro c i
    have hpos := c.partSize_pos i
    have hle := c.partSize_le i
    rw [hΨdef, iteratedFDeriv_graph_apply A B (by omega) (hvy _ (hle.trans hk))]
    unfold lowerBlock
    by_cases hki : c.partSize i = k
    · have htop := iteratedFDeriv_comp_strictMono_of_eq (f := v) (y := y) hki (c.emb i)
        (c.emb_strictMono i) m
      simp only [hki, lt_irrefl, if_false, if_true, add_zero, htop]
    · have hlt : c.partSize i < k := lt_of_le_of_ne hle hki
      simp only [hki, hlt, if_false, if_true, add_zero]
  have hterm : ∀ c : OrderedFinpartition k,
      iteratedFDeriv ℝ c.length F (Ψ y)
          (fun i => iteratedFDeriv ℝ (c.partSize i) Ψ y (m ∘ c.emb i)) =
        iteratedFDeriv ℝ c.length F (Ψ y)
            (fun i => lowerBlock A B v k y (c.partSize i) (m ∘ c.emb i)) +
          (if c.length = 1 then fderiv ℝ F (Ψ y) (B (iteratedFDeriv ℝ k v y m)) else 0) := by
    intro c
    simp_rw [hblock c]
    by_cases hc : c.length = 1
    · have hsize : c.partSize ⟨0, by omega⟩ = k := by
        have hsum : ∑ m : Fin c.length, c.partSize m = k := by
          have := c.sum_sigma_eq_sum (fun _ => (1 : ℕ))
          simpa using this
        have hfin : (Finset.univ : Finset (Fin c.length)) = {⟨0, by omega⟩} := by
          ext i; simp [Fin.ext_iff]; omega
        rw [hfin, Finset.sum_singleton] at hsum
        exact hsum
      rw [iteratedFDeriv_length_one hc, iteratedFDeriv_length_one hc, if_pos hc,
        if_pos hsize, map_add]
    · rw [if_neg hc, add_zero]
      congr 1
      funext i
      rw [if_neg (partSize_lt_of_length_ne_one c hk1 hc i).ne, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  rw [card_length_eq_one (by omega), one_smul]

end Hilbert16.ImplicitRoots

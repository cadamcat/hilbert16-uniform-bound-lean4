import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallCauchy
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.MatchSum
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rDefs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P3rKernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Kernel
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TaylorHomogeneous
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.TsumAnalytic
import Hilbert16.Retest.PrefixSupport
/-! # The profile truncation of the inner-binned formal kernels after `r` -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-! ### Slots scaled in the homogeneity argument -/

/-- The slots scaled together in the homogeneity argument: the rho slot and the block-five slots at
the indices where the two leads have different coefficients. -/
private def infRhoSlots (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) : Finset (Fin (5 + 6 * m)) :=
  insert (slotRho m) ((Finset.univ.filter fun u : Fin m =>
    F.coefficient (additiveOuterLeadNode hmodel G) u -
      F.coefficient (primaryLead (G.primary r0)) u ≠ 0).image (slotBlock 5))

private lemma infRhoSlots_mem_rho (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) : slotRho m ∈ infRhoSlots hmodel G r0 :=
  Finset.mem_insert_self _ _

private lemma infRhoSlots_mem_block {hmodel : IsAdditiveModel model} {G : PrimitiveFlagMap model D}
    {r0 : Fin G.primaryCount} {u : Fin m}
    (hu : F.coefficient (additiveOuterLeadNode hmodel G) u -
      F.coefficient (primaryLead (G.primary r0)) u ≠ 0) :
    slotBlock 5 u ∈ infRhoSlots hmodel G r0 :=
  Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)

private lemma infRhoSlots_cases {hmodel : IsAdditiveModel model} {G : PrimitiveFlagMap model D}
    {r0 : Fin G.primaryCount} {t : Fin (5 + 6 * m)} (ht : t ∈ infRhoSlots hmodel G r0) :
    t = slotRho m ∨ ∃ u : Fin m, slotBlock 5 u = t ∧
      F.coefficient (additiveOuterLeadNode hmodel G) u -
        F.coefficient (primaryLead (G.primary r0)) u ≠ 0 := by
  unfold infRhoSlots at ht
  rcases Finset.mem_insert.mp ht with h | h
  · exact Or.inl h
  · obtain ⟨u, hu, hut⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨u, hut, (Finset.mem_filter.mp hu).2⟩

private lemma infRhoSlots_notmem {hmodel : IsAdditiveModel model} {G : PrimitiveFlagMap model D}
    {r0 : Fin G.primaryCount} {t : Fin (5 + 6 * m)} (ht4 : t.val ≠ 4) (ht : t.val < 5 + 5 * m) :
    t ∉ infRhoSlots hmodel G r0 := by
  intro h
  rcases infRhoSlots_cases h with h' | ⟨u, hu, -⟩
  · exact ht4 (by rw [h']; rfl)
  · subst hu
    have hv : (slotBlock 5 u).val = 5 + 5 * m + u.val := rfl
    omega

private lemma scalarSlot_notmem_infRho {hmodel : IsAdditiveModel model}
    {G : PrimitiveFlagMap model D} {r0 : Fin G.primaryCount} {t : Fin (5 + 6 * m)}
    (ht : t.val < 5) (ht4 : t.val ≠ 4) : t ∉ infRhoSlots hmodel G r0 :=
  infRhoSlots_notmem ht4 (by omega)

private lemma slotBlock_notmem_infRho {hmodel : IsAdditiveModel model}
    {G : PrimitiveFlagMap model D} {r0 : Fin G.primaryCount} {blk : Fin 6} (hblk : blk.val < 5)
    (u : Fin m) : slotBlock blk u ∉ infRhoSlots hmodel G r0 := by
  have hv : (slotBlock blk u).val = 5 + blk.val * m + u.val := rfl
  have hu := u.isLt
  have h1 : (blk.val + 1) * m ≤ 5 * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hblk)
  have h2 : (blk.val + 1) * m = blk.val * m + m := by ring
  apply infRhoSlots_notmem
  · omega
  · omega

private lemma slotScale_apply_notmem {p : ℕ} {S : Finset (Fin p)} {c : ℂ} (v : Fin p → ℂ)
    {t : Fin p} (h : t ∉ S) : slotScale S c v t = v t := by
  simp [slotScale, h]

private lemma slotScale_apply_mem {p : ℕ} {S : Finset (Fin p)} {c : ℂ} (v : Fin p → ℂ)
    {t : Fin p} (h : t ∈ S) : slotScale S c v t = c * v t := by
  simp [slotScale, h]

/-! ### Invariance of the theta terms, the small arguments and the clock -/

private lemma infRho_thetaQ_scale (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (c : ℂ) (v : Fin (5 + 6 * m) → ℂ) (w : ComplexSpace n) :
    additiveThetaQ hmodel G (slotScale (infRhoSlots hmodel G r0) c v, w) =
      additiveThetaQ hmodel G (v, w) := by
  have hzi : slotScale (infRhoSlots hmodel G r0) c v (slotZiInv m) = v (slotZiInv m) :=
    slotScale_apply_notmem v (scalarSlot_notmem_infRho (t := slotZiInv m)
      (by show (1 : ℕ) < 5; norm_num) (by show (1 : ℕ) ≠ 4; norm_num))
  unfold additiveThetaQ
  dsimp only
  rw [hzi]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  by_cases hcond : additiveOuterLeadNode hmodel G < u ∧
      (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient u ≠ 0
  · rw [if_pos hcond, if_pos hcond,
      slotScale_apply_notmem v (slotBlock_notmem_infRho (r0 := r0) (by decide) u)]
  · rw [if_neg hcond, if_neg hcond]

private lemma infRho_thetaInner_scale (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r0) (c : ℂ)
    (v : Fin (5 + 6 * m) → ℂ) (w : ComplexSpace n) :
    additiveThetaInner G (slotScale (infRhoSlots hmodel G r0) c v, w) =
      additiveThetaInner G (v, w) := by
  have hzl : slotScale (infRhoSlots hmodel G r0) c v (slotZlInv m) = v (slotZlInv m) :=
    slotScale_apply_notmem v (scalarSlot_notmem_infRho (t := slotZlInv m)
      (by show (3 : ℕ) < 5; norm_num) (by show (3 : ℕ) ≠ 4; norm_num))
  unfold additiveThetaInner
  rw [hc]
  dsimp only
  rw [hzl]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  by_cases hcond : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0
  · rw [if_pos hcond, if_pos hcond,
      slotScale_apply_notmem v (slotBlock_notmem_infRho (hmodel := hmodel) (G := G) (r0 := r0)
        (by decide) u)]
  · rw [if_neg hcond, if_neg hcond]

/-- The small arguments under the scaling: `ζ₀` and `ζ₁` are multiplied by `c`, and `ζ₂, ζ₃, ζ₄` are
unchanged. -/
private lemma infRho_smallArgs_scale (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r0)
    (c : ℂ) (v : Fin (5 + 6 * m) → ℂ) (w : ComplexSpace n) :
    additiveSmallArgs hmodel X G (slotScale (infRhoSlots hmodel G r0) c v, w) 0 =
        c * additiveSmallArgs hmodel X G (v, w) 0 ∧
    additiveSmallArgs hmodel X G (slotScale (infRhoSlots hmodel G r0) c v, w) 1 =
        c * additiveSmallArgs hmodel X G (v, w) 1 ∧
    additiveSmallArgs hmodel X G (slotScale (infRhoSlots hmodel G r0) c v, w) 2 =
        additiveSmallArgs hmodel X G (v, w) 2 ∧
    additiveSmallArgs hmodel X G (slotScale (infRhoSlots hmodel G r0) c v, w) 3 =
        additiveSmallArgs hmodel X G (v, w) 3 ∧
    additiveSmallArgs hmodel X G (slotScale (infRhoSlots hmodel G r0) c v, w) 4 =
        additiveSmallArgs hmodel X G (v, w) 4 := by
  have hθQ := infRho_thetaQ_scale hmodel G r0 c v w
  have hθq := infRho_thetaInner_scale hmodel G r0 hc c v w
  have hρ : slotScale (infRhoSlots hmodel G r0) c v (slotRho m) = c * v (slotRho m) :=
    slotScale_apply_mem v (infRhoSlots_mem_rho hmodel G r0)
  have hQ' : slotScale (infRhoSlots hmodel G r0) c v (slotHQ m) = v (slotHQ m) :=
    slotScale_apply_notmem v (scalarSlot_notmem_infRho (t := slotHQ m)
      (by show (0 : ℕ) < 5; norm_num) (by show (0 : ℕ) ≠ 4; norm_num))
  have hHq : slotScale (infRhoSlots hmodel G r0) c v (slotHq m) = v (slotHq m) :=
    slotScale_apply_notmem v (scalarSlot_notmem_infRho (t := slotHq m)
      (by show (2 : ℕ) < 5; norm_num) (by show (2 : ℕ) ≠ 4; norm_num))
  have hB1 : ∀ u : Fin m, slotScale (infRhoSlots hmodel G r0) c v (slotBlock 1 u) =
      v (slotBlock 1 u) := fun u =>
    slotScale_apply_notmem v (slotBlock_notmem_infRho (hmodel := hmodel) (G := G) (r0 := r0)
      (by decide) u)
  have hB3 : ∀ u : Fin m, slotScale (infRhoSlots hmodel G r0) c v (slotBlock 3 u) =
      v (slotBlock 3 u) := fun u =>
    slotScale_apply_notmem v (slotBlock_notmem_infRho (hmodel := hmodel) (G := G) (r0 := r0)
      (by decide) u)
  have hB4 : ∀ u : Fin m, slotScale (infRhoSlots hmodel G r0) c v (slotBlock 4 u) =
      v (slotBlock 4 u) := fun u =>
    slotScale_apply_notmem v (slotBlock_notmem_infRho (hmodel := hmodel) (G := G) (r0 := r0)
      (by decide) u)
  have hsumB5 : (∑ u : Fin m, if F.coefficient (additiveOuterLeadNode hmodel G) u -
        F.coefficient (primaryLead (G.primary r0)) u ≠ 0 then
      ((F.coefficient (additiveOuterLeadNode hmodel G) u -
        F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) *
        slotScale (infRhoSlots hmodel G r0) c v (slotBlock 5 u) else 0) =
      c * ∑ u : Fin m, if F.coefficient (additiveOuterLeadNode hmodel G) u -
        F.coefficient (primaryLead (G.primary r0)) u ≠ 0 then
      ((F.coefficient (additiveOuterLeadNode hmodel G) u -
        F.coefficient (primaryLead (G.primary r0)) u : ℝ) : ℂ) * v (slotBlock 5 u) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hcu : F.coefficient (additiveOuterLeadNode hmodel G) u -
        F.coefficient (primaryLead (G.primary r0)) u ≠ 0
    · rw [if_pos hcu, if_pos hcu, slotScale_apply_mem v (infRhoSlots_mem_block hcu)]
      ring
    · rw [if_neg hcu, if_neg hcu]
      ring
  unfold additiveSmallArgs
  rw [hc]
  dsimp only
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, hθQ, hθq, hρ, hQ', hHq,
    hB1, hB3, hB4, hsumB5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl | ring

/-! ### Exponent facts -/

private lemma inf3_inv_smul {d : ℕ} (hd : 0 < d) {ν : Space m}
    (h : 0 < exponentOfCoordinates m ((1 / (d : ℝ)) • ν)) :
    0 < exponentOfCoordinates m ν ∧ flagFirstIndex ((1 / (d : ℝ)) • ν) = flagFirstIndex ν := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcancel : (d : ℝ) • ((1 / (d : ℝ)) • ν) = ν := by
    rw [smul_smul, mul_one_div_cancel hdR.ne', one_smul]
  obtain ⟨h1, h2⟩ := smul_pos_of_pos_local hdR h
  rw [hcancel] at h1 h2
  exact ⟨h1, h2.symm⟩

private lemma inf3_exponent_pos {E : FlagChartExtension D} (P : FlagPresentation E)
    (t : Fin P.count) {u : ℕ} (hu : u < m) (h : flagFirstIndex (P.exponent t) = u) :
    0 < P.exponent t ⟨u, hu⟩ := by
  have hf := flagFirstIndex_pos_local (P.exponent_positive t)
  have hfin : (⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos_local (P.exponent_positive t)⟩ :
      Fin m) = ⟨u, hu⟩ := Fin.ext h
  simpa [hfin] using hf

/-! ### The infinite-anchor term -/

/-- The factor of one term of the infinite-anchor inner function that does not contain the clock
factor: the prefactor times the infinite jet with the small arguments `ζ₀ ^ κ₀ ζ₁ ^ κ₁`. -/
private lemma inf3_polydisc {p : ℕ} (W : Set ((Fin p → ℂ) × (ℂ × ComplexSpace n)))
    (hW : IsOpen W) {y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)} (hy₀ : y₀ ∈ W) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : Fin p → ℂ, ‖v‖ ≤ ρ → (y₀.1 + v, y₀.2) ∈ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW y₀ hy₀
  refine ⟨ε / 2, by linarith, fun v hv => hball ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
  refine ⟨?_, hε⟩
  rw [dist_eq_norm, add_sub_cancel_left]
  linarith
private lemma slotScale_add_vec {p : ℕ} (S : Finset (Fin p)) (c : ℂ) (v w : Fin p → ℂ) :
    slotScale S c (v + w) = slotScale S c v + slotScale S c w := by
  funext t
  simp only [slotScale, Pi.add_apply]
  split_ifs <;> ring

private lemma slotScale_smul_vec {p : ℕ} (S : Finset (Fin p)) (c r : ℂ) (v : Fin p → ℂ) :
    slotScale S c (r • v) = r • slotScale S c v := by
  funext t
  simp only [slotScale, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private lemma slotScale_inv_cancel_left {p : ℕ} (S : Finset (Fin p)) {c : ℂ} (hc : c ≠ 0)
    (v : Fin p → ℂ) : slotScale S c⁻¹ (slotScale S c v) = v := by
  funext t
  by_cases h : t ∈ S <;> simp [slotScale, h, inv_mul_cancel_left₀ hc]

private lemma slotScale_inv_cancel_right {p : ℕ} (S : Finset (Fin p)) {c : ℂ} (hc : c ≠ 0)
    (v : Fin p → ℂ) : slotScale S c (slotScale S c⁻¹ v) = v := by
  funext t
  by_cases h : t ∈ S <;> simp [slotScale, h, mul_inv_cancel_left₀ hc]

/-- Scaling the slots of `S` by a nonzero `c` is a continuous linear automorphism of the
small-argument space, which fixes the first factor on the slots where it vanishes. -/
private lemma exists_slotScale_linearEquiv {p n : ℕ} (S : Finset (Fin p)) {c : ℂ} (hc : c ≠ 0) :
    ∃ L : ((Fin p → ℂ) × (ℂ × ComplexSpace n)) ≃L[ℂ] ((Fin p → ℂ) × (ℂ × ComplexSpace n)),
      ∀ x, L x = (slotScale S c x.1, x.2) := by
  let e : ((Fin p → ℂ) × (ℂ × ComplexSpace n)) ≃ₗ[ℂ] ((Fin p → ℂ) × (ℂ × ComplexSpace n)) :=
    { toFun := fun x => (slotScale S c x.1, x.2)
      invFun := fun x => (slotScale S c⁻¹ x.1, x.2)
      map_add' := fun x y => by simp [slotScale_add_vec]
      map_smul' := fun r x => by simp [slotScale_smul_vec]
      left_inv := fun x => by simp [slotScale_inv_cancel_left S hc]
      right_inv := fun x => by simp [slotScale_inv_cancel_right S hc] }
  exact ⟨e.toContinuousLinearEquiv, fun x => rfl⟩

private lemma slotScale_fix_of_vanish {p : ℕ} (S : Finset (Fin p)) (c : ℂ) (v : Fin p → ℂ)
    (hv : ∀ t ∈ S, v t = 0) : slotScale S c v = v := by
  funext t
  by_cases h : t ∈ S
  · simp [slotScale, h, hv t h]
  · simp [slotScale, h]

private lemma slotScale_add_of_vanish {p : ℕ} (S : Finset (Fin p)) (c : ℂ) {a : Fin p → ℂ}
    (ha : ∀ t ∈ S, a t = 0) (v : Fin p → ℂ) :
    slotScale S c (a + v) = a + slotScale S c v := by
  funext t
  by_cases h : t ∈ S
  · simp [slotScale, h, ha t h]
  · simp [slotScale, h]

private lemma norm_slotScale_le_of_le_one {p : ℕ} (S : Finset (Fin p)) {c : ℂ} (hc : ‖c‖ ≤ 1)
    (v : Fin p → ℂ) : ‖slotScale S c v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun t => ?_
  by_cases h : t ∈ S
  · have hval : slotScale S c v t = c * v t := by simp [slotScale, h]
    rw [hval, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (norm_le_pi_norm v t)
  · have hval : slotScale S c v t = v t := by simp [slotScale, h]
    rw [hval]
    exact norm_le_pi_norm v t

private lemma slotScale_single_scalar {p : ℕ} (S : Finset (Fin p)) (c : ℂ) (t : Fin p) :
    slotScale S c (Pi.single t 1) = (if t ∈ S then c else 1) • Pi.single t 1 := by
  funext s
  by_cases hs : s = t
  · rw [hs]
    by_cases h : t ∈ S <;> simp [slotScale, h]
  · simp [slotScale, hs]

/-- The product of the scaling factors over the directions of a multi-index is `c` raised to the
total weight of the slots of `S`. -/
private lemma prod_slotScale_multiIndexList {p : ℕ} (S : Finset (Fin p)) (c : ℂ) (β : Fin p → ℕ) :
    ∏ i : Fin (multiIndexList β).length,
      (if (multiIndexList β).get i ∈ S then c else 1) = c ^ (∑ t ∈ S, β t) := by
  have hlist : ∏ i : Fin (multiIndexList β).length,
      (if (multiIndexList β).get i ∈ S then c else 1) =
        ((multiIndexList β).map (fun t => if t ∈ S then c else 1)).prod := by
    rw [← Fin.prod_ofFn]
    congr 1
    conv_rhs => rw [← List.ofFn_get (multiIndexList β)]
    rw [List.map_ofFn]
    rfl
  rw [hlist]
  simp only [multiIndexList, List.flatMap, List.map_flatten, List.prod_flatten, List.map_map,
    Function.comp_def, List.map_replicate, List.prod_replicate]
  rw [← Fin.prod_univ_def]
  have hpow : ∀ a : Fin p, (if a ∈ S then c else 1) ^ β a = c ^ (if a ∈ S then β a else 0) := by
    intro a
    split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun a _ => hpow a), Finset.prod_pow_eq_pow_sum, Finset.sum_ite_mem,
    Finset.univ_inter]

/-- Taylor coefficients transform under the slot scaling `L_c` by `c` raised to the `S`-weight of
the multi-index: `smallTaylorCoeffParam (f ∘ L_c) y₀ β = c ^ (∑ t ∈ S, β t) * smallTaylorCoeffParam f y₀ β`
whenever the first factor of `y₀` vanishes on `S` and `c ≠ 0`.

Proof: the chain rule for a linear equivalence (`ContinuousLinearEquiv.iteratedFDerivWithin_comp_right`)
fixes `y₀`; evaluating the iterated derivative at the coordinate directions gives a multilinear
map applied to the directions scaled by `c` on `S`, and `ContinuousMultilinearMap.map_smul_univ`
extracts the product of the scalars. -/
private lemma smallTaylorCoeffParam_slotScale_comp {p n : ℕ}
    (f : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ) (S : Finset (Fin p)) {c : ℂ} (hc : c ≠ 0)
    (y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (hy₀ : ∀ t ∈ S, y₀.1 t = 0) (β : Fin p → ℕ) :
    smallTaylorCoeffParam (fun z => f (slotScale S c z.1, z.2)) y₀ β =
      c ^ (∑ t ∈ S, β t) * smallTaylorCoeffParam f y₀ β := by
  obtain ⟨L, hL⟩ := exists_slotScale_linearEquiv (n := n) S hc
  have hfun : (fun z => f (slotScale S c z.1, z.2)) = fun z => f (L z) := by
    funext z
    rw [hL]
  have hLy₀ : L y₀ = y₀ := by
    rw [hL]
    exact Prod.ext (slotScale_fix_of_vanish S c y₀.1 hy₀) rfl
  have hcomp := L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (L y₀))
    (multiIndexList β).length
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at hcomp
  rw [hLy₀] at hcomp
  have hL1 : iteratedFDeriv ℂ (multiIndexList β).length (fun y => f (L y)) y₀ =
      (iteratedFDeriv ℂ (multiIndexList β).length f y₀).compContinuousLinearMap
        fun _ => (L : ((Fin p → ℂ) × (ℂ × ComplexSpace n)) →L[ℂ]
          ((Fin p → ℂ) × (ℂ × ComplexSpace n))) :=
    hcomp
  have hLdir : ∀ t : Fin p,
      L ((Pi.single t 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n)) =
        (if t ∈ S then c else 1) • ((Pi.single t 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n)) := by
    intro t
    rw [hL]
    by_cases h : t ∈ S <;> simp [slotScale_single_scalar, h]
  have hLv : ∀ r : Fin (multiIndexList β).length,
      L ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n)) =
        (if (multiIndexList β).get r ∈ S then c else 1) •
          ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n)) :=
    fun r => hLdir _
  have hval : iteratedFDeriv ℂ (multiIndexList β).length (fun y => f (L y)) y₀
      (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n))) =
      c ^ (∑ t ∈ S, β t) * iteratedFDeriv ℂ (multiIndexList β).length f y₀
        (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n))) := by
    calc iteratedFDeriv ℂ (multiIndexList β).length (fun y => f (L y)) y₀
          (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n)))
        = (iteratedFDeriv ℂ (multiIndexList β).length f y₀)
            (fun r => L ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ),
              (0 : ℂ × ComplexSpace n))) := by
          rw [hL1]
          rfl
      _ = (iteratedFDeriv ℂ (multiIndexList β).length f y₀)
            (fun r => (if (multiIndexList β).get r ∈ S then c else 1) •
              ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n))) := by
          simp only [hLv]
      _ = (∏ r : Fin (multiIndexList β).length,
            (if (multiIndexList β).get r ∈ S then c else 1)) *
          (iteratedFDeriv ℂ (multiIndexList β).length f y₀)
            (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n))) := by
          exact (ContinuousMultilinearMap.map_smul_univ _ _ _).trans (smul_eq_mul _ _)
      _ = c ^ (∑ t ∈ S, β t) * iteratedFDeriv ℂ (multiIndexList β).length f y₀
            (fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ℂ × ComplexSpace n))) := by
          rw [prod_slotScale_multiIndexList S c β]
  rw [hfun]
  unfold smallTaylorCoeffParam
  rw [hval, mul_div_assoc]

/-- If a kernel is analytic on a polydisc about a point where the slots `S` vanish, and after scaling the
slots `S` by `c` (`‖c‖ ≤ 1`) it is at most `C ‖c‖^N` on that polydisc, then its Taylor coefficients of
multi-indices of total degree below `N` on `S` vanish.

Proof sketch: for `c ≠ 0` let `L_c` be the linear equivalence of `slotScale S c` on the slot factor
(`exists_slotScale_equiv`, `TaylorHomogeneous.lean`); since `y₀.1` vanishes on `S`, `L_c y₀ = y₀`, and as in
the proof of `smallTaylorCoeffParam_eq_zero_of_homogeneous` (`ContinuousLinearEquiv.iteratedFDerivWithin_comp_right`)
`smallTaylorCoeffParam (f ∘ L_c) y₀ β = c ^ (Σ_{t ∈ S} β t) * smallTaylorCoeffParam f y₀ β`. The function `f ∘ L_c`
is analytic on the polydisc of radius `ρ` (`L_c` maps it into the polydisc of `f`, `‖c‖ ≤ 1`) and bounded by
`C ‖c‖^N` there (`hbd`), so `norm_smallTaylorCoeffParam_le` (`PrefixBallCauchy.lean:178`, all slots early) gives
`‖c‖^(Σ_S β) ‖smallTaylorCoeffParam f y₀ β‖ ≤ C ‖c‖^N (|β| + 1)^|β| / ρ^|β|`. Divide by `‖c‖^(Σ_S β)`
(`0 < ‖c‖ ≤ 1`, `Σ_S β < N`) and let `c → 0` (`c := ε` real, `ε → 0⁺`): the coefficient is `0`.
Source: `06-additive.tex:1385–1420`. -/
private theorem rt_smallTaylorCoeffParam_eq_zero_of_scaling_bound {p : ℕ}
    (f : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ) (S : Finset (Fin p)) (N : ℕ)
    (y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (hy₀ : ∀ t ∈ S, y₀.1 t = 0) {ρ C : ℝ} (hρ : 0 < ρ)
    (han : ∀ v : Fin p → ℂ, ‖v‖ ≤ ρ → AnalyticAt ℂ f (y₀.1 + v, y₀.2))
    (hbd : ∀ c : ℂ, ‖c‖ ≤ 1 → ∀ v : Fin p → ℂ, ‖v‖ ≤ ρ →
      ‖f (slotScale S c (y₀.1 + v), y₀.2)‖ ≤ C * ‖c‖ ^ N)
    (β : Fin p → ℕ) (hβ : ∑ t ∈ S, β t < N) :
    smallTaylorCoeffParam f y₀ β = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = (∑ t ∈ S, β t) + k := ⟨N - ∑ t ∈ S, β t, by omega⟩
  have hk : k ≠ 0 := by omega
  -- For `0 < ‖c‖ ≤ 1` the coefficient is bounded by `B ‖c‖ ^ k`, with `B` independent of `c`.
  have hkey : ∀ c : ℂ, c ≠ 0 → ‖c‖ ≤ 1 →
      ‖smallTaylorCoeffParam f y₀ β‖ ≤
        C * ((∑ t, (β t : ℝ)) + 1) ^ (∑ t, β t) / ρ ^ (∑ t, β t) * ‖c‖ ^ k := by
    intro c hc hc1
    have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    have hanal : ∀ v : Fin p → ℂ, ‖v‖ ≤ ρ →
        AnalyticAt ℂ (fun z : (Fin p → ℂ) × (ℂ × ComplexSpace n) => f (slotScale S c z.1, z.2))
          (y₀.1 + v, y₀.2) := by
      intro v hv
      obtain ⟨L, hL⟩ := exists_slotScale_linearEquiv (n := n) S hc
      have hfun : (fun z : (Fin p → ℂ) × (ℂ × ComplexSpace n) => f (slotScale S c z.1, z.2)) =
          fun z => f (L z) := by
        funext z
        rw [hL]
      have hpt : L (y₀.1 + v, y₀.2) = (y₀.1 + slotScale S c v, y₀.2) := by
        rw [hL]
        exact Prod.ext (slotScale_add_of_vanish S c hy₀ v) rfl
      have hfL : AnalyticAt ℂ f (L (y₀.1 + v, y₀.2)) := by
        rw [hpt]
        exact han _ ((norm_slotScale_le_of_le_one S hc1 v).trans hv)
      rw [hfun]
      exact AnalyticAt.comp hfL (L.toContinuousLinearMap.analyticAt _)
    have hcoef := norm_smallTaylorCoeffParam_le
      (fun z : (Fin p → ℂ) × (ℂ × ComplexSpace n) => f (slotScale S c z.1, z.2)) y₀
      (fun _ => True) hρ (fun v _ hv => hanal v hv) (fun v _ hv => hbd c hc1 v hv) β
      (fun t ht => absurd trivial ht)
    rw [smallTaylorCoeffParam_slotScale_comp f S hc y₀ hy₀ β, norm_mul, norm_pow] at hcoef
    refine le_of_mul_le_mul_left (hcoef.trans (le_of_eq ?_)) (pow_pos hpos (∑ t ∈ S, β t))
    rw [pow_add]
    ring
  -- Let `‖c‖ = ε → 0⁺`: the coefficient is at most `B ε ^ k` with `k ≠ 0`, hence zero.
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      ‖smallTaylorCoeffParam f y₀ β‖ ≤
        C * ((∑ t, (β t : ℝ)) + 1) ^ (∑ t, β t) / ρ ^ (∑ t, β t) * ε ^ k := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    have hε0 : (0 : ℝ) < ε := hε.1
    have h := hkey (ε : ℂ) (by exact_mod_cast hε0.ne') (by
      rw [Complex.norm_real, Real.norm_of_nonneg hε0.le]
      exact hε.2.le)
    rwa [Complex.norm_real, Real.norm_of_nonneg hε0.le] at h
  have hlim : Tendsto
      (fun ε : ℝ => C * ((∑ t, (β t : ℝ)) + 1) ^ (∑ t, β t) / ρ ^ (∑ t, β t) * ε ^ k)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) := by
    have h0 : Tendsto
        (fun ε : ℝ => C * ((∑ t, (β t : ℝ)) + 1) ^ (∑ t, β t) / ρ ^ (∑ t, β t) * ε ^ k)
        (nhds 0)
        (nhds (C * ((∑ t, (β t : ℝ)) + 1) ^ (∑ t, β t) / ρ ^ (∑ t, β t) * 0 ^ k)) :=
      (continuous_const.mul (continuous_pow k)).tendsto 0
    rw [zero_pow hk, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hle : ‖smallTaylorCoeffParam f y₀ β‖ ≤ 0 := ge_of_tendsto hlim hev
  exact norm_le_zero_iff.mp hle

private theorem chargeMonomial_chargeTail_fin3 (ζ : Fin 5 → ℂ) (κ : Fin 3 → ℕ) :
    chargeMonomial (chargeTail ζ) κ = ζ 2 ^ κ 0 * ζ 3 ^ κ 1 * ζ 4 ^ κ 2 := by
  simp [chargeMonomial, chargeTail, Fin.prod_univ_three]

/-- The charge series in the three tail arguments, with the two outer degrees `κ0, κ1` fixed, is
holomorphic on the wide room. Its terms are analytic, bounded on the wide room by a constant times
`(1/2)^|κ'|`, and summable, so the sum is analytic by `analyticOnNhd_tsum_of_bound`.
Source: `06-additive.tex:1385–1420`. -/
private theorem analyticOnNhd_tailChargeSeries_fixedOuter (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (jQ jq κ0 κ1 : ℕ) :
    let U : Set ((Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) :=
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G}
    AnalyticOnNhd ℂ
      (fun y => chargeSeries
        (fun κ' : Fin 3 → ℕ =>
          X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] (chartBoundedOrd G y.2.2))
        (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)))) U := by
  intro U
  have hU : IsOpen U := by
    have hproj : Continuous
        (fun y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => (y.1, y.2.2)) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    exact (isOpen_additiveGeomRoom_aux hmodel X G (1 / 8) X.radius (by norm_num)).preimage hproj
  obtain ⟨Gconst, hGpos, hfb⟩ := X.formal_bound word sign n' π
  have hr : 0 < X.radius := X.radius_positive
  have hrne : X.radius ≠ 0 := hr.ne'
  have hex : Nonempty ((Fin 3 → ℕ) ≃ ℕ) := ⟨equivFinPosNat 2⟩
  let e := (Classical.choice hex).symm
  let term : (Fin 3 → ℕ) → ((Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) → ℂ := fun κ' y =>
    X.formal word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] (chartBoundedOrd G y.2.2) *
      chargeMonomial (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) κ'
  have hterm_an : ∀ κ' : Fin 3 → ℕ, AnalyticOnNhd ℂ (term κ') U := by
    intro κ' y hy
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hroom : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
    have hbnd : AnalyticAt ℂ
        (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
          chartBoundedOrd G z.2.2) y :=
      analyticAt_comp_of (analyticAt_proj22_local y)
        (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
    have hformal_at := analyticAt_comp_of hbnd
      (X.formal_analytic word sign n' π jQ jq ![κ0, κ1, κ' 0, κ' 1, κ' 2] _ hroom)
    have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
      (analyticAt_additiveSmallArgs hmodel X G hy.1
        (lt_trans hy.2.1 (by norm_num)) (lt_trans hy.2.2.1 (by norm_num)))
    have hmon : AnalyticAt ℂ
        (fun z => chargeMonomial (chargeTail (additiveSmallArgs hmodel X G (z.1, z.2.2))) κ') y := by
      simp only [chargeMonomial_chargeTail_fin3]
      exact (((analyticAt_pi_iff.mp hargs 2).pow (κ' 0)).mul
        ((analyticAt_pi_iff.mp hargs 3).pow (κ' 1))).mul
        ((analyticAt_pi_iff.mp hargs 4).pow (κ' 2))
    exact hformal_at.mul hmon
  have hsum_u : Summable (fun d : ℕ =>
      Gconst ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * X.radius) ^ (κ0 + κ1) *
        (1 / 2 : ℝ) ^ (∑ idx, e d idx)) :=
    (e.summable_iff.mpr (summable_half_pow_sum 3)).mul_left _
  have hterm_bd : ∀ d : ℕ, ∀ y ∈ U,
      ‖term (e d) y‖ ≤ Gconst ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
          (2 * X.radius) ^ (κ0 + κ1) * (1 / 2 : ℝ) ^ (∑ idx, e d idx) := by
    intro d y hy
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hroom : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
    have hball : additiveSmallArgs hmodel X G (y.1, y.2.2) ∈ Metric.ball 0 X.radius := hy.2.2.2
    rw [Metric.mem_ball, dist_zero_right] at hball
    have hc : ∀ j : Fin 5, ‖additiveSmallArgs hmodel X G (y.1, y.2.2) j‖ ≤ X.radius :=
      fun j => (norm_le_pi_norm _ j).trans hball.le
    have h1 := hfb jQ jq ![κ0, κ1, e d 0, e d 1, e d 2] _ hroom
    have hκ : ∑ i : Fin 5, (![κ0, κ1, e d 0, e d 1, e d 2] : Fin 5 → ℕ) i =
        κ0 + κ1 + ∑ idx, e d idx := by
      simp [Fin.sum_univ_five, Fin.sum_univ_three, add_assoc]
    rw [hκ] at h1
    have h2 : ‖chargeMonomial (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) (e d)‖ ≤
        X.radius ^ (∑ idx, e d idx) := by
      rw [chargeMonomial_chargeTail_fin3, Fin.sum_univ_three, norm_mul, norm_mul, norm_pow,
        norm_pow, norm_pow, pow_add, pow_add]
      gcongr <;> exact hc _
    calc ‖term (e d) y‖
        = ‖X.formal word sign n' π jQ jq ![κ0, κ1, e d 0, e d 1, e d 2] (chartBoundedOrd G y.2.2)‖ *
            ‖chargeMonomial (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) (e d)‖ :=
          norm_mul _ _
      _ ≤ Gconst ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (κ0 + κ1 + ∑ idx, e d idx) * X.radius ^ (∑ idx, e d idx) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = Gconst ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * X.radius) ^ (κ0 + κ1) * (1 / 2 : ℝ) ^ (∑ idx, e d idx) := by
          rw [pow_add (2 * X.radius) (κ0 + κ1) (∑ idx, e d idx)]
          have h12 : (1 / 2 : ℝ) ^ (∑ idx, e d idx) =
              X.radius ^ (∑ idx, e d idx) / (2 * X.radius) ^ (∑ idx, e d idx) := by
            rw [← div_pow]
            congr 1
            field_simp
          rw [h12]
          field_simp
  have han_nat := analyticOnNhd_tsum_of_bound hU (fun d => hterm_an (e d)) hsum_u hterm_bd
  refine han_nat.congr hU fun y _ => ?_
  unfold chargeSeries
  exact e.tsum_eq (fun κ => term κ y)

/-- The profile-truncated formal kernel of a primary inner clock is holomorphic where its small arguments lie
in the wide room.

Proof sketch: as `analyticOnNhd_additivePrefix_innerFormalKernel_wideRoom` (`P4Kernel.lean`):
`analyticAt_largePrefactorUnit`, `analyticAt_invClockQ`, `analyticAt_invClockInner`, the small arguments by
`analyticAt_additiveSmallArgs` (`PrefixShiftsBase.lean`) and their powers; the charge series over `Fin 3 → ℕ`
of `κ' ↦ X.formal … ![κ0, κ1, κ' 0, κ' 1, κ' 2] (chartBoundedOrd G y.2.2)` at `chargeTail` of the small arguments
as in the proof of `analyticOnNhd_formalSeries` (`PrefixShiftsBase.lean:2166`) with `Fin 3` in place of `Fin 5`:
termwise analytic (`X.formal_analytic`, `chartBoundedOrd` analytic), bounded by
`G^(jQ+jq+1) jQ! jq! (2 X.radius)^(-(κ0+κ1)) (1/2)^|κ'|` (`X.formal_bound`, `‖chargeTail ζ‖ ≤ ‖ζ‖ < X.radius` on
the wide room), summable (`summable_half_pow_sum 3` through an equivalence `(Fin 3 → ℕ) ≃ ℕ`), then
`analyticOnNhd_tsum_of_bound`. Source: `06-additive.tex:1385–1420`. -/
private theorem rt_analyticOnNhd_infiniteFormalKernel (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp B : ℕ) (p : ℤ) :
    AnalyticOnNhd ℂ (additiveInfiniteFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p)
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} := by
  intro y hy
  have hy' : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G := hy
  unfold additiveInfiniteFormalKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy').mul
    (Finset.analyticAt_fun_sum _ fun jQ _ => Finset.analyticAt_fun_sum _ fun jq _ =>
      Finset.analyticAt_fun_sum _ fun κ0 _ => Finset.analyticAt_fun_sum _ fun κ1 _ => ?_)
  have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveSmallArgs hmodel X G hy'.1
      (lt_trans hy'.2.1 (by norm_num)) (lt_trans hy'.2.2.1 (by norm_num)))
  have h1 := analyticOnNhd_tailChargeSeries_fixedOuter hmodel X G word sign n' π jQ jq κ0 κ1 y hy'
  have h2 := (analyticAt_pi_iff.mp hargs 0).pow κ0
  have h3 := (analyticAt_pi_iff.mp hargs 1).pow κ1
  have h4 := (analyticAt_invClockQ hmodel X G hy').pow jQ
  have h5 := (analyticAt_invClockInner hmodel X G hy').pow jq
  exact ((((h1.mul h2).mul h3).mul h4).mul h5)

/-! ### Splitting a charge series at its two outer degrees -/

/-- Reindexing of five-index multi-indices as the two outer degrees and the three remaining degrees. -/
private def rtEquiv5 : (Fin 5 → ℕ) ≃ ℕ × ℕ × (Fin 3 → ℕ) where
  toFun κ := (κ 0, κ 1, ![κ 2, κ 3, κ 4])
  invFun p := ![p.1, p.2.1, p.2.2 0, p.2.2 1, p.2.2 2]
  left_inv κ := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    obtain ⟨k0, k1, κ'⟩ := p
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    fin_cases i <;> rfl

private theorem rt_chargeMonomial_split (z : Fin 5 → ℂ) (k0 k1 : ℕ) (κ' : Fin 3 → ℕ) :
    chargeMonomial z ![k0, k1, κ' 0, κ' 1, κ' 2] =
      z 0 ^ k0 * z 1 ^ k1 * chargeMonomial (chargeTail z) κ' := by
  simp [chargeMonomial, chargeTail, Fin.prod_univ_five, Fin.prod_univ_three, mul_assoc]

/-- The vector with its two outer entries multiplied by `c`. -/
private def rtScaleVec (c : ℂ) (u : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![c * u 0, c * u 1, u 2, u 3, u 4]

private theorem rt_chargeMonomial_scaleVec (c : ℂ) (u : Fin 5 → ℂ) (κ : Fin 5 → ℕ) :
    chargeMonomial (rtScaleVec c u) κ = c ^ (κ 0 + κ 1) * chargeMonomial u κ := by
  simp [chargeMonomial, rtScaleVec, Fin.prod_univ_five, mul_pow, pow_add] <;> ring

private theorem rt_norm_chargeMonomial_le (u : Fin 5 → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hu : ∀ i, ‖u i‖ ≤ R) (κ : Fin 5 → ℕ) :
    ‖chargeMonomial u κ‖ ≤ R ^ (∑ i, κ i) := by
  unfold chargeMonomial
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hu i) _

/-- A single term of the tail: the bound of the formal coefficient, times the scaled monomial. -/
private theorem rt_tail_term_bound (g : (Fin 5 → ℕ) → ℂ) {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hg : ∀ κ : Fin 5 → ℕ, ‖g κ‖ ≤ A / (2 * R) ^ (∑ i, κ i))
    (u : Fin 5 → ℂ) (hu : ∀ i, ‖u i‖ ≤ R) (c : ℂ) (κ : Fin 5 → ℕ) :
    ‖g κ * chargeMonomial (rtScaleVec c u) κ‖ ≤
      A * (1 / 2) ^ (∑ i, κ i) * ‖c‖ ^ (κ 0 + κ 1) := by
  have hRne : R ≠ 0 := hR.ne'
  rw [rt_chargeMonomial_scaleVec, norm_mul, norm_mul, norm_pow]
  have hm := rt_norm_chargeMonomial_le u hR.le hu κ
  have hA2 : 0 ≤ A / (2 * R) ^ (∑ i, κ i) := div_nonneg hA (pow_nonneg (by linarith) _)
  calc ‖g κ‖ * (‖c‖ ^ (κ 0 + κ 1) * ‖chargeMonomial u κ‖)
      ≤ A / (2 * R) ^ (∑ i, κ i) * (‖c‖ ^ (κ 0 + κ 1) * R ^ (∑ i, κ i)) :=
        mul_le_mul (hg κ) (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity) hA2
    _ = A * (1 / 2) ^ (∑ i, κ i) * ‖c‖ ^ (κ 0 + κ 1) := by
        rw [mul_pow, one_div, inv_pow]
        field_simp

/-- The tail `κ0 ≥ B or κ1 ≥ B` of the scaled charge series is at most `A ‖c‖^B` times a fixed majorant. -/
private theorem rt_tail_sum_bound (B : ℕ) (g : (Fin 5 → ℕ) → ℂ) {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hg : ∀ κ : Fin 5 → ℕ, ‖g κ‖ ≤ A / (2 * R) ^ (∑ i, κ i))
    (u : Fin 5 → ℂ) (hu : ∀ i, ‖u i‖ ≤ R) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    Summable (fun κ : Fin 5 → ℕ => g κ * chargeMonomial (rtScaleVec c u) κ) ∧
      ‖∑' κ : Fin 5 → ℕ, (if κ 0 < B ∧ κ 1 < B then 0 else g κ * chargeMonomial (rtScaleVec c u) κ)‖ ≤
        A * (∑' κ : Fin 5 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i)) * ‖c‖ ^ B := by
  have hgeo : Summable (fun κ : Fin 5 → ℕ => (1 / 2 : ℝ) ^ (∑ i, κ i)) := summable_half_pow_sum 5
  have hmaj : Summable (fun κ : Fin 5 → ℕ => A * (1 / 2 : ℝ) ^ (∑ i, κ i)) := hgeo.mul_left A
  have hsum : Summable (fun κ : Fin 5 → ℕ => g κ * chargeMonomial (rtScaleVec c u) κ) := by
    refine Summable.of_norm_bounded hmaj fun κ => ?_
    refine (rt_tail_term_bound g hA hR hg u hu c κ).trans ?_
    have hc' : ‖c‖ ^ (κ 0 + κ 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hc
    have hnn : 0 ≤ A * (1 / 2 : ℝ) ^ (∑ i, κ i) := mul_nonneg hA (by positivity)
    calc A * (1 / 2) ^ (∑ i, κ i) * ‖c‖ ^ (κ 0 + κ 1)
        ≤ A * (1 / 2) ^ (∑ i, κ i) * 1 := mul_le_mul_of_nonneg_left hc' hnn
      _ = A * (1 / 2) ^ (∑ i, κ i) := mul_one _
  refine ⟨hsum, ?_⟩
  have hbound : ∀ κ : Fin 5 → ℕ,
      ‖(if κ 0 < B ∧ κ 1 < B then 0 else g κ * chargeMonomial (rtScaleVec c u) κ)‖ ≤
        A * (1 / 2 : ℝ) ^ (∑ i, κ i) * ‖c‖ ^ B := by
    intro κ
    have hnn : 0 ≤ A * (1 / 2 : ℝ) ^ (∑ i, κ i) := mul_nonneg hA (by positivity)
    split_ifs with h
    · rw [norm_zero]
      exact mul_nonneg hnn (by positivity)
    · have hB : B ≤ κ 0 + κ 1 := by
        by_contra hlt
        push_neg at hlt
        exact h ⟨by omega, by omega⟩
      refine (rt_tail_term_bound g hA hR hg u hu c κ).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg c) hc hB) hnn
  have hsumnorm : Summable (fun κ : Fin 5 → ℕ =>
      ‖(if κ 0 < B ∧ κ 1 < B then 0 else g κ * chargeMonomial (rtScaleVec c u) κ)‖) :=
    Summable.of_nonneg_of_le (fun κ => norm_nonneg _) hbound (hmaj.mul_right (‖c‖ ^ B))
  refine (norm_tsum_le_tsum_norm hsumnorm).trans ?_
  refine (Summable.tsum_le_tsum hbound hsumnorm (hmaj.mul_right _)).trans_eq ?_
  rw [tsum_mul_right, tsum_mul_left]

/-- Removing the part of a summable series with both outer degrees below `B`, and identifying that part
with the finite sum over the two outer degrees of the remaining series. -/
private theorem rt_tsum_sub_tail (B : ℕ) (h : (Fin 5 → ℕ) → ℂ) (hh : Summable h) :
    ∑' κ, h κ - ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
      ∑' κ' : Fin 3 → ℕ, h ![κ0, κ1, κ' 0, κ' 1, κ' 2] =
    ∑' κ, (if κ 0 < B ∧ κ 1 < B then 0 else h κ) := by
  have hn : Summable (fun κ => ‖h κ‖) := summable_norm_iff.mpr hh
  have hI : Summable (fun κ : Fin 5 → ℕ => if κ 0 < B ∧ κ 1 < B then h κ else 0) :=
    Summable.of_norm_bounded hn fun κ => by split_ifs <;> simp
  have hJ : Summable (fun κ : Fin 5 → ℕ => if κ 0 < B ∧ κ 1 < B then 0 else h κ) :=
    Summable.of_norm_bounded hn fun κ => by split_ifs <;> simp
  have hsplit : ∑' κ, h κ = ∑' κ, (if κ 0 < B ∧ κ 1 < B then h κ else 0) +
      ∑' κ, (if κ 0 < B ∧ κ 1 < B then 0 else h κ) := by
    rw [← hI.tsum_add hJ]
    refine tsum_congr fun κ => ?_
    split_ifs <;> simp
  set F : ℕ × ℕ × (Fin 3 → ℕ) → ℂ :=
    fun p => if p.1 < B ∧ p.2.1 < B then h (rtEquiv5.symm p) else 0 with hF
  have hFe : ∀ κ : Fin 5 → ℕ, F (rtEquiv5 κ) = if κ 0 < B ∧ κ 1 < B then h κ else 0 := by
    intro κ
    simp only [hF]
    rw [Equiv.symm_apply_apply]
    rfl
  have hFs : Summable F := by
    have h1 : Summable (fun κ : Fin 5 → ℕ => F (rtEquiv5 κ)) := by
      have hfun : (fun κ : Fin 5 → ℕ => F (rtEquiv5 κ)) =
          fun κ => if κ 0 < B ∧ κ 1 < B then h κ else 0 := funext hFe
      rw [hfun]
      exact hI
    exact rtEquiv5.summable_iff.mp h1
  have hG0 : ∀ k0 ∉ Finset.range B, ∑' k1, ∑' κ', F (k0, k1, κ') = 0 := by
    intro k0 hk0
    have hk0' : ¬ k0 < B := by simpa using hk0
    have hz : ∀ k1 κ', F (k0, k1, κ') = 0 := by
      intro k1 κ'
      simp [hF, hk0']
    simp [hz]
  have hG1 : ∀ k0 k1, k1 ∉ Finset.range B → ∑' κ', F (k0, k1, κ') = 0 := by
    intro k0 k1 hk1
    have hk1' : ¬ k1 < B := by simpa using hk1
    have hz : ∀ κ', F (k0, k1, κ') = 0 := by
      intro κ'
      simp [hF, hk1']
    simp [hz]
  have hreidx : ∑' κ : Fin 5 → ℕ, (if κ 0 < B ∧ κ 1 < B then h κ else 0) =
      ∑ k0 ∈ Finset.range B, ∑ k1 ∈ Finset.range B,
        ∑' κ' : Fin 3 → ℕ, h ![k0, k1, κ' 0, κ' 1, κ' 2] := by
    have e1 : ∑' κ : Fin 5 → ℕ, (if κ 0 < B ∧ κ 1 < B then h κ else 0) = ∑' p, F p := by
      rw [← rtEquiv5.tsum_eq F]
      exact tsum_congr fun κ => (hFe κ).symm
    have e2 : ∑' p, F p = ∑' k0, ∑' k1, ∑' κ', F (k0, k1, κ') := by
      rw [hFs.tsum_prod' fun k0 => hFs.prod_factor k0]
      refine tsum_congr fun k0 => ?_
      rw [(hFs.prod_factor k0).tsum_prod' fun k1 => (hFs.prod_factor k0).prod_factor k1]
    rw [e1, e2, tsum_eq_sum (s := Finset.range B) fun k0 hk0 => hG0 k0 hk0]
    refine Finset.sum_congr rfl fun k0 hk0 => ?_
    rw [tsum_eq_sum (s := Finset.range B) fun k1 hk1 => hG1 k0 k1 hk1]
    refine Finset.sum_congr rfl fun k1 hk1 => ?_
    refine tsum_congr fun κ' => ?_
    have hk0' : k0 < B := Finset.mem_range.mp hk0
    have hk1' : k1 < B := Finset.mem_range.mp hk1
    simp only [hF]
    rw [if_pos ⟨hk0', hk1'⟩]
    rfl
  rw [hsplit, hreidx]
  ring

/-- One charge-series difference: the series at the scaled arguments minus its two-outer-degree
truncation is at most `A S ‖c‖^B`, with `S` the sum of the geometric majorant. -/
private theorem rt_Phi_bound (B : ℕ) (g : (Fin 5 → ℕ) → ℂ) {A R : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hg : ∀ κ : Fin 5 → ℕ, ‖g κ‖ ≤ A / (2 * R) ^ (∑ i, κ i))
    (u : Fin 5 → ℂ) (hu : ∀ i, ‖u i‖ ≤ R) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ‖chargeSeries g (rtScaleVec c u) -
        ∑ k0 ∈ Finset.range B, ∑ k1 ∈ Finset.range B,
          chargeSeries (fun κ' : Fin 3 → ℕ => g ![k0, k1, κ' 0, κ' 1, κ' 2])
              (chargeTail (rtScaleVec c u)) * (rtScaleVec c u) 0 ^ k0 * (rtScaleVec c u) 1 ^ k1‖ ≤
      A * (∑' κ : Fin 5 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i)) * ‖c‖ ^ B := by
  obtain ⟨-, hbd⟩ := rt_tail_sum_bound B g hA hR hg u hu hc
  have hk : ∀ k0 k1 : ℕ,
      chargeSeries (fun κ' : Fin 3 → ℕ => g ![k0, k1, κ' 0, κ' 1, κ' 2]) (chargeTail (rtScaleVec c u)) *
          (rtScaleVec c u) 0 ^ k0 * (rtScaleVec c u) 1 ^ k1 =
        ∑' κ' : Fin 3 → ℕ, g ![k0, k1, κ' 0, κ' 1, κ' 2] *
          chargeMonomial (rtScaleVec c u) ![k0, k1, κ' 0, κ' 1, κ' 2] := by
    intro k0 k1
    unfold chargeSeries
    rw [← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun κ' => ?_
    rw [rt_chargeMonomial_split]
    ring
  have hsum := (rt_tail_sum_bound B g hA hR hg u hu hc).1
  rw [Finset.sum_congr rfl fun k0 _ => Finset.sum_congr rfl fun k1 _ => hk k0 k1]
  have hcs : chargeSeries g (rtScaleVec c u) =
      ∑' κ, g κ * chargeMonomial (rtScaleVec c u) κ := rfl
  rw [hcs]
  have hR2 := rt_tsum_sub_tail B (fun κ => g κ * chargeMonomial (rtScaleVec c u) κ) hsum
  rw [hR2]
  exact hbd

/-- The wide-room point has its chart value in the room of the charge data. -/
private theorem rt_chartBounded_mem (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n))
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    chartBoundedOrd G y.2.2 ∈ X.room :=
  (additiveGeomOrdDomain_subset_target X G hy.1).1.2

/-- A finite double sum of products with bounded factors. -/
private theorem rt_sum_bound {s t : Finset ℕ} {f : ℕ → ℕ → ℂ} {K : ℕ → ℕ → ℝ} {L Q I : ℂ}
    {ML MQ MI : ℝ}
    (hK : ∀ r ∈ s, ∀ q ∈ t, ‖f r q‖ ≤ K r q) (hK0 : ∀ r ∈ s, ∀ q ∈ t, 0 ≤ K r q)
    (hL : ‖L‖ ≤ ML) (hQ : ‖Q‖ ≤ MQ) (hI : ‖I‖ ≤ MI) :
    ‖L * ∑ r ∈ s, ∑ q ∈ t, f r q * Q ^ r * I ^ q‖ ≤
      ML * ∑ r ∈ s, ∑ q ∈ t, K r q * MQ ^ r * MI ^ q := by
  have hMQ0 : 0 ≤ MQ := (norm_nonneg Q).trans hQ
  have hMI0 : 0 ≤ MI := (norm_nonneg I).trans hI
  have hML0 : 0 ≤ ML := (norm_nonneg L).trans hL
  rw [norm_mul]
  refine mul_le_mul hL ?_ (norm_nonneg _) hML0
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun r hr => ?_
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun q hq => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 := hK r hr q hq
  have h2 : ‖Q‖ ^ r ≤ MQ ^ r := pow_le_pow_left₀ (norm_nonneg _) hQ r
  have h3 : ‖I‖ ^ q ≤ MI ^ q := pow_le_pow_left₀ (norm_nonneg _) hI q
  exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (hK0 r hr q hq))
    h3 (by positivity) (mul_nonneg (hK0 r hr q hq) (pow_nonneg hMQ0 r))

/-- After `r = σ(F_i − F_l)`, for a primary inner clock, the parameterized extraction of the inner-binned formal
kernel equals that of its truncation in the two profile degrees `κ0, κ1` at an order `B` above the degree
bound of the matched multi-indices at `r`.

Proof sketch: write `S_r := {slotRho m} ∪ {slotBlock 5 u | F_i u − F_l u ≠ 0}` and
`y₀ := ((P.pointAt j' x).1, (qFn x, ord x))`. Each `t ∈ S_r` has first index `r < j'` and `r`-th exponent
`(1/d)(F_i − F_l)_r` (see the sketch of `paramExtract_additiveInfiniteInner_truncation`, `P3Truncation.lean`), so
`y₀` vanishes on `S_r` and every `β ∈ matchingFinset P j' hj' γ` has `Σ_{t ∈ S_r} β t <
matchesBoundAux P j' hj' γ (r + 1) ≤ B` (`sum_matched_lt_matchesBoundAux`, `MatchSum.lean`). The difference of
the two kernels (`additivePrefix_innerFormalKernel`, `PrefixWeightedScale.lean:96`;
`additiveInfiniteFormalKernel`, `P3rDefs.lean`) is `U · Σ_{jQ < B, jq < J} T_{jQ,jq} · invClockQ^jQ invClockInner^jq`
with `T_{jQ,jq} := Σ'_{κ : κ0 ≥ B ∨ κ1 ≥ B} formal(jQ, jq, κ) ζ^κ`: reindex `chargeSeries` over `Fin 5 → ℕ` as
`ℕ × ℕ × (Fin 3 → ℕ)` (`chargeMonomial ζ κ = ζ₀^κ0 ζ₁^κ1 chargeMonomial (chargeTail ζ) κ'`; summable by
`X.formal_bound` and `‖ζ‖ < X.radius` on the wide room, a geometric majorant of ratio `1/2`, `tsum_add_tsum_compl`).
Scaling the `S_r` slots by `c` (`‖c‖ ≤ 1`) multiplies `ζ₀, ζ₁` by `c` and leaves `U`, `chargeTail ζ`,
`invClockQ`, `invClockInner` and `w` unchanged (`additiveSmallArgs`, primary case), so on a small polydisc about
`y₀` inside the wide room (`hroom`, `isOpen_additiveGeomRoom_aux`) the difference is at most
`C ‖c‖^B` (termwise, `‖c‖^(κ0+κ1) ≤ ‖c‖^B`). Both kernels are analytic there (`analyticOnNhd_additivePrefix_innerFormalKernel_wideRoom`,
`P4Kernel.lean`; `analyticOnNhd_additiveInfiniteFormalKernel_wideRoom`, `P3rKernel.lean`), so the Taylor
coefficients of the difference are the differences (`iteratedFDeriv_sub`), and they vanish by
`smallTaylorCoeffParam_eq_zero_of_scaling_bound` (`TaylorScaling.lean`, `N := B`). Sum over `matchingFinset`.
Source: `06-additive.tex:1385–1420`. -/
theorem paramExtract_innerFormalKernel_eq_infiniteFormalKernel (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ) (p : ℤ)
    (j' : ℕ) (hj' : j' ≤ m)
    (hr : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) < j')
    (γ : Space j')
    (hB : matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) + 1) ≤ B)
    (qFn : ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt j' x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additivePrefix_innerFormalKernel hmodel X G word sign n' π r0 uExp vExp B p) qFn j' hj' γ x =
      paramExtract (additiveGeomPresentation hmodel X G)
        (additiveInfiniteFormalKernel hmodel X G word sign n' π r0 uExp vExp B p) qFn j' hj' γ x := by
  classical
  have hd : 0 < X.denominator := X.denominator_pos
  have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hr hj')
  have hpos : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  have hWopen : IsOpen {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} :=
    (isOpen_additiveGeomRoom_aux hmodel X G (1 / 8) X.radius (by norm_num)).preimage
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  set y₀ : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) :=
    (((additiveGeomPresentation hmodel X G).pointAt j' x).1, (qFn x, complexOrdinaryPart x))
    with hy₀def
  have hy₀W : y₀ ∈ {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} := hroom
  obtain ⟨ρ, hρ, hpoly⟩ := inf3_polydisc _ hWopen hy₀W
  have hrm : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) < m := lt_of_lt_of_le hr hj'
  have hexpρ : (additiveGeomPresentation hmodel X G).exponent (slotRho m) =
      (1 / (X.denominator : ℝ)) • (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) := by
    show additiveGeomExponent hmodel X G (slotRho m) = _
    unfold additiveGeomExponent
    simp [slotRho, additiveGeomScalarExp, hc]
  have hpρ : 0 < exponentOfCoordinates m ((1 / (X.denominator : ℝ)) •
      (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) := by
    rw [← hexpρ]
    exact (additiveGeomPresentation hmodel X G).exponent_positive (slotRho m)
  have hfρ : flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotRho m)) =
      flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) := by
    rw [hexpρ]
    exact (inf3_inv_smul hd hpρ).2
  have hνpos : 0 < exponentOfCoordinates m (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) := (inf3_inv_smul hd hpρ).1
  have hepos_ρ : 0 < (additiveGeomPresentation hmodel X G).exponent (slotRho m)
      ⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))), hrm⟩ :=
    inf3_exponent_pos (additiveGeomPresentation hmodel X G) (slotRho m) hrm hfρ
  -- the block slots
  have hblock_exp : ∀ u : Fin m, F.coefficient (additiveOuterLeadNode hmodel G) u -
      F.coefficient (primaryLead (G.primary r0)) u ≠ 0 →
      (additiveGeomPresentation hmodel X G).exponent (slotBlock 5 u) =
        (1 / (X.denominator : ℝ)) • (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) - F.coefficient u := by
    intro u hu
    have hv : (slotBlock 5 u).val = 5 + 5 * m + u.val := rfl
    have hu' := u.isLt
    have hn : ¬ ((slotBlock 5 u).val < 5) := by omega
    show additiveGeomExponent hmodel X G (slotBlock 5 u) = _
    unfold additiveGeomExponent
    rw [dif_neg hn]
    dsimp only
    have hq1 : ((slotBlock 5 u).val - 5) / m = 5 := by
      rw [hv, show 5 + 5 * m + u.val - 5 = m * 5 + u.val by omega, Nat.mul_add_div hmpos,
        Nat.div_eq_of_lt hu']
    have hq2 : ((slotBlock 5 u).val - 5) % m = u.val := by
      rw [hv, show 5 + 5 * m + u.val - 5 = m * 5 + u.val by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hu']
    have hfin : (⟨((slotBlock 5 u).val - 5) % m, Nat.mod_lt _ hmpos⟩ : Fin m) = u :=
      Fin.ext hq2
    rw [hq1, hfin]
    unfold additiveGeomBlockExp
    simp only [hc, if_neg (show (5 : ℕ) ≠ 0 by norm_num), if_neg (show (5 : ℕ) ≠ 1 by norm_num),
      if_neg (show (5 : ℕ) ≠ 2 by norm_num), if_neg (show (5 : ℕ) ≠ 3 by norm_num),
      if_neg (show (5 : ℕ) ≠ 4 by norm_num), if_pos hu]
  have hru_of : ∀ u : Fin m, F.coefficient (additiveOuterLeadNode hmodel G) u -
      F.coefficient (primaryLead (G.primary r0)) u ≠ 0 →
      flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) ≤ u.val := by
    intro u hu
    by_contra h
    push_neg at h
    exact hu (flagFirstIndex_zero_of_lt_local u.isLt h)
  have hFu : ∀ (u l : Fin m), l.val ≤ u.val → F.coefficient u l = 0 := fun u l hl =>
    F.triangular u l (Fin.le_iff_val_le_val.mpr hl)
  have hfblock : ∀ u : Fin m, F.coefficient (additiveOuterLeadNode hmodel G) u -
      F.coefficient (primaryLead (G.primary r0)) u ≠ 0 →
      flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotBlock 5 u)) =
        flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) := by
    intro u hu
    have hru := hru_of u hu
    rw [hblock_exp u hu]
    have hFr : F.coefficient u ⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))), hrm⟩ = 0 := hFu u _ hru
    have hνr : 0 < (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) ⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))), hrm⟩ :=
      flagFirstIndex_pos_local hνpos
    apply flagFirstIndex_eq_of_leading_local
      (⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))), hrm⟩ : Fin m)
    · show 0 < (1 / (X.denominator : ℝ)) • (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) ⟨flagFirstIndex (F.coefficient
          (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))), hrm⟩ -
        F.coefficient u ⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))), hrm⟩
      rw [hFr, sub_zero, smul_eq_mul]
      exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hd)) hνr
    · intro l hl
      have hlr : l.val < flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) := Fin.lt_iff_val_lt_val.mp hl
      have h1 : (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) l = 0 :=
        flagFirstIndex_zero_of_lt_local l.isLt hlr
      show (1 / (X.denominator : ℝ)) • (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) l - F.coefficient u l = 0
      rw [h1, hFu u l (le_trans hlr.le hru)]
      simp
  -- the matched bounds
  have hSu : ∀ t ∈ infRhoSlots hmodel G r0,
      flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent t) =
        flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) ∧
      (additiveGeomPresentation hmodel X G).exponent t
          ⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r0))), hrm⟩ =
        (additiveGeomPresentation hmodel X G).exponent (slotRho m)
          ⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r0))), hrm⟩ := by
    intro t ht
    rcases infRhoSlots_cases ht with rfl | ⟨u, rfl, hu⟩
    · exact ⟨hfρ, rfl⟩
    · refine ⟨hfblock u hu, ?_⟩
      rw [hblock_exp u hu, hexpρ, Pi.sub_apply, hFu u _ (hru_of u hu), sub_zero]
  have hbS : ∀ β : Fin (5 + 6 * m) → ℕ,
      (additiveGeomPresentation hmodel X G).Matches j' hj' γ β →
        ∑ t ∈ infRhoSlots hmodel G r0, β t < B := by
    intro β hβ
    have hlt := sum_matched_lt_matchesBoundAux (additiveGeomPresentation hmodel X G) hpos j' hj' γ
      hβ _ hr (infRhoSlots hmodel G r0) ⟨slotRho m, infRhoSlots_mem_rho hmodel G r0⟩ _ hepos_ρ hSu
    exact lt_of_lt_of_le hlt hB
  have hS : ∀ t ∈ infRhoSlots hmodel G r0, y₀.1 t = 0 := by
    intro t ht
    have hE : flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent t) < j' := by
      rcases infRhoSlots_cases ht with rfl | ⟨u, rfl, hu⟩
      · rw [hfρ]
        exact hr
      · rw [hfblock u hu]
        exact hr
    rw [hy₀def]
    simp [FlagPresentation.pointAt, FlagPresentation.Early, hE]
  -- The two kernels are holomorphic on the wide room.
  set K1 := additivePrefix_innerFormalKernel hmodel X G word sign n' π r0 uExp vExp B p with hK1def
  set K2 := additiveInfiniteFormalKernel hmodel X G word sign n' π r0 uExp vExp B p with hK2def
  have hK1an : ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G → AnalyticAt ℂ K1 y := fun y hy =>
    analyticOnNhd_additivePrefix_innerFormalKernel_wideRoom hmodel X G word sign n' π r0 uExp vExp B p
      y hy
  have hK2an : ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G → AnalyticAt ℂ K2 y := fun y hy =>
    rt_analyticOnNhd_infiniteFormalKernel hmodel X G word sign n' π r0 uExp vExp B p y hy
  have hDan : ∀ v : Fin (5 + 6 * m) → ℂ, ‖v‖ ≤ ρ → AnalyticAt ℂ (K1 - K2) (y₀.1 + v, y₀.2) :=
    fun v hv => (hK1an (y₀.1 + v, y₀.2) (hpoly v hv)).sub (hK2an (y₀.1 + v, y₀.2) (hpoly v hv))
  -- Taylor coefficients of the two kernels differ by the Taylor coefficients of their difference.
  have hlin : ∀ β : Fin (5 + 6 * m) → ℕ,
      smallTaylorCoeffParam K1 y₀ β - smallTaylorCoeffParam K2 y₀ β =
        smallTaylorCoeffParam (K1 - K2) y₀ β := by
    intro β
    unfold smallTaylorCoeffParam
    rw [iteratedFDeriv_sub_apply (i := (multiIndexList β).length)
        (hK1an y₀ hy₀W).contDiffAt (hK2an y₀ hy₀W).contDiffAt,
      ContinuousMultilinearMap.sub_apply, sub_div]
  -- The expansion of the difference of the two kernels.
  have hexp : ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n), (K1 - K2) y =
      largePrefactorUnit hmodel X G r0 π uExp vExp (y.1, y.2.2) *
        ∑ r ∈ Finset.range B, ∑ q ∈ Finset.range (binOrderInner X word sign n' p),
          (chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y.2.2))
              (additiveSmallArgs hmodel X G (y.1, y.2.2)) -
            ∑ k0 ∈ Finset.range B, ∑ k1 ∈ Finset.range B,
              chargeSeries (fun κ' : Fin 3 → ℕ =>
                  X.formal word sign n' π r q ![k0, k1, κ' 0, κ' 1, κ' 2] (chartBoundedOrd G y.2.2))
                (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) *
                additiveSmallArgs hmodel X G (y.1, y.2.2) 0 ^ k0 *
                additiveSmallArgs hmodel X G (y.1, y.2.2) 1 ^ k1) *
            invClockQ hmodel X G (y.1, y.2.2) ^ r * invClockInner X G (y.1, y.2.2) ^ q := by
    intro y
    simp only [hK1def, hK2def, Pi.sub_apply, additivePrefix_innerFormalKernel,
      additiveInfiniteFormalKernel, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_sub,
      mul_assoc]
  -- Bounds of the prefactors on the closed polydisc of radius `ρ`.
  obtain ⟨Gc, hGc, hfb⟩ := X.formal_bound word sign n' π
  have hR : 0 < X.radius := X.radius_positive
  have hwR : chartBoundedOrd G y₀.2.2 ∈ X.room :=
    rt_chartBounded_mem hmodel X G (y₀.1 + 0, y₀.2) (hpoly 0 (by simp [hρ.le]))
  have hcpt : IsCompact (Metric.closedBall (0 : Fin (5 + 6 * m) → ℂ) ρ) := isCompact_closedBall _ _
  have hpath : Continuous (fun w : Fin (5 + 6 * m) → ℂ => (y₀.1 + w, y₀.2)) := by fun_prop
  have hcontOn : ∀ F' : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ,
      (∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
        (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G → AnalyticAt ℂ F' y) →
      ContinuousOn (fun w : Fin (5 + 6 * m) → ℂ => F' (y₀.1 + w, y₀.2)) (Metric.closedBall 0 ρ) := by
    intro F' hF' w hw
    have hmem : (y₀.1 + w, y₀.2) ∈
        {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
          (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} :=
      hpoly w (mem_closedBall_zero_iff.mp hw)
    exact (ContinuousAt.comp (f := fun w : Fin (5 + 6 * m) → ℂ => (y₀.1 + w, y₀.2))
      (AnalyticAt.continuousAt (hF' (y₀.1 + w, y₀.2) hmem)) hpath.continuousAt).continuousWithinAt
  obtain ⟨ML, hML⟩ := hcpt.exists_bound_of_continuousOn
    (hcontOn (fun y => largePrefactorUnit hmodel X G r0 π uExp vExp (y.1, y.2.2))
      (fun y hy => analyticAt_largePrefactorUnit hmodel X G r0 π uExp vExp hy))
  obtain ⟨MQ, hMQ⟩ := hcpt.exists_bound_of_continuousOn
    (hcontOn (fun y => invClockQ hmodel X G (y.1, y.2.2))
      (fun y hy => analyticAt_invClockQ hmodel X G hy))
  obtain ⟨MI, hMI⟩ := hcpt.exists_bound_of_continuousOn
    (hcontOn (fun y => invClockInner X G (y.1, y.2.2))
      (fun y hy => analyticAt_invClockInner hmodel X G hy))
  have hS0nn : 0 ≤ ∑' κ : Fin 5 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i) :=
    tsum_nonneg fun κ => pow_nonneg (by norm_num) _
  -- The bound of the difference on the scaled polydisc.
  have hcore : ∀ c : ℂ, ‖c‖ ≤ 1 → ∀ v : Fin (5 + 6 * m) → ℂ, ‖v‖ ≤ ρ →
      ‖(K1 - K2) (slotScale (infRhoSlots hmodel G r0) c (y₀.1 + v), y₀.2)‖ ≤
        (ML * ∑ r ∈ Finset.range B, ∑ q ∈ Finset.range (binOrderInner X word sign n' p),
          Gc ^ (r + q + 1) * (r.factorial : ℝ) * (q.factorial : ℝ) *
            (∑' κ : Fin 5 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i)) * MQ ^ r * MI ^ q) * ‖c‖ ^ B := by
    intro c hc1 v hv
    have hys : slotScale (infRhoSlots hmodel G r0) c (y₀.1 + v) =
        y₀.1 + slotScale (infRhoSlots hmodel G r0) c v :=
      slotScale_add_of_vanish (infRhoSlots hmodel G r0) c hS v
    have hw : ‖slotScale (infRhoSlots hmodel G r0) c v‖ ≤ ρ :=
      (norm_slotScale_le_of_le_one (infRhoSlots hmodel G r0) hc1 v).trans hv
    have hwm : slotScale (infRhoSlots hmodel G r0) c v ∈
        Metric.closedBall (0 : Fin (5 + 6 * m) → ℂ) ρ :=
      mem_closedBall_zero_iff.mpr hw
    have hL : ‖largePrefactorUnit hmodel X G r0 π uExp vExp
        (y₀.1 + slotScale (infRhoSlots hmodel G r0) c v, y₀.2.2)‖ ≤ ML := hML _ hwm
    have hQ : ‖invClockQ hmodel X G (y₀.1 + slotScale (infRhoSlots hmodel G r0) c v, y₀.2.2)‖ ≤ MQ :=
      hMQ _ hwm
    have hI : ‖invClockInner X G (y₀.1 + slotScale (infRhoSlots hmodel G r0) c v, y₀.2.2)‖ ≤ MI :=
      hMI _ hwm
    have hub : additiveSmallArgs hmodel X G (y₀.1 + v, y₀.2.2) ∈ Metric.ball 0 X.radius :=
      (hpoly v hv).2.2.2
    rw [Metric.mem_ball, dist_zero_right] at hub
    have hu : ∀ i : Fin 5, ‖additiveSmallArgs hmodel X G (y₀.1 + v, y₀.2.2) i‖ ≤ X.radius :=
      fun i => (norm_le_pi_norm _ i).trans hub.le
    have hz : additiveSmallArgs hmodel X G (slotScale (infRhoSlots hmodel G r0) c (y₀.1 + v), y₀.2.2) =
        rtScaleVec c (additiveSmallArgs hmodel X G (y₀.1 + v, y₀.2.2)) := by
      obtain ⟨h0, h1, h2, h3, h4⟩ :=
        infRho_smallArgs_scale hmodel X G r0 hc c (y₀.1 + v) y₀.2.2
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    rw [hexp]
    dsimp only
    rw [hz, hys]
    refine le_trans (rt_sum_bound (K := fun r q => Gc ^ (r + q + 1) * (r.factorial : ℝ) *
        (q.factorial : ℝ) * (∑' κ : Fin 5 → ℕ, (1 / 2 : ℝ) ^ (∑ i, κ i)) * ‖c‖ ^ B) ?_ ?_ hL hQ hI)
      (le_of_eq ?_)
    · intro r _ q _
      exact rt_Phi_bound B (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y₀.2.2))
        (A := Gc ^ (r + q + 1) * (r.factorial : ℝ) * (q.factorial : ℝ))
        (mul_nonneg (mul_nonneg (pow_nonneg hGc.le _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        hR (fun κ => hfb r q κ (chartBoundedOrd G y₀.2.2) hwR) _ hu hc1
    · intro r _ q _
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hGc.le _) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) hS0nn) (pow_nonneg (norm_nonneg _) _)
    · simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
      ring
  -- The difference has vanishing Taylor coefficients below the matched bound.
  have hcoefD : ∀ β : Fin (5 + 6 * m) → ℕ, ∑ t ∈ infRhoSlots hmodel G r0, β t < B →
      smallTaylorCoeffParam (K1 - K2) y₀ β = 0 :=
    fun β hβ => rt_smallTaylorCoeffParam_eq_zero_of_scaling_bound (K1 - K2)
      (infRhoSlots hmodel G r0) B y₀ hS hρ hDan hcore β hβ
  unfold paramExtract
  refine Finset.sum_congr rfl fun β hβ => ?_
  congr 1
  exact sub_eq_zero.mp ((hlin β).trans
    (hcoefD β (hbS β ((mem_matchingFinset_iff _ j' hj' γ hpos β).mp hβ))))


end Hilbert16.AdditiveA

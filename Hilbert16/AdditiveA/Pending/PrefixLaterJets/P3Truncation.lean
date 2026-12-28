import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.MatchSum
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TaylorHomogeneous
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TaylorSlotPower
import Hilbert16.AdditiveA.PrefixBallDefs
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
import Hilbert16.Retest.PrefixSupport
/-! # Truncation of the infinite-anchor kernels -/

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
private def infCore (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp jQ κ0 κ1 : ℕ)
    (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) : ℂ :=
  largePrefactorUnit hmodel X G r0 π uExp vExp (y.1, y.2.2) *
    (X.infinite word sign n' π jQ ![κ0, κ1] y.2.1
        (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2))) (chartBoundedOrd G y.2.2) *
      additiveSmallArgs hmodel X G (y.1, y.2.2) 0 ^ κ0 *
      additiveSmallArgs hmodel X G (y.1, y.2.2) 1 ^ κ1)

/-- One term of the infinite-anchor inner function, with the clock factor to the power `jQ`. -/
private def infTerm (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp jQ κ0 κ1 : ℕ)
    (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) : ℂ :=
  infCore hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1 y *
    invClockQ hmodel X G (y.1, y.2.2) ^ jQ

private lemma invClockQ_scale (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (c : ℂ) (v : Fin (5 + 6 * m) → ℂ)
    (w : ComplexSpace n) :
    invClockQ hmodel X G (slotScale (infRhoSlots hmodel G r0) c v, w) =
      invClockQ hmodel X G (v, w) := by
  have hQ' : slotScale (infRhoSlots hmodel G r0) c v (slotHQ m) = v (slotHQ m) :=
    slotScale_apply_notmem v (scalarSlot_notmem_infRho (t := slotHQ m)
      (by show (0 : ℕ) < 5; norm_num) (by show (0 : ℕ) ≠ 4; norm_num))
  unfold invClockQ
  rw [infRho_thetaQ_scale hmodel G r0 c v w]
  dsimp only
  rw [hQ']

private lemma infCore_scale (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp jQ κ0 κ1 : ℕ)
    (c : ℂ) (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) :
    infCore hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1
        (slotScale (infRhoSlots hmodel G r0) c y.1, y.2) =
      c ^ (κ0 + κ1) * infCore hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1 y := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := infRho_smallArgs_scale hmodel X G r0 hc c y.1 y.2.2
  have hθQ := infRho_thetaQ_scale hmodel G r0 c y.1 y.2.2
  have hθq := infRho_thetaInner_scale hmodel G r0 hc c y.1 y.2.2
  have hU : largePrefactorUnit hmodel X G r0 π uExp vExp
      (slotScale (infRhoSlots hmodel G r0) c y.1, y.2.2) =
        largePrefactorUnit hmodel X G r0 π uExp vExp (y.1, y.2.2) := by
    unfold largePrefactorUnit unitLogFactorInner unitLogFactorQ
    dsimp only
    rw [hθQ, hθq]
  have hct : chargeTail (additiveSmallArgs hmodel X G
      (slotScale (infRhoSlots hmodel G r0) c y.1, y.2.2)) =
        chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)) := by
    funext i
    fin_cases i
    · exact h2
    · exact h3
    · exact h4
  unfold infCore
  dsimp only
  rw [hU, hct, h0, h1]
  ring

private lemma infTerm_scale (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp jQ κ0 κ1 : ℕ)
    (c : ℂ) (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) :
    infTerm hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1
        (slotScale (infRhoSlots hmodel G r0) c y.1, y.2) =
      c ^ (κ0 + κ1) * infTerm hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1 y := by
  unfold infTerm
  dsimp only
  rw [infCore_scale hmodel X G r0 hc word sign n' π uExp vExp jQ κ0 κ1 c y,
    invClockQ_scale hmodel X G r0 c y.1 y.2.2]
  ring

private lemma infCore_analyticAt (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp jQ κ0 κ1 : ℕ)
    {z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hz : (z.1, z.2.2) ∈ additiveGeomWideRoom hmodel X G)
    (hq : z.2.1 ∈ additiveInnerRoom X.threshold X.angle sign) :
    AnalyticAt ℂ (infCore hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1) z := by
  have htarget := additiveGeomOrdDomain_subset_target X G hz.1
  have hroom_y : chartBoundedOrd G z.2.2 ∈ X.room := htarget.1.2
  have hargs := analyticAt_comp_of (analyticAt_proj1_22_local z)
    (analyticAt_additiveSmallArgs hmodel X G hz.1
      (lt_trans hz.2.1 (by norm_num)) (lt_trans hz.2.2.1 (by norm_num)))
  have htail : AnalyticAt ℂ
      (fun w : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        chargeTail (additiveSmallArgs hmodel X G (w.1, w.2.2))) z := by
    apply analyticAt_pi_iff.mpr
    intro idx
    fin_cases idx
    · exact (analyticAt_pi_iff.mp hargs) 2
    · exact (analyticAt_pi_iff.mp hargs) 3
    · exact (analyticAt_pi_iff.mp hargs) 4
  have htail_ball : chargeTail (additiveSmallArgs hmodel X G (z.1, z.2.2)) ∈
      Metric.ball 0 X.radius := by
    have hb5 := hz.2.2.2
    rw [Metric.mem_ball, dist_zero_right] at hb5 ⊢
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_ |>.trans_lt hb5
    intro idx
    fin_cases idx
    · exact norm_le_pi_norm _ 2
    · exact norm_le_pi_norm _ 3
    · exact norm_le_pi_norm _ 4
  have hbnd : AnalyticAt ℂ
      (fun w : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G w.2.2) z :=
    analyticAt_comp_of (analyticAt_proj22_local z)
      (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
  have hq_snd : AnalyticAt ℂ
      (fun w : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => w.2.1) z :=
    analyticAt_comp_of (analyticAt_snd (p := z)) (analyticAt_fst (p := z.2))
  have hinf := X.infinite_analytic word sign n' π jQ ![κ0, κ1]
    (z.2.1, chargeTail (additiveSmallArgs hmodel X G (z.1, z.2.2)), chartBoundedOrd G z.2.2)
    ⟨hq, htail_ball, hroom_y⟩
  unfold infCore
  exact (analyticAt_largePrefactorUnit hmodel X G r0 π uExp vExp hz).mul
    ((((analyticAt_comp_of (hq_snd.prod (htail.prod hbnd)) hinf).mul
      ((analyticAt_pi_iff.mp hargs) 0 |>.pow κ0)).mul
      ((analyticAt_pi_iff.mp hargs) 1 |>.pow κ1)))

private lemma infTerm_analyticAt (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp jQ κ0 κ1 : ℕ)
    {z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hz : (z.1, z.2.2) ∈ additiveGeomWideRoom hmodel X G)
    (hq : z.2.1 ∈ additiveInnerRoom X.threshold X.angle sign) :
    AnalyticAt ℂ (infTerm hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1) z := by
  unfold infTerm
  exact (infCore_analyticAt hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1 hz hq).mul
    ((analyticAt_invClockQ hmodel X G hz).pow jQ)

private lemma infPhi_analyticAt (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp jQ κ0 κ1 : ℕ)
    {z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hz : (z.1, z.2.2) ∈ additiveGeomWideRoom hmodel X G)
    (hq : z.2.1 ∈ additiveInnerRoom X.threshold X.angle sign) :
    AnalyticAt ℂ (fun w : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
      infCore hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1 w *
        ((1 + additiveThetaQ hmodel G (w.1, w.2.2))⁻¹) ^ jQ) z := by
  have haθ := analyticAt_comp_of (analyticAt_proj1_22_local z)
    (analyticAt_additiveThetaQ hmodel X G hz.1)
  have hne : 1 + additiveThetaQ hmodel G (z.1, z.2.2) ≠ 0 :=
    Complex.slitPlane_ne_zero (slitPlane_one_add_of_norm_lt_half (lt_trans hz.2.1 (by norm_num)))
  exact (infCore_analyticAt hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1 hz hq).mul
    (((analyticAt_const.add haθ).inv hne).pow jQ)

private lemma infTerm_eq_factor (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp jQ κ0 κ1 : ℕ)
    (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) :
    infTerm hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1 y =
      y.1 (slotHQ m) ^ (X.denominator * jQ) *
        (infCore hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1 y *
          ((1 + additiveThetaQ hmodel G (y.1, y.2.2))⁻¹) ^ jQ) := by
  unfold infTerm invClockQ
  dsimp only
  rw [mul_pow, ← pow_mul]
  ring

/-! ### Truncation of the triple sum -/

private theorem infSum_finset_sum {p : ℕ} {ι : Type*} (s : Finset ι)
    (h : ι → (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (hs : ∀ i ∈ s, AnalyticAt ℂ (h i) y₀)
    (β : Fin p → ℕ) :
    smallTaylorCoeffParam (fun y => ∑ i ∈ s, h i y) y₀ β =
      ∑ i ∈ s, smallTaylorCoeffParam (h i) y₀ β := by
  have hsum := iteratedFDeriv_fun_sum_apply (𝕜 := ℂ) (f := h) (u := s)
    (n := (multiIndexList β).length) (x := y₀) (fun i hi => (hs i hi).contDiffAt)
  unfold smallTaylorCoeffParam
  rw [hsum, ContinuousMultilinearMap.sum_apply, Finset.sum_div]

private theorem infTriple_truncation (y₀ : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n))
    (T : ℕ → ℕ → ℕ → (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (hT : ∀ i j k, AnalyticAt ℂ (T i j k) y₀)
    (B₀ B' : ℕ) (hB : B₀ ≤ B') (β : Fin (5 + 6 * m) → ℕ)
    (hzero : ∀ i j k, (B₀ ≤ i ∨ B₀ ≤ j + k) → smallTaylorCoeffParam (T i j k) y₀ β = 0) :
    smallTaylorCoeffParam (fun y => ∑ q ∈ Finset.range B' ×ˢ (Finset.range B' ×ˢ Finset.range B'),
        T q.1 q.2.1 q.2.2 y) y₀ β =
      smallTaylorCoeffParam (fun y => ∑ q ∈ Finset.range B₀ ×ˢ (Finset.range B₀ ×ˢ Finset.range B₀),
        T q.1 q.2.1 q.2.2 y) y₀ β := by
  have e1 := infSum_finset_sum (Finset.range B' ×ˢ (Finset.range B' ×ˢ Finset.range B'))
    (fun q => T q.1 q.2.1 q.2.2) y₀ (fun q _ => hT q.1 q.2.1 q.2.2) β
  have e2 := infSum_finset_sum (Finset.range B₀ ×ˢ (Finset.range B₀ ×ˢ Finset.range B₀))
    (fun q => T q.1 q.2.1 q.2.2) y₀ (fun q _ => hT q.1 q.2.1 q.2.2) β
  refine (e1.trans ?_).trans e2.symm
  refine (Finset.sum_subset (Finset.product_subset_product (Finset.range_mono hB)
    (Finset.product_subset_product (Finset.range_mono hB) (Finset.range_mono hB))) ?_).symm
  intro q _ hnot
  show smallTaylorCoeffParam (T q.1 q.2.1 q.2.2) y₀ β = 0
  apply hzero
  by_contra hc
  push_neg at hc
  apply hnot
  simp only [Finset.mem_product, Finset.mem_range]
  exact ⟨hc.1, by omega, by omega⟩

/-! ### Open neighbourhoods and the two vanishing cases -/

private lemma inf3_polydisc {p : ℕ} (W : Set ((Fin p → ℂ) × (ℂ × ComplexSpace n)))
    (hW : IsOpen W) {y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)} (hy₀ : y₀ ∈ W) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : Fin p → ℂ, ‖v‖ ≤ ρ → (y₀.1 + v, y₀.2) ∈ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW y₀ hy₀
  refine ⟨ε / 2, by linarith, fun v hv => hball ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
  refine ⟨?_, hε⟩
  rw [dist_eq_norm, add_sub_cancel_left]
  linarith

private lemma infTerm_coeff_caseA (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ)
    {y₀ : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)} (hy₀Q : y₀.1 (slotHQ m) = 0)
    (hq0 : y₀.2.1 ∈ additiveInnerRoom X.threshold X.angle sign) {ρ : ℝ} (hρ : 0 < ρ)
    (hpoly : ∀ v : Fin (5 + 6 * m) → ℂ, ‖v‖ ≤ ρ →
      (y₀.1 + v, y₀.2.2) ∈ additiveGeomWideRoom hmodel X G)
    (jQ κ0 κ1 : ℕ) (β : Fin (5 + 6 * m) → ℕ) (B₀ : ℕ) (hjQ : B₀ ≤ jQ)
    (hβ : β (slotHQ m) < B₀) :
    smallTaylorCoeffParam (infTerm hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1) y₀ β = 0 := by
  have hd : 0 < X.denominator := X.denominator_pos
  have hφ : ∀ v : Fin (5 + 6 * m) → ℂ, ‖v‖ ≤ ρ →
      AnalyticAt ℂ (fun w : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        infCore hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1 w *
          ((1 + additiveThetaQ hmodel G (w.1, w.2.2))⁻¹) ^ jQ) (y₀.1 + v, y₀.2) :=
    fun v hv => infPhi_analyticAt hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1 (hpoly v hv) hq0
  have hfun : infTerm hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1 =
      fun y => y.1 (slotHQ m) ^ (X.denominator * jQ) *
        (infCore hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1 y *
          ((1 + additiveThetaQ hmodel G (y.1, y.2.2))⁻¹) ^ jQ) :=
    funext fun y => infTerm_eq_factor hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1 y
  rw [hfun]
  refine smallTaylorCoeffParam_slot_pow_mul_eq_zero _ (slotHQ m) (X.denominator * jQ) y₀ hy₀Q hρ
    hφ β ?_
  calc β (slotHQ m) < B₀ := hβ
    _ ≤ jQ := hjQ
    _ ≤ X.denominator * jQ := Nat.le_mul_of_pos_left jQ hd

private lemma infTerm_coeff_caseB (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp jQ κ0 κ1 : ℕ)
    {y₀ : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hS : ∀ t ∈ infRhoSlots hmodel G r0, y₀.1 t = 0)
    (hf : AnalyticAt ℂ (infTerm hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1) y₀)
    (β : Fin (5 + 6 * m) → ℕ) (B₀ : ℕ)
    (hβS : ∑ t ∈ infRhoSlots hmodel G r0, β t < B₀) (hdeg : B₀ ≤ κ0 + κ1) :
    smallTaylorCoeffParam (infTerm hmodel X G r0 word sign n' π uExp vExp jQ κ0 κ1) y₀ β = 0 :=
  smallTaylorCoeffParam_eq_zero_of_homogeneous _ (infRhoSlots hmodel G r0) (κ0 + κ1)
    (fun c y => infTerm_scale hmodel X G r0 hc word sign n' π uExp vExp jQ κ0 κ1 c y) y₀ hS hf β
    (lt_of_lt_of_le hβS hdeg).ne

private lemma additiveInfiniteInner_eq_sum (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ) :
    additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B =
      fun y => ∑ q ∈ Finset.range B ×ˢ (Finset.range B ×ˢ Finset.range B),
        infTerm hmodel X G r0 word sign n' π uExp vExp q.1 q.2.1 q.2.2 y := by
  funext y
  unfold additiveInfiniteInner infTerm infCore
  simp only [Finset.sum_product, Finset.mul_sum, mul_assoc]

/-- After `σ(i)` and `r = σ(F_i − F_l)`, for a primary inner clock, the parameterized extraction of the
infinite-anchor kernel does not depend on its truncation order once the order exceeds the degree bounds of
the matched multi-indices at `σ(i)` and at `r`.

Proof sketch: write `s := σ(i)`, `r := σ(F_i − F_l)`, `y₀ := ((P.pointAt j' x).1, (qFn x, ord x))`.
`additiveInfiniteInner … B` (`PrefixBallDefs.lean:60`) is `U · Σ_{jQ, κ0, κ1 < B} T_{jQ,κ0,κ1}` with
`T_{jQ,κ0,κ1} y := X.infinite … jQ ![κ0, κ1] y.2.1 (chargeTail ζ(y)) w(y) · ζ₀(y)^κ0 · ζ₁(y)^κ1 · invClockQ(y)^jQ`,
`ζ := additiveSmallArgs … (y.1, y.2.2)` (primary case, `PrefixShiftsBase.lean:1520`), so the two kernels differ by
`U · Σ ± T_κ` over the indices with `max jQ κ0 κ1 ≥ min B₁ B₂`. Every `T_κ` and `U` is analytic on a polydisc about
`y₀` (`hroom`, `hq`, the open wide room `isOpen_additiveGeomRoom_aux`; as the private
`analyticOn_additiveInfiniteInner`, `Pending/PrefixBallInfinite.lean:228`), so Taylor coefficients are additive
over the finite sums (`iteratedFDeriv_sum`, as `smallTaylorCoeffParam_finset_sum` in `O2Truncation.lean`), and it
suffices that `smallTaylorCoeffParam (U · T_κ) y₀ β = 0` for every `β ∈ matchingFinset P j' hj' γ`
(`mem_matchingFinset_iff`) and every such `κ`:
(a) `jQ ≥ min B₁ B₂`: `invClockQ y = y_{hQ}^d (1 + Θ_Q)^{-1}` (`PrefixShifts.lean`, `slotHQ m`), so
`U · T_κ = y_{hQ}^{d jQ} · φ` with `φ` analytic near `y₀` (`1 + Θ_Q ≠ 0`, `slitPlane_one_add_of_norm_lt_half`);
`hQ` has exponent `(1/d) F_i` with first index `s < j'`, so `y₀.1 hQ = 0` and
`β hQ < matchesBoundAux P j' hj' γ (s + 1) ≤ B ≤ jQ ≤ d jQ` (`sum_matched_lt_matchesBoundAux`, `MatchSum.lean`,
with `S := {slotHQ m}`); conclude by `smallTaylorCoeffParam_slot_pow_mul_eq_zero` (`TaylorSlotPower.lean`).
(b) `jQ < min B₁ B₂ ≤ max κ0 κ1`: let `S_r := {slotRho m} ∪ {slotBlock 5 u | F_i u − F_l u ≠ 0}`. Scaling the
`S_r` slots by `c` multiplies `ζ₀` and `ζ₁` by `c` and leaves `Θ_Q`, `Θ_q` (blocks `0`, `2`, `slotZiInv`,
`slotZlInv`), `ζ₂, ζ₃, ζ₄`, `invClockQ`, `U` and `w` unchanged, so `U · T_κ` is homogeneous of degree `κ0 + κ1`
(`slotScale`). Each `t ∈ S_r` has first index `r` and `r`-th exponent `(1/d)(F_i − F_l)_r`: `slotRho m` has
exponent `(1/d)(F_i − F_l)` (`additiveGeomScalarExp`, idx `4`), `slotBlock 5 u` has `(1/d)(F_i − F_l) − F_u`
(`additiveGeomBlockExp`, last branch; decode the index as in `additiveGeom_argument_formulas`,
`Pending/PrefixLeadJets/GeomArguments.lean`), and `F_u` vanishes at the indices `≤ u` with `u ≥ r`
(`F.triangular`; `F_i − F_l` vanishes before `r`). So `y₀` vanishes on `S_r` (`r < j'`, early) and
`Σ_{t ∈ S_r} β t < matchesBoundAux P j' hj' γ (r + 1) ≤ B ≤ κ0 + κ1` (`sum_matched_lt_matchesBoundAux`);
conclude by `smallTaylorCoeffParam_eq_zero_of_homogeneous` (`TaylorHomogeneous.lean`).
Templates: `paramExtract_additiveBoundedInner_truncation` (`O2Truncation.lean`, homogeneity) and
`paramExtract_additiveFormalInner_truncation` (`P5Truncation.lean`, slot powers).
Source: `06-additive.tex:1385–1400`. -/
theorem paramExtract_additiveInfiniteInner_truncation (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ)
    (j' : ℕ) (hj' : j' ≤ m) (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j')
    (hr : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) < j')
    (γ : Space j') (B₁ B₂ : ℕ)
    (h₁ : matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ B₁ ∧
      matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) + 1) ≤ B₁)
    (h₂ : matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ B₂ ∧
      matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r0))) + 1) ≤ B₂)
    (qFn : ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt j' x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G)
    (hq : qFn x ∈ additiveInnerRoom X.threshold X.angle sign) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B₁) qFn j' hj' γ x =
      paramExtract (additiveGeomPresentation hmodel X G)
        (additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B₂) qFn j' hj' γ x := by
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
  have hq0 : y₀.2.1 ∈ additiveInnerRoom X.threshold X.angle sign := hq
  have hroom₀ : (y₀.1, y₀.2.2) ∈ additiveGeomWideRoom hmodel X G := hroom
  -- first indices and exponents
  have hsm : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < m :=
    lt_of_lt_of_le hs hj'
  have hrm : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
      F.coefficient (primaryLead (G.primary r0))) < m := lt_of_lt_of_le hr hj'
  have hexpQ : (additiveGeomPresentation hmodel X G).exponent (slotHQ m) =
      (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := rfl
  have hexpρ : (additiveGeomPresentation hmodel X G).exponent (slotRho m) =
      (1 / (X.denominator : ℝ)) • (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))) := by
    show additiveGeomExponent hmodel X G (slotRho m) = _
    unfold additiveGeomExponent
    simp [slotRho, additiveGeomScalarExp, hc]
  have hpQ : 0 < exponentOfCoordinates m ((1 / (X.denominator : ℝ)) •
      F.coefficient (additiveOuterLeadNode hmodel G)) := by
    rw [← hexpQ]
    exact (additiveGeomPresentation hmodel X G).exponent_positive (slotHQ m)
  have hfQ : flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHQ m)) =
      flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
    rw [hexpQ]
    exact (inf3_inv_smul hd hpQ).2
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
  have hepos_Q : 0 < (additiveGeomPresentation hmodel X G).exponent (slotHQ m)
      ⟨flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)), hsm⟩ :=
    inf3_exponent_pos (additiveGeomPresentation hmodel X G) (slotHQ m) hsm hfQ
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
        ∑ t ∈ infRhoSlots hmodel G r0, β t < min B₁ B₂ := by
    intro β hβ
    have hlt := sum_matched_lt_matchesBoundAux (additiveGeomPresentation hmodel X G) hpos j' hj' γ
      hβ _ hr (infRhoSlots hmodel G r0) ⟨slotRho m, infRhoSlots_mem_rho hmodel G r0⟩ _ hepos_ρ hSu
    exact lt_min (lt_of_lt_of_le hlt h₁.2) (lt_of_lt_of_le hlt h₂.2)
  have hbQ : ∀ β : Fin (5 + 6 * m) → ℕ,
      (additiveGeomPresentation hmodel X G).Matches j' hj' γ β → β (slotHQ m) < min B₁ B₂ := by
    intro β hβ
    have hlt := sum_matched_lt_matchesBoundAux (additiveGeomPresentation hmodel X G) hpos j' hj' γ
      hβ _ hs {slotHQ m} (Finset.singleton_nonempty _) _ hepos_Q (by
        intro t ht
        rw [Finset.mem_singleton.mp ht]
        exact ⟨hfQ, rfl⟩)
    rw [Finset.sum_singleton] at hlt
    exact lt_min (lt_of_lt_of_le hlt h₁.1) (lt_of_lt_of_le hlt h₂.1)
  -- the base point and the analyticity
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
  have hyQ : y₀.1 (slotHQ m) = 0 := by
    have hE : flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHQ m)) < j' := by
      rw [hfQ]
      exact hs
    rw [hy₀def]
    simp [FlagPresentation.pointAt, FlagPresentation.Early, hE]
  have hT : ∀ i j k : ℕ,
      AnalyticAt ℂ (infTerm hmodel X G r0 word sign n' π uExp vExp i j k) y₀ :=
    fun i j k => infTerm_analyticAt hmodel X G r0 word sign n' π uExp vExp i j k hroom₀ hq0
  -- the coefficients of the truncated sums agree
  have key : ∀ β ∈ matchingFinset (additiveGeomPresentation hmodel X G) j' hj' γ,
      smallTaylorCoeffParam (additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B₁) y₀ β =
        smallTaylorCoeffParam (additiveInfiniteInner hmodel X G r0 word sign n' π uExp vExp B₂) y₀ β := by
    intro β hβ
    have hM := (mem_matchingFinset_iff _ j' hj' γ hpos β).mp hβ
    have hvan : ∀ i j k : ℕ, (min B₁ B₂ ≤ i ∨ min B₁ B₂ ≤ j + k) →
        smallTaylorCoeffParam (infTerm hmodel X G r0 word sign n' π uExp vExp i j k) y₀ β = 0 := by
      intro i j k h
      rcases h with h | h
      · exact infTerm_coeff_caseA hmodel X G r0 word sign n' π uExp vExp hyQ hq0 hρ hpoly i j k β
          (min B₁ B₂) h (hbQ β hM)
      · exact infTerm_coeff_caseB hmodel X G r0 hc word sign n' π uExp vExp i j k hS (hT i j k) β
          (min B₁ B₂) (hbS β hM) h
    rw [additiveInfiniteInner_eq_sum hmodel X G r0 word sign n' π uExp vExp B₁,
      additiveInfiniteInner_eq_sum hmodel X G r0 word sign n' π uExp vExp B₂]
    exact (infTriple_truncation y₀ (fun i j k => infTerm hmodel X G r0 word sign n' π uExp vExp i j k)
      hT (min B₁ B₂) B₁ (min_le_left _ _) β hvan).trans
      (infTriple_truncation y₀ (fun i j k => infTerm hmodel X G r0 word sign n' π uExp vExp i j k)
        hT (min B₁ B₂) B₂ (min_le_right _ _) β hvan).symm
  unfold paramExtract
  refine Finset.sum_congr rfl fun β hβ => ?_
  congr 1
  exact key β hβ

end Hilbert16.AdditiveA

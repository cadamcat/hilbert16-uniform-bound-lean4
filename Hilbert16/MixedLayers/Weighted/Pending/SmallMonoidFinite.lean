import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotExponent
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private lemma smallMonoid_rateDenominator_pos (S : MixedSpec) :
    0 < mixedRateDenominator S := by
  unfold mixedRateDenominator
  exact Nat.mul_pos
    (Finset.prod_pos fun j _ =>
      Nat.mul_pos (S.left.intercept j).den_pos (S.left.slope j).den_pos)
    (Finset.prod_pos fun j _ =>
      Nat.mul_pos (S.right.intercept j).den_pos (S.right.slope j).den_pos)

private lemma smallMonoid_den_dvd_rateProduct (R : MixedRateList) (j : Fin R.count)
    {q : ℚ} (hq : q = R.intercept j ∨ q = R.slope j) :
    q.den ∣ ∏ i, (R.intercept i).den * (R.slope i).den := by
  have hmem : (R.intercept j).den * (R.slope j).den ∣
      ∏ i, (R.intercept i).den * (R.slope i).den :=
    Finset.dvd_prod_of_mem (fun i => (R.intercept i).den * (R.slope i).den)
      (Finset.mem_univ j)
  obtain rfl | rfl := hq
  · exact (dvd_mul_right _ _).trans hmem
  · exact (dvd_mul_left _ _).trans hmem

private lemma smallMonoid_den_dvd_mixedRateDenominator_left (S : MixedSpec)
    (j : Fin S.left.count) {q : ℚ}
    (hq : q = S.left.intercept j ∨ q = S.left.slope j) :
    q.den ∣ mixedRateDenominator S := by
  have h := smallMonoid_den_dvd_rateProduct S.left j hq
  have hB : (∏ i, (S.left.intercept i).den * (S.left.slope i).den) ∣
      (∏ i, (S.left.intercept i).den * (S.left.slope i).den) *
        ∏ i, (S.right.intercept i).den * (S.right.slope i).den := dvd_mul_right _ _
  simpa [mixedRateDenominator] using h.trans hB

private lemma smallMonoid_den_dvd_mixedRateDenominator_right (S : MixedSpec)
    (j : Fin S.right.count) {q : ℚ}
    (hq : q = S.right.intercept j ∨ q = S.right.slope j) :
    q.den ∣ mixedRateDenominator S := by
  have h := smallMonoid_den_dvd_rateProduct S.right j hq
  have hB : (∏ i, (S.right.intercept i).den * (S.right.slope i).den) ∣
      (∏ i, (S.left.intercept i).den * (S.left.slope i).den) *
        ∏ i, (S.right.intercept i).den * (S.right.slope i).den := dvd_mul_left _ _
  simpa [mixedRateDenominator] using h.trans hB

private lemma smallMonoid_exists_int_mul_rate_sum {r : ℕ} (q : Fin r → ℚ)
    (mult : Fin r → ℕ) (N : ℕ) (hden : ∀ j, (q j).den ∣ N) :
    ∃ z : ℤ, (N : ℚ) * ∑ j, q j * (mult j : ℚ) = (z : ℚ) := by
  choose k hk using hden
  refine ⟨∑ j, (q j).num * k j * (mult j : ℤ), ?_⟩
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hkq : ((q j).den : ℚ) * (k j : ℚ) = (N : ℚ) := by
    exact_mod_cast (hk j).symm
  calc
    (N : ℚ) * (q j * (mult j : ℚ))
        = (q j * (q j).den) * (k j : ℚ) * (mult j : ℚ) := by
            rw [← hkq]
            ring
    _ = (((q j).num * k j * (mult j : ℤ) : ℤ) : ℚ) := by
          push_cast
          rw [Rat.mul_den_eq_num]

private lemma smallMonoid_exists_int_mul_finset_sum {ι : Type*} (N : ℚ)
    (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, ∃ z : ℤ, N * f i = (z : ℚ)) :
    ∃ z : ℤ, N * s.sum f = (z : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
      obtain ⟨za, hza⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨zs, hzs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      refine ⟨za + zs, ?_⟩
      rw [Finset.sum_insert ha, mul_add, hza, hzs, Int.cast_add]

private lemma smallMonoid_leftCost_mul (S : MixedSpec) (μ : MixedFastIndex S) :
    ∃ z : ℤ, (mixedRateDenominator S : ℚ) * mixedLeftCost S false μ = (z : ℚ) := by
  obtain ⟨z, hz⟩ := smallMonoid_exists_int_mul_rate_sum
    (fun j : Fin S.left.count => S.left.intercept j)
    (fun j => μ (Fin.castAdd S.right.count j)) (mixedRateDenominator S)
    (fun j => smallMonoid_den_dvd_mixedRateDenominator_left S j (Or.inl rfl))
  exact ⟨z, by simpa [mixedLeftCost] using hz⟩

private lemma smallMonoid_rightCost_mul (S : MixedSpec) (μ : MixedFastIndex S) :
    ∃ z : ℤ, (mixedRateDenominator S : ℚ) * mixedRightCost S false μ = (z : ℚ) := by
  obtain ⟨z, hz⟩ := smallMonoid_exists_int_mul_rate_sum
    (fun j : Fin S.right.count => S.right.intercept j)
    (fun j => μ (Fin.natAdd S.left.count j)) (mixedRateDenominator S)
    (fun j => smallMonoid_den_dvd_mixedRateDenominator_right S j (Or.inl rfl))
  exact ⟨z, by simpa [mixedRightCost] using hz⟩

private lemma smallMonoid_treeCost_fst_mul (S : MixedSpec) (T : OrderedMixedTree S)
    (g : Fin (T.eventCount + 1)) :
    ∃ z : ℤ, (mixedRateDenominator S : ℚ) * (T.cost g).1 = (z : ℚ) := by
  classical
  have hterm : ∀ parent ∈ (Finset.univ : Finset (Fin T.eventCount)),
      ∃ z : ℤ, (mixedRateDenominator S : ℚ) *
        (if g.val ≤ parent.val then mixedLeftCost S false (T.index parent)
          else mixedRightCost S false (T.index parent)) = (z : ℚ) := by
    intro parent _
    by_cases h : g.val ≤ parent.val
    · rw [ite_eq_left h]
      exact smallMonoid_leftCost_mul S (T.index parent)
    · rw [ite_eq_right h]
      exact smallMonoid_rightCost_mul S (T.index parent)
  obtain ⟨z, hz⟩ := smallMonoid_exists_int_mul_finset_sum (mixedRateDenominator S : ℚ)
    (Finset.univ : Finset (Fin T.eventCount))
    (fun parent => if g.val ≤ parent.val then mixedLeftCost S false (T.index parent)
      else mixedRightCost S false (T.index parent)) hterm
  exact ⟨z, by simpa [OrderedMixedTree.cost] using hz⟩

private lemma smallMonoid_treeCost_fst_lattice (S : MixedSpec) (T : OrderedMixedTree S)
    (g : Fin (T.eventCount + 1)) :
    ∃ z : ℤ, (T.cost g).1 = (z : ℚ) / (mixedRateDenominator S : ℚ) := by
  have hq : 0 < mixedRateDenominator S := smallMonoid_rateDenominator_pos S
  have hqne : (mixedRateDenominator S : ℚ) ≠ 0 := by
    exact_mod_cast hq.ne'
  obtain ⟨z, hz⟩ := smallMonoid_treeCost_fst_mul S T g
  exact ⟨z, (eq_div_iff hqne).mpr (by rw [mul_comm]; exact hz)⟩

private lemma smallMonoid_charge_lattice (S : MixedSpec) {ν : ℝ}
    (hν : ν ∈ smallChargeSet S) (hν0 : 0 ≤ ν) :
    ∃ p : ℕ, ν = (p : ℝ) / (mixedRateDenominator S : ℝ) := by
  rcases Set.mem_insert_iff.mp hν with hzero | htree
  · subst ν
    exact ⟨0, by simp⟩
  · rcases htree with ⟨T, hT⟩
    have hmain : ∃ j : Fin (T.eventCount + 1), mixedMainCost T.cost 0 j = ν := by
      simpa [mixedMainCharges] using hT
    rcases hmain with ⟨j, hj⟩
    obtain ⟨z, hz⟩ := smallMonoid_treeCost_fst_lattice S T j
    have hcost : ((T.cost j).1 : ℝ) = ν := by
      simpa [mixedMainCost] using hj
    have hqNat : 0 < mixedRateDenominator S := smallMonoid_rateDenominator_pos S
    have hq : 0 < (mixedRateDenominator S : ℝ) := by exact_mod_cast hqNat
    have hqQne : (mixedRateDenominator S : ℚ) ≠ 0 := by
      exact_mod_cast hqNat.ne'
    have hνrat : ν = (z : ℝ) / (mixedRateDenominator S : ℝ) := by
      calc
        ν = ((T.cost j).1 : ℝ) := hcost.symm
        _ = (z : ℝ) / (mixedRateDenominator S : ℝ) := by exact_mod_cast hz
    have hz_nonneg : (0 : ℝ) ≤ (z : ℝ) := by
      have hmul : 0 ≤ ν * (mixedRateDenominator S : ℝ) :=
        mul_nonneg hν0 hq.le
      rw [hνrat, div_mul_cancel₀ _ hq.ne'] at hmul
      exact hmul
    have hz_int : 0 ≤ z := by exact_mod_cast hz_nonneg
    have hz_nat : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hz_int)
    refine ⟨z.toNat, ?_⟩
    rw [hνrat, ← hz_nat]

private lemma smallMonoid_charge_values_finite_below (S : MixedSpec) (M : ℝ) :
    {ν : ℝ | ν ∈ smallChargeSet S ∧ 0 ≤ ν ∧ ν ≤ M}.Finite := by
  classical
  have hq : 0 < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast smallMonoid_rateDenominator_pos S
  let B : ℝ := max M 0
  obtain ⟨N, hN⟩ := exists_nat_gt (B * (mixedRateDenominator S : ℝ))
  let grid : Set ℝ :=
    (fun p : ℕ => (p : ℝ) / (mixedRateDenominator S : ℝ)) ''
      ((Finset.range N : Finset ℕ) : Set ℕ)
  have hgrid : grid.Finite :=
    (Finset.finite_toSet (Finset.range N)).image
      (fun p : ℕ => (p : ℝ) / (mixedRateDenominator S : ℝ))
  apply hgrid.subset
  intro ν hν
  rcases hν with ⟨hcharge, hν0, hνM⟩
  obtain ⟨p, rfl⟩ := smallMonoid_charge_lattice S hcharge hν0
  have hpbound : (p : ℝ) ≤ B * (mixedRateDenominator S : ℝ) := by
    have hdiv : (p : ℝ) / (mixedRateDenominator S : ℝ) ≤ M := hνM
    have hpM : (p : ℝ) ≤ M * (mixedRateDenominator S : ℝ) :=
      (div_le_iff₀ hq).mp hdiv
    exact hpM.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) hq.le)
  have hpN : p < N := by
    exact_mod_cast lt_of_le_of_lt hpbound hN
  exact ⟨p, Finset.mem_range.mpr hpN, rfl⟩

private theorem smallMonoid_exponent_pos_of_first {m : ℕ} (x : Space m) (j : Fin m)
    (hzero : ∀ i : Fin m, i < j → x i = 0) (hpos : 0 < x j) :
    0 < exponentOfCoordinates m x := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
      rw [← exponentOfCoordinates_zero (m + 1)]
      change toLex ((0 : Space (m + 1)) 0,
          exponentOfCoordinates m (Fin.tail (0 : Space (m + 1)))) <
        toLex (x 0, exponentOfCoordinates m (Fin.tail x))
      rw [show (0 : Space (m + 1)) 0 = (0 : ℝ) from rfl]
      rw [show Fin.tail (0 : Space (m + 1)) = (0 : Space m) by
        ext i
        simp [Fin.tail]]
      rw [exponentOfCoordinates_zero, Prod.Lex.toLex_lt_toLex]
      by_cases hj : j = 0
      · exact Or.inl (by simpa [hj] using hpos)
      · refine Or.inr ⟨?_, ?_⟩
        · have h0j : (0 : Fin (m + 1)) < j := by
            have : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
            exact this
          exact (hzero 0 h0j).symm
        · have hv : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
          let j' : Fin m := ⟨j.val - 1, by omega⟩
          have hj' : j'.succ = j := by
            apply Fin.ext
            rw [Fin.val_succ]
            show j'.val + 1 = j.val
            have : j'.val = j.val - 1 := rfl
            rw [this]
            exact Nat.sub_add_cancel (Nat.succ_le_of_lt hv)
          apply ih (Fin.tail x) j'
          · intro i hi
            have his : i.succ < j := by
              rw [← hj']
              exact Fin.succ_lt_succ_iff.mpr hi
            simpa [Fin.tail] using hzero i.succ his
          · simpa [Fin.tail, hj'] using hpos

private lemma smallMonoid_smallOmega_pos (S : MixedSpec) : 0 < (smallOmega S : ℝ) := by
  have hq := smallMonoid_rateDenominator_pos S
  have hqQ : (0 : ℚ) < (mixedRateDenominator S : ℚ) := by exact_mod_cast hq
  have hω : (0 : ℚ) < 1 / (mixedRateDenominator S : ℚ) := one_div_pos.mpr hqQ
  change 0 < ((1 / (mixedRateDenominator S : ℚ) : ℚ) : ℝ)
  exact_mod_cast hω

private lemma smallMonoid_leading_order {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) : g.leadingNode 0 < g.leadingNode 1 := by
  simpa [otherMixedClock] using g.dominant_earlier

private lemma smallMonoid_leading_node_le {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (c : Fin 2) :
    g.leadingNode 0 ≤ g.leadingNode c := by
  fin_cases c
  · exact le_rfl
  · exact (smallMonoid_leading_order g).le

private lemma smallMonoid_row_support_leading {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (c : Fin 2) (l : Fin m)
    (hl : g.clockRow c l ≠ 0) : g.leadingNode c ≤ l := by
  by_contra h
  have hlt : l < g.leadingNode c := lt_of_not_ge h
  exact hl (by simpa [MixedUnbalancedGeometry.clockRow] using g.leading_before c l hlt)

private lemma smallMonoid_slot_before {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (s : FastSlotIndex g)
    {l : Fin m} (hl : l < g.leadingNode 0) :
    smallSlotExponent g ν s.1 l = 0 := by
  rcases s with ⟨slot, hslot⟩
  have hlead := smallMonoid_leading_order g
  cases slot with
  | charge =>
      have hother : l < g.leadingNode 1 := hl.trans hlead
      have htri : F.coefficient (g.leadingNode 0) l = 0 :=
        F.triangular (g.leadingNode 0) l (le_of_lt hl)
      simp [smallSlotExponent, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        MixedUnbalancedGeometry.clockRow, otherMixedClock,
        g.leading_before 0 l hl, htri, g.leading_before 1 l hother]
  | shift =>
      have hother : l < g.leadingNode 1 := hl.trans hlead
      simp [smallSlotExponent, fastSlotExponent, MixedUnbalancedGeometry.clockRow,
        otherMixedClock, g.leading_before 1 l hother]
  | shiftNode q =>
      have hrow : g.clockRow 1 q ≠ 0 := hslot
      have hq : g.leadingNode 1 ≤ q := smallMonoid_row_support_leading g 1 q hrow
      have hlt : l < q := lt_of_lt_of_le (hl.trans hlead) hq
      have htri : F.coefficient q l = 0 := F.triangular q l (le_of_lt hlt)
      simp [smallSlotExponent, fastSlotExponent, MixedUnbalancedGeometry.clockRow,
        otherMixedClock, g.leading_before 1 l (hl.trans hlead), htri]
  | shiftOrdinary =>
      have hother : l < g.leadingNode 1 := hl.trans hlead
      simp [smallSlotExponent, fastSlotExponent, MixedUnbalancedGeometry.clockRow,
        otherMixedClock, g.leading_before 1 l hother]
  | inverse =>
      have hratio : l < g.ratioNode := lt_trans hl g.leading_lt_ratio
      have htri : F.coefficient g.ratioNode l = 0 :=
        F.triangular g.ratioNode l (le_of_lt hratio)
      simp [smallSlotExponent, fastSlotExponent, htri]
  | thetaNode c q =>
      rcases hslot with ⟨hrow, _⟩
      have hc : g.leadingNode 0 ≤ g.leadingNode c := smallMonoid_leading_node_le g c
      have hq : g.leadingNode c ≤ q := smallMonoid_row_support_leading g c q hrow
      have hfirst : F.coefficient (g.leadingNode c) l = 0 :=
        F.triangular (g.leadingNode c) l ((le_of_lt hl).trans hc)
      have hsecond : F.coefficient q l = 0 :=
        F.triangular q l (((le_of_lt hl).trans hc).trans hq)
      simp [smallSlotExponent, fastSlotExponent, hfirst, hsecond]
  | thetaOrdinary c =>
      have hc : g.leadingNode 0 ≤ g.leadingNode c := smallMonoid_leading_node_le g c
      have htri : F.coefficient (g.leadingNode c) l = 0 :=
        F.triangular (g.leadingNode c) l ((le_of_lt hl).trans hc)
      simp [smallSlotExponent, fastSlotExponent, htri]
  | leadInverse c =>
      have hc : g.leadingNode 0 ≤ g.leadingNode c := smallMonoid_leading_node_le g c
      have htri : F.coefficient (g.leadingNode c) l = 0 :=
        F.triangular (g.leadingNode c) l ((le_of_lt hl).trans hc)
      simp [smallSlotExponent, fastSlotExponent, htri]

private lemma smallMonoid_slot_at_leading {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (s : FastSlotIndex g) :
    smallSlotExponent g ν s.1 (g.leadingNode 0) =
      if s.1 = .charge then fastChargeWeight ν * g.leadingCoeff 0 else 0 := by
  rcases s with ⟨slot, hslot⟩
  have hlead := smallMonoid_leading_order g
  cases slot with
  | charge =>
      have hother : g.leadingNode 0 < g.leadingNode 1 := hlead
      have htri : F.coefficient (g.leadingNode 0) (g.leadingNode 0) = 0 :=
        F.triangular (g.leadingNode 0) (g.leadingNode 0) le_rfl
      simp [smallSlotExponent, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        MixedUnbalancedGeometry.clockRow, MixedUnbalancedGeometry.leadingCoeff,
        otherMixedClock, htri, g.leading_before 1 _ hother]
  | shift =>
      have hother := hlead
      simp [smallSlotExponent, fastSlotExponent, MixedUnbalancedGeometry.clockRow,
        otherMixedClock, g.leading_before 1 _ hother]
  | shiftNode q =>
      have hrow : g.clockRow 1 q ≠ 0 := hslot
      have hq : g.leadingNode 1 ≤ q := smallMonoid_row_support_leading g 1 q hrow
      have htri : F.coefficient q (g.leadingNode 0) = 0 :=
        F.triangular q (g.leadingNode 0) ((le_of_lt hlead).trans hq)
      simp [smallSlotExponent, fastSlotExponent, MixedUnbalancedGeometry.clockRow,
        otherMixedClock, g.leading_before 1 _ hlead, htri]
  | shiftOrdinary =>
      simp [smallSlotExponent, fastSlotExponent, MixedUnbalancedGeometry.clockRow,
        otherMixedClock, g.leading_before 1 _ hlead]
  | inverse =>
      have htri : F.coefficient g.ratioNode (g.leadingNode 0) = 0 :=
        F.triangular g.ratioNode (g.leadingNode 0) (le_of_lt g.leading_lt_ratio)
      simp [smallSlotExponent, fastSlotExponent, htri]
  | thetaNode c q =>
      rcases hslot with ⟨hrow, _⟩
      have hc : g.leadingNode 0 ≤ g.leadingNode c := smallMonoid_leading_node_le g c
      have hq : g.leadingNode c ≤ q := smallMonoid_row_support_leading g c q hrow
      have hfirst : F.coefficient (g.leadingNode c) (g.leadingNode 0) = 0 :=
        F.triangular (g.leadingNode c) (g.leadingNode 0) hc
      have hsecond : F.coefficient q (g.leadingNode 0) = 0 :=
        F.triangular q (g.leadingNode 0) (hc.trans hq)
      simp [smallSlotExponent, fastSlotExponent, hfirst, hsecond]
  | thetaOrdinary c =>
      have hc : g.leadingNode 0 ≤ g.leadingNode c := smallMonoid_leading_node_le g c
      have htri : F.coefficient (g.leadingNode c) (g.leadingNode 0) = 0 :=
        F.triangular (g.leadingNode c) (g.leadingNode 0) hc
      simp [smallSlotExponent, fastSlotExponent, htri]
  | leadInverse c =>
      have hc : g.leadingNode 0 ≤ g.leadingNode c := smallMonoid_leading_node_le g c
      have htri : F.coefficient (g.leadingNode c) (g.leadingNode 0) = 0 :=
        F.triangular (g.leadingNode c) (g.leadingNode 0) hc
      simp [smallSlotExponent, fastSlotExponent, htri]

private lemma smallMonoid_slot_exponent_pos {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {ν : ℝ} (hν : 0 ≤ ν) (s : FastSlotIndex g) :
    0 < exponentOfCoordinates m (smallSlotExponent g ν s.1) := by
  rcases s with ⟨slot, hslot⟩
  cases slot with
  | charge =>
      have hweight : 0 < fastChargeWeight ν := by
        by_cases hν0 : ν = 0
        · simp [fastChargeWeight, hν0]
        · have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
          simpa [fastChargeWeight, hν0] using hνpos
      apply smallMonoid_exponent_pos_of_first _ (g.leadingNode 0)
        (fun i hi => smallMonoid_slot_before g ν ⟨.charge, hslot⟩ hi)
      have hcoord := smallMonoid_slot_at_leading g ν ⟨.charge, hslot⟩
      have hcoord' : smallSlotExponent g ν .charge (g.leadingNode 0) =
          fastChargeWeight ν * g.leadingCoeff 0 := by simpa using hcoord
      rw [hcoord']
      exact mul_pos hweight (g.leading_pos 0)
  | shift =>
      have hfast := fastSlot_exponent_pos g (smallMonoid_smallOmega_pos S) hν ⟨.shift, hslot⟩
      simpa [smallSlotExponent, fastSlotExponent] using hfast
  | shiftNode l =>
      have hfast := fastSlot_exponent_pos g (smallMonoid_smallOmega_pos S) hν ⟨.shiftNode l, hslot⟩
      simpa [smallSlotExponent, fastSlotExponent] using hfast
  | shiftOrdinary =>
      have hfast := fastSlot_exponent_pos g (smallMonoid_smallOmega_pos S) hν ⟨.shiftOrdinary, hslot⟩
      simpa [smallSlotExponent, fastSlotExponent] using hfast
  | inverse =>
      have hfast := fastSlot_exponent_pos g (smallMonoid_smallOmega_pos S) hν ⟨.inverse, hslot⟩
      simpa [smallSlotExponent, fastSlotExponent] using hfast
  | thetaNode c l =>
      have hfast := fastSlot_exponent_pos g (smallMonoid_smallOmega_pos S) hν ⟨.thetaNode c l, hslot⟩
      simpa [smallSlotExponent, fastSlotExponent] using hfast
  | thetaOrdinary c =>
      have hfast := fastSlot_exponent_pos g (smallMonoid_smallOmega_pos S) hν ⟨.thetaOrdinary c, hslot⟩
      simpa [smallSlotExponent, fastSlotExponent] using hfast
  | leadInverse c =>
      have hfast := fastSlot_exponent_pos g (smallMonoid_smallOmega_pos S) hν ⟨.leadInverse c, hslot⟩
      simpa [smallSlotExponent, fastSlotExponent] using hfast

private lemma smallMonoid_noncharge_slot_irrelevant
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) {s : FastSlot m} (hs : s ≠ .charge) :
    smallSlotExponent g ν s = smallSlotExponent g 0 s := by
  cases s with
  | charge => exact (hs rfl).elim
  | shift => rfl
  | shiftNode l => rfl
  | shiftOrdinary => rfl
  | inverse => rfl
  | thetaNode c l => rfl
  | thetaOrdinary c => rfl
  | leadInverse c => rfl

private theorem smallMonoid_exponentImage_prefixLeftFinite
    {m : ℕ} (E : Set (Space m)) (j : Fin m)
    (hzero : ∀ x ∈ E, ∀ i : Fin m, i < j → x i = 0)
    (hbounded : ∀ M : ℝ, ((fun x : Space m => x j) '' E ∩ Set.Iic M).Finite)
    (hfiber : ∀ a : ℝ, {x : Space m | x ∈ E ∧ x j = a}.Finite) :
    Retest.PrefixLeftFinite (exponentOfCoordinates m '' E) := by
  classical
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
      by_cases hj0 : j = 0
      · subst j
        constructor
        · intro M
          have heq : Retest.headSupport (exponentOfCoordinates (m + 1) '' E) =
              (fun x : Space (m + 1) => x 0) '' E := by
            ext a
            constructor
            · rintro ⟨e, ⟨x, hx, hxe⟩, hea⟩
              subst e
              exact ⟨x, hx, by simpa [exponentOfCoordinates, ofLex_toLex] using hea⟩
            · rintro ⟨x, hx, hxa⟩
              refine ⟨exponentOfCoordinates (m + 1) x, ⟨x, hx, rfl⟩, ?_⟩
              simpa [exponentOfCoordinates, ofLex_toLex] using hxa
          rw [heq]
          exact hbounded M
        · intro a
          apply Retest.PrefixLeftFinite.of_finite
          apply (((hfiber a).image Fin.tail).image (exponentOfCoordinates m)).subset
          intro x hx
          change toLex (a, x) ∈ exponentOfCoordinates (m + 1) '' E at hx
          rcases hx with ⟨y, hy, hxy⟩
          have hp : (y 0, exponentOfCoordinates m (Fin.tail y)) = (a, x) := by
            simpa [exponentOfCoordinates] using congrArg ofLex hxy
          rcases Prod.mk.inj hp with ⟨hy0, hytail⟩
          exact ⟨Fin.tail y, ⟨y, ⟨hy, hy0⟩, rfl⟩, hytail⟩
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h)
        let j' : Fin m := ⟨j.val - 1, by omega⟩
        have hj' : j'.succ = j := by
          apply Fin.ext
          simp [j']
          omega
        have hhead : ∀ M : ℝ,
            (Retest.headSupport (exponentOfCoordinates (m + 1) '' E) ∩
              Set.Iic M).Finite := by
          intro M
          apply (Set.finite_singleton (0 : ℝ)).subset
          intro a ha
          rcases ha.1 with ⟨e, he, rfl⟩
          rcases he with ⟨x, hx, rfl⟩
          have h0j : (0 : Fin (m + 1)) < j := by exact hjpos
          simpa [exponentOfCoordinates] using hzero x hx 0 h0j
        have htail : ∀ a : ℝ,
            Retest.PrefixLeftFinite
              (Retest.tailSupport (exponentOfCoordinates (m + 1) '' E) a) := by
          intro a
          by_cases ha : a = 0
          · subst a
            have hzero' : ∀ x ∈ Fin.tail '' E, ∀ i : Fin m, i < j' → x i = 0 := by
              intro x hx i hi
              rcases hx with ⟨y, hy, rfl⟩
              have his : i.succ < j := by
                rw [← hj']
                exact Fin.succ_lt_succ_iff.mpr hi
              simpa [Fin.tail] using hzero y hy i.succ his
            have hbounded' : ∀ M : ℝ,
                ((fun x : Space m => x j') '' (Fin.tail '' E) ∩ Set.Iic M).Finite := by
              intro M
              have himage : (fun x : Space m => x j') '' (Fin.tail '' E) ⊆
                  (fun x : Space (m + 1) => x j) '' E := by
                rintro a ⟨x, ⟨y, hy, rfl⟩, rfl⟩
                refine ⟨y, hy, ?_⟩
                simpa [Fin.tail, ← hj']
              exact (hbounded M).subset (by
                rintro a ⟨ha, haM⟩
                exact ⟨himage ha, haM⟩)
            have hfiber' : ∀ a : ℝ,
                {x : Space m | x ∈ Fin.tail '' E ∧ x j' = a}.Finite := by
              intro a
              apply ((hfiber a).image Fin.tail).subset
              rintro x ⟨⟨y, hy, rfl⟩, hya⟩
              refine ⟨y, ⟨hy, ?_⟩, rfl⟩
              simpa [Fin.tail, ← hj'] using hya
            have hrecursive := ih (Fin.tail '' E) j' hzero' hbounded' hfiber'
            apply hrecursive.mono
            intro x hx
            change toLex (0, x) ∈ exponentOfCoordinates (m + 1) '' E
                at hx
            rcases hx with ⟨y, hy, hxy⟩
            have hp : (y 0, exponentOfCoordinates m (Fin.tail y)) = (0, x) := by
              simpa [exponentOfCoordinates] using congrArg ofLex hxy
            rcases Prod.mk.inj hp with ⟨hy0, hytail⟩
            exact ⟨Fin.tail y, ⟨y, hy, rfl⟩, hytail⟩
          · apply Retest.PrefixLeftFinite.mono
              (Retest.PrefixLeftFinite.of_finite Set.finite_empty)
            intro x hx
            change toLex (a, x) ∈ exponentOfCoordinates (m + 1) '' E at hx
            rcases hx with ⟨y, hy, hxy⟩
            have hp : (y 0, exponentOfCoordinates m (Fin.tail y)) = (a, x) := by
              simpa [exponentOfCoordinates] using congrArg ofLex hxy
            rcases Prod.mk.inj hp with ⟨hy0, _⟩
            exact ha (hy0.symm.trans (hzero y hy 0 hjpos))
        exact ⟨hhead, htail⟩

/-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem smallPreChart_monoid_finite {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) :
    Retest.PrefixLeftFinite
      (SetLike.coe
        (AddSubmonoid.closure
          {e : Retest.FlagExponent m |
            ∃ ν ∈ smallChargeSet S,
              ∃ (hν : 0 ≤ ν) (t : Fin (smallBasePres g (fastChartData A) ν hν).count),
                e = exponentOfCoordinates m ((smallBasePres g (fastChartData A) ν hν).exponent t)})) := by
  classical
  let E : Set (Space m) :=
    {x | ∃ ν ∈ smallChargeSet S, ∃ (hν : 0 ≤ ν) (s : FastSlotIndex g),
      x = smallSlotExponent g ν s.1}
  have hgen :
      {e : Retest.FlagExponent m |
        ∃ ν ∈ smallChargeSet S,
          ∃ (hν : 0 ≤ ν) (t : Fin (smallBasePres g (fastChartData A) ν hν).count),
            e = exponentOfCoordinates m ((smallBasePres g (fastChartData A) ν hν).exponent t)} =
        exponentOfCoordinates m '' E := by
    ext e
    constructor
    · rintro ⟨ν, hνS, hν, t, he⟩
      refine ⟨smallSlotExponent g ν ((fastSlotEquiv g).symm t).1,
        ⟨ν, hνS, hν, (fastSlotEquiv g).symm t, rfl⟩, ?_⟩
      change e = exponentOfCoordinates m
        (smallSlotExponent g ν ((fastSlotEquiv g).symm t).1) at he
      exact he.symm
    · rintro ⟨x, hx, hxe⟩
      rcases hx with ⟨ν, hνS, hν, s, rfl⟩
      refine ⟨ν, hνS, hν, fastSlotEquiv g s, ?_⟩
      change e = exponentOfCoordinates m
        (smallSlotExponent g ν ((fastSlotEquiv g).symm (fastSlotEquiv g s)).1)
      simp only [Equiv.symm_apply_apply]
      exact hxe.symm
  have hzero : ∀ x ∈ E, ∀ i : Fin m, i < g.leadingNode 0 → x i = 0 := by
    rintro x ⟨ν, hνS, hν, s, rfl⟩ i hi
    exact smallMonoid_slot_before g ν s hi
  have hbounded : ∀ M : ℝ,
      ((fun x : Space m => x (g.leadingNode 0)) '' E ∩ Set.Iic M).Finite := by
    intro M
    let cutoff : ℝ := max 0 (M / g.leadingCoeff 0)
    let charges : Set ℝ := {ν | ν ∈ smallChargeSet S ∧ 0 ≤ ν ∧ ν ≤ cutoff}
    have hcharges : charges.Finite := by
      exact smallMonoid_charge_values_finite_below S cutoff
    let chargeHeads : Set ℝ := (fun ν : ℝ => ν * g.leadingCoeff 0) '' charges
    let heads : Set ℝ := (Set.singleton 0 ∪ Set.singleton (g.leadingCoeff 0)) ∪ chargeHeads
    have hheads : heads.Finite := by
      exact (Set.finite_singleton 0).union (Set.finite_singleton (g.leadingCoeff 0)) |>.union
        (hcharges.image fun ν => ν * g.leadingCoeff 0)
    apply hheads.subset
    rintro v ⟨⟨x, hx, rfl⟩, hvM⟩
    rcases hx with ⟨ν, hνS, hν, s, rfl⟩
    rcases s with ⟨slot, hslot⟩
    have hcoord := smallMonoid_slot_at_leading g ν ⟨slot, hslot⟩
    cases slot with
    | charge =>
        change smallSlotExponent g ν .charge (g.leadingNode 0) ∈ heads
        change smallSlotExponent g ν .charge (g.leadingNode 0) ≤ M at hvM
        by_cases hν0 : ν = 0
        · have heq : smallSlotExponent g ν .charge (g.leadingNode 0) = g.leadingCoeff 0 := by
            simpa [hν0, fastChargeWeight] using hcoord
          rw [heq]
          exact Or.inl (Or.inr rfl)
        · have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
          have heq : smallSlotExponent g ν .charge (g.leadingNode 0) = ν * g.leadingCoeff 0 := by
            simpa [fastChargeWeight, hν0] using hcoord
          have hνmul : ν * g.leadingCoeff 0 ≤ M := by
            rw [heq] at hvM
            exact hvM
          have hνcut : ν ≤ cutoff := by
            dsimp [cutoff]
            have hνle : ν ≤ M / g.leadingCoeff 0 :=
              (le_div_iff₀ (g.leading_pos 0)).mpr hνmul
            exact hνle.trans (le_max_right _ _)
          have hmem : ν ∈ charges := ⟨hνS, hν, hνcut⟩
          rw [heq]
          change ν * g.leadingCoeff 0 ∈ heads
          right
          exact ⟨ν, hmem, rfl⟩
    | shift =>
        change smallSlotExponent g ν .shift (g.leadingNode 0) ∈ heads
        have heq : smallSlotExponent g ν .shift (g.leadingNode 0) = 0 := by
          simpa using hcoord
        rw [heq]
        exact Or.inl (Or.inl rfl)
    | shiftNode l =>
        change smallSlotExponent g ν (.shiftNode l) (g.leadingNode 0) ∈ heads
        have heq : smallSlotExponent g ν (.shiftNode l) (g.leadingNode 0) = 0 := by
          simpa using hcoord
        rw [heq]
        exact Or.inl (Or.inl rfl)
    | shiftOrdinary =>
        change smallSlotExponent g ν .shiftOrdinary (g.leadingNode 0) ∈ heads
        have heq : smallSlotExponent g ν .shiftOrdinary (g.leadingNode 0) = 0 := by
          simpa using hcoord
        rw [heq]
        exact Or.inl (Or.inl rfl)
    | inverse =>
        change smallSlotExponent g ν .inverse (g.leadingNode 0) ∈ heads
        have heq : smallSlotExponent g ν .inverse (g.leadingNode 0) = 0 := by
          simpa using hcoord
        rw [heq]
        exact Or.inl (Or.inl rfl)
    | thetaNode c l =>
        change smallSlotExponent g ν (.thetaNode c l) (g.leadingNode 0) ∈ heads
        have heq : smallSlotExponent g ν (.thetaNode c l) (g.leadingNode 0) = 0 := by
          simpa using hcoord
        rw [heq]
        exact Or.inl (Or.inl rfl)
    | thetaOrdinary c =>
        change smallSlotExponent g ν (.thetaOrdinary c) (g.leadingNode 0) ∈ heads
        have heq : smallSlotExponent g ν (.thetaOrdinary c) (g.leadingNode 0) = 0 := by
          simpa using hcoord
        rw [heq]
        exact Or.inl (Or.inl rfl)
    | leadInverse c =>
        change smallSlotExponent g ν (.leadInverse c) (g.leadingNode 0) ∈ heads
        have heq : smallSlotExponent g ν (.leadInverse c) (g.leadingNode 0) = 0 := by
          simpa using hcoord
        rw [heq]
        exact Or.inl (Or.inl rfl)
  have hfiber : ∀ a : ℝ,
      {x : Space m | x ∈ E ∧ x (g.leadingNode 0) = a}.Finite := by
    intro a
    let cutoff : ℝ := max 0 (a / g.leadingCoeff 0)
    let charges : Set ℝ := {ν | ν ∈ smallChargeSet S ∧ 0 ≤ ν ∧ ν ≤ cutoff}
    have hcharges : charges.Finite := by
      exact smallMonoid_charge_values_finite_below S cutoff
    let baseSlots : Set (Space m) :=
      (fun s : FastSlotIndex g => smallSlotExponent g 0 s.1) '' Set.univ
    let chargeSlots : Set (Space m) :=
      (fun ν : ℝ => smallSlotExponent g ν .charge) '' charges
    let slots : Set (Space m) := baseSlots ∪ chargeSlots
    have hbase : baseSlots.Finite := (Set.finite_univ : (Set.univ : Set (FastSlotIndex g)).Finite).image
      (fun s : FastSlotIndex g => smallSlotExponent g 0 s.1)
    have hcharge : chargeSlots.Finite := hcharges.image (fun ν => smallSlotExponent g ν .charge)
    have hslots : slots.Finite := hbase.union hcharge
    apply hslots.subset
    rintro x ⟨hxE, hxa⟩
    rcases hxE with ⟨ν, hνS, hν, s, rfl⟩
    rcases s with ⟨slot, hslot⟩
    have hcoord := smallMonoid_slot_at_leading g ν ⟨slot, hslot⟩
    by_cases hcharge : slot = .charge
    · subst slot
      by_cases hν0 : ν = 0
      · have hcut : ν ≤ cutoff := by simp [cutoff, hν0]
        have hmem : ν ∈ charges := ⟨hνS, hν, hcut⟩
        change smallSlotExponent g ν .charge ∈ slots
        right
        exact ⟨ν, hmem, rfl⟩
      · have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
        have heq : ν * g.leadingCoeff 0 = a := by
          simpa [fastChargeWeight, hν0] using hcoord.symm.trans hxa
        have hνeq : ν = a / g.leadingCoeff 0 := by
          calc
            ν = (ν * g.leadingCoeff 0) / g.leadingCoeff 0 := by
              simpa [MixedUnbalancedGeometry.leadingCoeff, mul_comm] using
                (mul_div_cancel_left₀ ν (ne_of_gt (g.leading_pos 0))).symm
            _ = a / g.leadingCoeff 0 := by rw [heq]
        have hcut : ν ≤ cutoff := by
          rw [hνeq]
          exact le_max_right _ _
        have hmem : ν ∈ charges := ⟨hνS, hν, hcut⟩
        change smallSlotExponent g ν .charge ∈ slots
        right
        exact ⟨ν, hmem, rfl⟩
    · have hsame := smallMonoid_noncharge_slot_irrelevant g ν hcharge
      change smallSlotExponent g ν slot ∈ slots
      left
      exact ⟨⟨slot, hslot⟩, Set.mem_univ _, hsame.symm⟩
  have hgenFinite : Retest.PrefixLeftFinite (exponentOfCoordinates m '' E) :=
    smallMonoid_exponentImage_prefixLeftFinite E (g.leadingNode 0) hzero hbounded hfiber
  have hpos : ∀ e ∈ exponentOfCoordinates m '' E, 0 < e := by
    intro e he
    rcases he with ⟨x, hx, rfl⟩
    rcases hx with ⟨ν, hνS, hν, s, rfl⟩
    exact smallMonoid_slot_exponent_pos g hν s
  rw [hgen]
  exact hgenFinite.addSubmonoid_closure hpos

end Hilbert16.MixedLayers

import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-!
# The retained shifts vanish before the outer lead
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/- Proof sketch. Source: `06-additive.tex:1253–1269,1420–1430`. The coordinates `< i` (`i = additiveOuterLeadNode hmodel G`) of
the charge shift vanish (leading coordinates of the outer primary, and of the inner primary, whose lead is `> i`), and those
of `F.coefficient u` for the nodes `u ≥ i` met in the prefactor and geometric exponents vanish (flag order, as in
`additiveTerminalArray_late_before_lead`). The set of exponents vanishing below `i` is an additive submonoid
(`exponentCoordinates` is additive), so it contains the closure and the translates. -/
private theorem exponentCoordinates_add_prefix_local :
    ∀ (m' : ℕ) (g h : Retest.FlagExponent m') (j : Fin m'),
      exponentCoordinates m' (g + h) j =
        exponentCoordinates m' g j + exponentCoordinates m' h j
  | 0, _, _, j => Fin.elim0 j
  | m' + 1, g, h, j => by
      refine Fin.cases ?_ ?_ j
      · simp only [exponentCoordinates, Fin.cons_zero]
        rfl
      · intro u
        simp only [exponentCoordinates, Fin.cons_succ]
        exact exponentCoordinates_add_prefix_local m' (ofLex g).2 (ofLex h).2 u

private theorem coefficient_zero_before_prefix_lead (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) {u j : Fin m}
    (hui : additiveOuterLeadNode hmodel G ≤ u)
    (hji : j < additiveOuterLeadNode hmodel G) : F.coefficient u j = 0 := by
  exact F.triangular u j (le_trans (le_of_lt hji) hui)

private theorem chargeBaseShift_zero_before_prefix_lead (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) {j : Fin m}
    (hji : j < additiveOuterLeadNode hmodel G) : chargeBaseShift hmodel G j = 0 := by
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  have hP1_low : ∀ u, u < i → P1.coefficient u = 0 :=
    (Classical.choose_spec P1.positive_leading).2
  unfold chargeBaseShift
  cases hc : G.clockExpression 0 with
  | ordinary _ => exact hP1_low j hji
  | primary r0 =>
      have hil : i < primaryLead (G.primary r0) :=
        (inner_retirement_order_local hmodel G hc).1
      have hP0_low : ∀ u, u < primaryLead (G.primary r0) →
          (G.primary r0).coefficient u = 0 :=
        (Classical.choose_spec (G.primary r0).positive_leading).2
      change P1.coefficient j - (G.primary r0).coefficient j = 0
      rw [hP1_low j hji, hP0_low j (lt_trans hji hil), sub_zero]

private theorem logChoiceShift_zero_before_prefix_lead (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) (uLead : Fin m)
    (hulead : additiveOuterLeadNode hmodel G ≤ uLead)
    (δ : Option (Fin m)) {j : Fin m}
    (hji : j < additiveOuterLeadNode hmodel G) : logChoiceShift F uLead δ j = 0 := by
  cases δ with
  | none => rfl
  | some v =>
      by_cases hnonzero : F.coefficient uLead v ≠ 0
      · have huv : uLead < v := by
          by_contra hnot
          exact hnonzero (F.triangular uLead v (le_of_not_gt hnot))
        have hzero : F.coefficient v j = 0 :=
          coefficient_zero_before_prefix_lead hmodel G
            (le_trans hulead (le_of_lt huv)) hji
        simp [logChoiceShift, hnonzero, hzero]
      · simp [logChoiceShift, hnonzero]

private theorem largePrefactorShift_zero_before_prefix_lead_of_late
    (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m))
    (δ : Fin π.2.2.2 → Option (Fin m)) {j : Fin m}
    (hji : j < additiveOuterLeadNode hmodel G)
    (hlate : additiveOuterLeadNode hmodel G ≤ primaryLead (G.primary r0)) :
    largePrefactorShift hmodel X G r0 n' π γ δ j = 0 := by
  let i := additiveOuterLeadNode hmodel G
  let l := primaryLead (G.primary r0)
  have hcharge := chargeBaseShift_zero_before_prefix_lead hmodel G hji
  have hci : F.coefficient i j = 0 := F.triangular i j (le_of_lt hji)
  have hcl : F.coefficient l j = 0 :=
    coefficient_zero_before_prefix_lead hmodel G hlate hji
  have hgamma : (∑ t : Fin π.2.2.1, logChoiceShift F l (γ t)) j = 0 := by
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro t ht
    exact logChoiceShift_zero_before_prefix_lead hmodel G l hlate (γ t) hji
  have hdelta : (∑ t : Fin π.2.2.2, logChoiceShift F i (δ t)) j = 0 := by
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro t ht
    exact logChoiceShift_zero_before_prefix_lead hmodel G i le_rfl (δ t) hji
  unfold largePrefactorShift
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  rw [hcharge, hcl, hci, hgamma, hdelta]
  simp

private theorem innerLeadCoeff_zero_before_prefix_lead (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount} (hclock : G.clockExpression 0 = .primary r0)
    {j : Fin m} (hji : j < additiveOuterLeadNode hmodel G) :
    F.coefficient (primaryLead (G.primary r0)) j = 0 := by
  have hil : additiveOuterLeadNode hmodel G < primaryLead (G.primary r0) :=
    (inner_retirement_order_local hmodel G hclock).1
  exact F.triangular _ _ (le_of_lt (lt_trans hji hil))

private theorem additiveGeomScalarExp_zero_before_prefix_lead (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (idx : ℕ)
    {j : Fin m} (hji : j < additiveOuterLeadNode hmodel G) :
    additiveGeomScalarExp hmodel X G idx j = 0 := by
  let i := additiveOuterLeadNode hmodel G
  have hi : F.coefficient i j = 0 := F.triangular i j (le_of_lt hji)
  cases idx with
  | zero => simp [additiveGeomScalarExp, i, hi]
  | succ idx =>
    cases idx with
    | zero => simp [additiveGeomScalarExp, i, hi]
    | succ idx =>
      cases idx with
      | zero =>
        cases hclock : G.clockExpression 0 with
        | ordinary _ => simp [additiveGeomScalarExp, hclock, i, hi]
        | primary r0 =>
          have hl := innerLeadCoeff_zero_before_prefix_lead hmodel G hclock hji
          simp [additiveGeomScalarExp, hclock, i, hi, hl]
      | succ idx =>
        cases idx with
        | zero =>
          cases hclock : G.clockExpression 0 with
          | ordinary _ => simp [additiveGeomScalarExp, hclock, i, hi]
          | primary r0 =>
            have hl := innerLeadCoeff_zero_before_prefix_lead hmodel G hclock hji
            simp [additiveGeomScalarExp, hclock, i, hi, hl]
        | succ idx =>
          cases idx with
          | zero =>
            cases hclock : G.clockExpression 0 with
            | ordinary _ => simp [additiveGeomScalarExp, hclock, i, hi]
            | primary r0 =>
              have hl := innerLeadCoeff_zero_before_prefix_lead hmodel G hclock hji
              simp [additiveGeomScalarExp, hclock, i, hi, hl]
          | succ idx =>
            cases hclock : G.clockExpression 0 with
            | ordinary _ => simp [additiveGeomScalarExp, hclock, i, hi]
            | primary r0 =>
              have hl := innerLeadCoeff_zero_before_prefix_lead hmodel G hclock hji
              simp [additiveGeomScalarExp, hclock, i, hi, hl]

private theorem additiveGeomBlockExp_zero_before_prefix_lead (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : ℕ) (u : Fin m)
    {j : Fin m} (hji : j < additiveOuterLeadNode hmodel G) :
    additiveGeomBlockExp hmodel X G blk u j = 0 := by
  classical
  let i := additiveOuterLeadNode hmodel G
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  have hi : F.coefficient i j = 0 := F.triangular i j (le_of_lt hji)
  have hcoeff : ∀ v, i ≤ v → F.coefficient v j = 0 := by
    intro v hiv
    exact coefficient_zero_before_prefix_lead hmodel G hiv hji
  cases hclock : G.clockExpression 0 with
  | ordinary _ =>
      have hzero0 : (if i < u ∧ P1.coefficient u ≠ 0 then
          F.coefficient i - F.coefficient u else F.coefficient i) j = 0 := by
        split_ifs with h
        · have hu := hcoeff u (le_of_lt h.1)
          simp [Pi.sub_apply, hi, hu]
        · exact hi
      have hzero1 : (if F.coefficient i u ≠ 0 then
          (1 / (X.denominator : ℝ)) • F.coefficient i - F.coefficient u
          else F.coefficient i) j = 0 := by
        split_ifs with h
        · have hiu : i < u := by
            by_contra hnot
            exact h (F.triangular i u (le_of_not_gt hnot))
          have hu := hcoeff u (le_of_lt hiu)
          simp [Pi.sub_apply, Pi.smul_apply, hi, hu]
        · exact hi
      by_cases hb0 : blk = 0
      · simpa [additiveGeomBlockExp, hclock, i, P1, hb0] using hzero0
      · by_cases hb1 : blk = 1
        · simpa [additiveGeomBlockExp, hclock, i, P1, hb0, hb1] using hzero1
        · simp [additiveGeomBlockExp, hclock, i, P1, hb0, hb1, hi]
  | primary r0 =>
      let P0 := G.primary r0
      let l := primaryLead P0
      have hil : i < l := (inner_retirement_order_local hmodel G hclock).1
      have hl : F.coefficient l j = 0 :=
        innerLeadCoeff_zero_before_prefix_lead hmodel G hclock hji
      have hzero0 : (if i < u ∧ P1.coefficient u ≠ 0 then
          F.coefficient i - F.coefficient u else F.coefficient i) j = 0 := by
        split_ifs with h
        · have hu := hcoeff u (le_of_lt h.1)
          simp [Pi.sub_apply, hi, hu]
        · exact hi
      have hzero1 : (if F.coefficient i u ≠ 0 then
          (1 / (X.denominator : ℝ)) • F.coefficient i - F.coefficient u
          else F.coefficient i) j = 0 := by
        split_ifs with h
        · have hiu : i < u := by
            by_contra hnot
            exact h (F.triangular i u (le_of_not_gt hnot))
          have hu := hcoeff u (le_of_lt hiu)
          simp [Pi.sub_apply, Pi.smul_apply, hi, hu]
        · exact hi
      have hzero2 : (if l < u ∧ P0.coefficient u ≠ 0 then
          F.coefficient l - F.coefficient u else F.coefficient i) j = 0 := by
        split_ifs with h
        · have hu := hcoeff u (le_trans hil.le (le_of_lt h.1))
          simp [Pi.sub_apply, hl, hu]
        · exact hi
      have hzero3 : (if F.coefficient l u ≠ 0 then
          (1 / (X.denominator : ℝ)) • F.coefficient i - F.coefficient u
          else F.coefficient i) j = 0 := by
        split_ifs with h
        · have hlu : l < u := by
            by_contra hnot
            exact h (F.triangular l u (le_of_not_gt hnot))
          have hu := hcoeff u (le_trans hil.le hlu.le)
          simp [Pi.sub_apply, Pi.smul_apply, hi, hu]
        · exact hi
      have hzero4 : (if F.coefficient l u ≠ 0 then
          (1 / (X.denominator : ℝ)) • F.coefficient l - F.coefficient u
          else F.coefficient i) j = 0 := by
        split_ifs with h
        · have hlu : l < u := by
            by_contra hnot
            exact h (F.triangular l u (le_of_not_gt hnot))
          have hu := hcoeff u (le_trans hil.le hlu.le)
          simp [Pi.sub_apply, Pi.smul_apply, hl, hu]
        · exact hi
      have hzero5 : (if F.coefficient i u - F.coefficient l u ≠ 0 then
          (1 / (X.denominator : ℝ)) • (F.coefficient i - F.coefficient l) -
            F.coefficient u else F.coefficient i) j = 0 := by
        split_ifs with h
        · have hiu : i < u := by
            by_contra hnot
            have hui : u ≤ i := le_of_not_gt hnot
            have hul : u ≤ l := hui.trans hil.le
            apply h
            simp [F.triangular i u hui, F.triangular l u hul]
          have hu := hcoeff u (le_of_lt hiu)
          simp [Pi.sub_apply, Pi.smul_apply, hi, hl, hu]
        · exact hi
      by_cases hb0 : blk = 0
      · simpa [additiveGeomBlockExp, hclock, i, P1, P0, l, hb0] using hzero0
      · by_cases hb1 : blk = 1
        · simpa [additiveGeomBlockExp, hclock, i, P1, P0, l, hb0, hb1] using hzero1
        · by_cases hb2 : blk = 2
          · simpa [additiveGeomBlockExp, hclock, i, P1, P0, l, hb0, hb1, hb2] using hzero2
          · by_cases hb3 : blk = 3
            · simpa [additiveGeomBlockExp, hclock, i, P1, P0, l, hb0, hb1, hb2, hb3] using hzero3
            · by_cases hb4 : blk = 4
              · simpa [additiveGeomBlockExp, hclock, i, P1, P0, l, hb0, hb1, hb2, hb3, hb4] using hzero4
              · simpa [additiveGeomBlockExp, hclock, i, P1, P0, l, hb0, hb1, hb2, hb3, hb4] using hzero5

private theorem additiveGeomExponent_zero_before_prefix_lead (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m))
    {j : Fin m} (hji : j < additiveOuterLeadNode hmodel G) :
    additiveGeomExponent hmodel X G t j = 0 := by
  by_cases ht : t.val < 5
  · simp [additiveGeomExponent, ht,
      additiveGeomScalarExp_zero_before_prefix_lead hmodel X G t.val hji]
  · have hm : 0 < m := by omega
    simpa [additiveGeomExponent, ht] using
      (additiveGeomBlockExp_zero_before_prefix_lead hmodel X G
        ((t.val - 5) / m) ⟨(t.val - 5) % m, Nat.mod_lt _ hm⟩ hji)

private theorem boundedPrefactorShift_zero_before_prefix_lead
    (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (n' : ℕ) (bpow : ℤ) {fpow : ℕ}
    (δ : Fin fpow → Option (Fin m)) {j : Fin m}
    (hji : j < additiveOuterLeadNode hmodel G) :
    boundedPrefactorShift hmodel X G n' bpow δ j = 0 := by
  let i := additiveOuterLeadNode hmodel G
  have hcharge := chargeBaseShift_zero_before_prefix_lead hmodel G hji
  have hci : F.coefficient i j = 0 := F.triangular i j (le_of_lt hji)
  have hdelta : (∑ t : Fin fpow, logChoiceShift F i (δ t)) j = 0 := by
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro t ht
    exact logChoiceShift_zero_before_prefix_lead hmodel G i le_rfl (δ t) hji
  unfold boundedPrefactorShift
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  rw [hcharge, hci, hdelta]
  simp

private theorem additivePrefactorShifts_zero_before_prefix_lead (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {ν : Retest.FlagExponent m} (hν : ν ∈ additivePrefactorShifts hmodel X G word)
    {j : Fin m} (hji : j < additiveOuterLeadNode hmodel G) : exponentCoordinates m ν j = 0 := by
  rcases hν with (⟨sign, n', π, δ, hπ, rfl⟩ | ⟨sign, n', π, δ, hπ, rfl⟩) | ⟨r0, sign, n', π, γ, δ, hclock, hπ, rfl⟩
  · rw [exponentCoordinates_ofCoordinates]
    exact boundedPrefactorShift_zero_before_prefix_lead hmodel X G n' π.2.1 δ hji
  · rw [exponentCoordinates_ofCoordinates]
    exact boundedPrefactorShift_zero_before_prefix_lead hmodel X G n' π.1 δ hji
  · rw [exponentCoordinates_ofCoordinates]
    exact largePrefactorShift_zero_before_prefix_lead_of_late hmodel X G r0 n' π γ δ hji
      ((inner_retirement_order_local hmodel G hclock).1.le)

/-- The retained child exponents vanish before the leading node of the outer clock: the
charge shift starts at the leading node, and every prefactor and geometric exponent involves only
later nodes. Source: `06-additive.tex:1253–1269,1420–1430`. -/
theorem additivePrefixShifts_vanish_before_lead (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    ∀ ν ∈ additivePrefixShifts hmodel X G word, ∀ j : Fin m, j < additiveOuterLeadNode hmodel G →
      exponentCoordinates m ν j = 0 := by
  let i := additiveOuterLeadNode hmodel G
  let S : AddSubmonoid (Retest.FlagExponent m) := {
    carrier := {ν | ∀ j : Fin m, j < i → exponentCoordinates m ν j = 0}
    zero_mem' := by
      intro j hji
      rw [← exponentOfCoordinates_zero m, exponentCoordinates_ofCoordinates]
      rfl
    add_mem' := by
      intro ν μ hν hμ j hji
      rw [exponentCoordinates_add_prefix_local, hν j hji, hμ j hji]
      simp
  }
  have hgen : Set.range (fun t => exponentOfCoordinates m (additiveGeomExponent hmodel X G t)) ⊆
      (S : Set (Retest.FlagExponent m)) := by
    rintro ν ⟨t, rfl⟩ j hji
    rw [exponentCoordinates_ofCoordinates]
    exact additiveGeomExponent_zero_before_prefix_lead hmodel X G t hji
  have hclosure : AddSubmonoid.closure
      (Set.range (fun t => exponentOfCoordinates m (additiveGeomExponent hmodel X G t))) ≤ S :=
    AddSubmonoid.closure_le.mpr hgen
  have hgeom : ∀ ν ∈ additiveGeomShifts hmodel X G, ν ∈ S := by
    intro ν hν
    change ν ∈ AddSubmonoid.closure
      (Set.range (fun t => exponentOfCoordinates m (additiveGeomExponent hmodel X G t))) at hν
    exact hclosure hν
  intro ν hν j hji
  change ν ∈ additiveGeomShifts hmodel X G ∨
    ν ∈ additivePrefactorShifts hmodel X G word + additiveGeomShifts hmodel X G at hν
  rcases hν with hν | hν
  · exact hgeom ν hν j hji
  · obtain ⟨νp, hp, νg, hg, rfl⟩ := Set.mem_add.mp hν
    have hpS : νp ∈ S := by
      intro j' hj'
      exact additivePrefactorShifts_zero_before_prefix_lead hmodel X G word hp hj'
    have hgS : νg ∈ S := hgeom νg hg
    exact S.add_mem hpS hgS j hji

end Hilbert16.AdditiveA

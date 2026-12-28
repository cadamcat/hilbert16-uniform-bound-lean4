import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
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
/-! # The geometric small arguments vanish up to the outer leading node -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem coefficient_zero_le_prefix_lead_geom (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) {u j : Fin m}
    (hui : additiveOuterLeadNode hmodel G ≤ u)
    (hji : j ≤ additiveOuterLeadNode hmodel G) : F.coefficient u j = 0 :=
  F.triangular u j (le_trans hji hui)

private theorem innerLeadCoeff_zero_le_prefix_lead_geom (hmodel : IsAdditiveModel model)
    (G : PrimitiveFlagMap model D) {r0 : Fin G.primaryCount}
    (hclock : G.clockExpression 0 = .primary r0)
    {j : Fin m} (hji : j ≤ additiveOuterLeadNode hmodel G) :
    F.coefficient (primaryLead (G.primary r0)) j = 0 := by
  have hil : additiveOuterLeadNode hmodel G < primaryLead (G.primary r0) :=
    (inner_retirement_order_local hmodel G hclock).1
  exact F.triangular _ _ (le_trans hji hil.le)

private theorem additiveGeomScalarExp_zero_le_prefix_lead_geom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (idx : ℕ)
    {j : Fin m} (hji : j ≤ additiveOuterLeadNode hmodel G) :
    additiveGeomScalarExp hmodel X G idx j = 0 := by
  let i := additiveOuterLeadNode hmodel G
  have hi : F.coefficient i j = 0 := F.triangular i j hji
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
          have hl := innerLeadCoeff_zero_le_prefix_lead_geom hmodel G hclock hji
          simp [additiveGeomScalarExp, hclock, i, hi, hl]
      | succ idx =>
        cases idx with
        | zero =>
          cases hclock : G.clockExpression 0 with
          | ordinary _ => simp [additiveGeomScalarExp, hclock, i, hi]
          | primary r0 =>
            have hl := innerLeadCoeff_zero_le_prefix_lead_geom hmodel G hclock hji
            simp [additiveGeomScalarExp, hclock, i, hi, hl]
        | succ idx =>
          cases idx with
          | zero =>
            cases hclock : G.clockExpression 0 with
            | ordinary _ => simp [additiveGeomScalarExp, hclock, i, hi]
            | primary r0 =>
              have hl := innerLeadCoeff_zero_le_prefix_lead_geom hmodel G hclock hji
              simp [additiveGeomScalarExp, hclock, i, hi, hl]
          | succ idx =>
            cases hclock : G.clockExpression 0 with
            | ordinary _ => simp [additiveGeomScalarExp, hclock, i, hi]
            | primary r0 =>
              have hl := innerLeadCoeff_zero_le_prefix_lead_geom hmodel G hclock hji
              simp [additiveGeomScalarExp, hclock, i, hi, hl]

private theorem additiveGeomBlockExp_zero_le_prefix_lead_geom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : ℕ) (u : Fin m)
    {j : Fin m} (hji : j ≤ additiveOuterLeadNode hmodel G) :
    additiveGeomBlockExp hmodel X G blk u j = 0 := by
  classical
  let i := additiveOuterLeadNode hmodel G
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  have hi : F.coefficient i j = 0 := F.triangular i j hji
  have hcoeff : ∀ v, i ≤ v → F.coefficient v j = 0 := by
    intro v hiv
    exact coefficient_zero_le_prefix_lead_geom hmodel G hiv hji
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
        innerLeadCoeff_zero_le_prefix_lead_geom hmodel G hclock hji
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
              · simpa [additiveGeomBlockExp, hclock, i, P1, P0, l, hb0, hb1, hb2, hb3, hb4]
                  using hzero4
              · simpa [additiveGeomBlockExp, hclock, i, P1, P0, l, hb0, hb1, hb2, hb3, hb4]
                  using hzero5

private theorem additiveGeomExponent_zero_le_prefix_lead_geom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m))
    {j : Fin m} (hji : j ≤ additiveOuterLeadNode hmodel G) :
    additiveGeomExponent hmodel X G t j = 0 := by
  by_cases ht : t.val < 5
  · simp [additiveGeomExponent, ht,
      additiveGeomScalarExp_zero_le_prefix_lead_geom hmodel X G t.val hji]
  · have hm : 0 < m := by omega
    simpa [additiveGeomExponent, ht] using
      (additiveGeomBlockExp_zero_le_prefix_lead_geom hmodel X G
        ((t.val - 5) / m) ⟨(t.val - 5) % m, Nat.mod_lt _ hm⟩ hji)

/-- Every exponent of the geometric presentation vanishes at the nodes up to and including the
outer leading node `i`: all of them are built from the rows of `F` at `i`, at the inner leading
node `l > i` and at later nodes, which vanish at and before their own node.

Proof sketch: as in the lemmas `additiveGeomScalarExp_zero_before_prefix_lead`,
`additiveGeomBlockExp_zero_before_prefix_lead` and `additiveGeomExponent_zero_before_prefix_lead`
(`Pending/PrefixShiftsBeforeLead.lean:115–275`) with the hypothesis `j < i` replaced by `j ≤ i`:
`F.triangular i j hji` gives `F.coefficient i j = 0`; for the rows at `l` and at block nodes `u`
(`i < u`, or `l < u` with `i < l` from `inner_retirement_order_local`) use `F.triangular` with
`j ≤ i < u`. Same case split on `idx`, on `blk` and on `G.clockExpression 0`.
Source: `06-additive.tex:1211–1269`. -/
theorem additiveGeomExponent_eq_zero_of_le_lead (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m))
    {j : Fin m} (hji : j ≤ additiveOuterLeadNode hmodel G) :
    additiveGeomExponent hmodel X G t j = 0 := by
  exact additiveGeomExponent_zero_le_prefix_lead_geom hmodel X G t hji

end Hilbert16.AdditiveA

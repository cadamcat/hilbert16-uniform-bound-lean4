import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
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
/-! # No small argument is extracted before the outer first index -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- If `A` vanishes at all indices below `s` and `B` is lexicographically positive, then the
first index of `A - B` is at least `s`: a first nonzero entry of `A - B` before `s` would be a
negative first nonzero entry of `B`. -/
private theorem noEarly_firstIndex_le_sub {s : ℕ} {A B : Space m}
    (hA : ∀ j : Fin m, j.val < s → A j = 0)
    (hB : 0 < exponentOfCoordinates m B) (hw : 0 < exponentOfCoordinates m (A - B)) :
    s ≤ flagFirstIndex (A - B) := by
  by_contra hlt
  have hlt' : flagFirstIndex (A - B) < s := not_le.mp hlt
  have ht0 : flagFirstIndex (A - B) < m := flagFirstIndex_lt_of_pos_local hw
  have hwp : 0 < (A - B) ⟨flagFirstIndex (A - B), ht0⟩ := flagFirstIndex_pos_local hw
  have hwz : ∀ j : Fin m, j.val < flagFirstIndex (A - B) → (A - B) j = 0 :=
    fun j hj => flagFirstIndex_zero_of_lt_local j.isLt hj
  have hAp : A ⟨flagFirstIndex (A - B), ht0⟩ = 0 := hA _ hlt'
  have hBp : B ⟨flagFirstIndex (A - B), ht0⟩ < 0 := by
    have hsub : (A - B) ⟨flagFirstIndex (A - B), ht0⟩ =
        A ⟨flagFirstIndex (A - B), ht0⟩ - B ⟨flagFirstIndex (A - B), ht0⟩ := rfl
    linarith
  have hBz : ∀ j : Fin m, j.val < flagFirstIndex (A - B) → B j = 0 := by
    intro j hj
    have h1 : (A - B) j = 0 := hwz j hj
    have h2 : A j = 0 := hA j (hj.trans hlt')
    have hsub : (A - B) j = A j - B j := rfl
    linarith
  obtain ⟨q, hq, hqbefore⟩ := exponent_leading_of_positive_local B hB
  rcases lt_trichotomy q.val (flagFirstIndex (A - B)) with h | h | h
  · have hq0 := hBz q h
    linarith
  · have hqp : q = ⟨flagFirstIndex (A - B), ht0⟩ := Fin.ext h
    rw [hqp] at hq
    linarith
  · have hb := hqbefore ⟨flagFirstIndex (A - B), ht0⟩ (Fin.lt_def.mpr h)
    linarith

/-- The first index of each scalar exponent is at least the first index of the outer leading
row. -/
private theorem noEarly_scalarExp_firstIndex_ge (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (idx : ℕ) :
    flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) ≤
      flagFirstIndex (additiveGeomScalarExp hmodel X G idx) := by
  have hd : 0 < (1 / (X.denominator : ℝ)) :=
    one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  have hi_pos : 0 < exponentOfCoordinates m (F.coefficient i) :=
    (dependent_coeff_pos_local (primaryLead_not_free_local P1)).1
  unfold additiveGeomScalarExp
  match idx with
  | 0 => exact (smul_pos_of_pos_local hd hi_pos).2.symm.le
  | 1 => exact le_rfl
  | 2 =>
      cases hc : G.clockExpression 0 with
      | primary r0 =>
          exact le_trans (inner_retirement_order_local hmodel G hc).2.2.1
            (smul_pos_of_pos_local hd
              (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))).1).2.symm.le
      | ordinary _ => exact le_rfl
  | 3 =>
      cases hc : G.clockExpression 0 with
      | primary r0 => exact (inner_retirement_order_local hmodel G hc).2.2.1
      | ordinary _ => exact le_rfl
  | _ + 4 =>
      cases hc : G.clockExpression 0 with
      | primary r0 =>
          exact le_trans (inner_retirement_order_local hmodel G hc).2.2.2.1
            (smul_pos_of_pos_local hd (inner_retirement_order_local hmodel G hc).2.1).2.symm.le
      | ordinary _ => exact le_rfl

/-- The first index of each block exponent is at least the first index of the outer leading
row. -/
private theorem noEarly_blockExp_firstIndex_ge (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (blk : ℕ) (u : Fin m) :
    flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) ≤
      flagFirstIndex (additiveGeomBlockExp hmodel X G blk u) := by
  classical
  have hd : 0 < (1 / (X.denominator : ℝ)) :=
    one_div_pos.mpr (Nat.cast_pos.mpr X.denominator_pos)
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  have hi_nf : i ∉ Set.range F.freeNode := primaryLead_not_free_local P1
  have hi_pos : 0 < exponentOfCoordinates m (F.coefficient i) :=
    (dependent_coeff_pos_local hi_nf).1
  have hi_coeff_ne : P1.coefficient i ≠ 0 := (additiveOuterLeadCoeff_pos hmodel G).ne'
  unfold additiveGeomBlockExp
  dsimp only
  by_cases hb0 : blk = 0
  · rw [ite_eq_left hb0]
    by_cases hcond : i < u ∧ P1.coefficient u ≠ 0
    · rw [ite_eq_left hcond]
      exact noEarly_firstIndex_le_sub (A := F.coefficient i) (B := F.coefficient u)
        (fun j hj => flagFirstIndex_zero_of_lt_local j.isLt hj)
        (dependent_coeff_pos_local (P1.primary_logs u hcond.2)).1
        (flag_row_difference_positive_local D hcond.1 hi_nf (P1.primary_logs u hcond.2))
    · exact le_of_eq (by rw [ite_eq_right hcond])
  · rw [ite_eq_right hb0]
    by_cases hb1 : blk = 1
    · rw [ite_eq_left hb1]
      by_cases hcond : F.coefficient i u ≠ 0
      · rw [ite_eq_left hcond]
        have hu_nf : u ∉ Set.range F.freeNode := P1.polynomial_logs i hi_coeff_ne u hcond
        have hsu : flagFirstIndex (F.coefficient i) ≤ u.val := by
          by_contra hlt
          exact hcond (flagFirstIndex_zero_of_lt_local u.isLt (Nat.lt_of_not_ge hlt))
        exact le_of_eq (shifted_log_pos_local hd hi_pos hu_nf hsu).2.symm
      · exact le_of_eq (by rw [ite_eq_right hcond])
    · rw [ite_eq_right hb1]
      by_cases hb2 : blk = 2
      · rw [ite_eq_left hb2]
        cases hc : G.clockExpression 0 with
        | primary r0 =>
            dsimp only
            have hssl := (inner_retirement_order_local hmodel G hc).2.2.1
            by_cases hcond : primaryLead (G.primary r0) < u ∧ (G.primary r0).coefficient u ≠ 0
            · rw [ite_eq_left hcond]
              exact noEarly_firstIndex_le_sub
                (A := F.coefficient (primaryLead (G.primary r0))) (B := F.coefficient u)
                (fun j hj => flagFirstIndex_zero_of_lt_local j.isLt (lt_of_lt_of_le hj hssl))
                (dependent_coeff_pos_local ((G.primary r0).primary_logs u hcond.2)).1
                (flag_row_difference_positive_local D hcond.1
                  (primaryLead_not_free_local (G.primary r0))
                  ((G.primary r0).primary_logs u hcond.2))
            · exact le_of_eq (by rw [ite_eq_right hcond])
        | ordinary _ => exact le_rfl
      · rw [ite_eq_right hb2]
        by_cases hb3 : blk = 3
        · rw [ite_eq_left hb3]
          cases hc : G.clockExpression 0 with
          | primary r0 =>
              dsimp only
              let P0 := G.primary r0
              let l := primaryLead P0
              have hssl := (inner_retirement_order_local hmodel G hc).2.2.1
              by_cases hcond : F.coefficient l u ≠ 0
              · rw [ite_eq_left hcond]
                have hl_ne : P0.coefficient l ≠ 0 :=
                  (Classical.choose_spec P0.positive_leading).1.ne'
                have hu_nf := P0.polynomial_logs l hl_ne u hcond
                have hsl_u : flagFirstIndex (F.coefficient l) ≤ u.val := by
                  by_contra hlt
                  exact hcond (flagFirstIndex_zero_of_lt_local u.isLt (Nat.lt_of_not_ge hlt))
                exact le_of_eq
                  (shifted_log_pos_local hd hi_pos hu_nf (le_trans hssl hsl_u)).2.symm
              · exact le_of_eq (by rw [ite_eq_right hcond])
          | ordinary _ => exact le_rfl
        · rw [ite_eq_right hb3]
          by_cases hb4 : blk = 4
          · rw [ite_eq_left hb4]
            cases hc : G.clockExpression 0 with
            | primary r0 =>
                dsimp only
                let P0 := G.primary r0
                let l := primaryLead P0
                have hssl := (inner_retirement_order_local hmodel G hc).2.2.1
                by_cases hcond : F.coefficient l u ≠ 0
                · rw [ite_eq_left hcond]
                  have hl_pos := (dependent_coeff_pos_local (primaryLead_not_free_local P0)).1
                  have hl_ne : P0.coefficient l ≠ 0 :=
                    (Classical.choose_spec P0.positive_leading).1.ne'
                  have hu_nf := P0.polynomial_logs l hl_ne u hcond
                  have hsl_u : flagFirstIndex (F.coefficient l) ≤ u.val := by
                    by_contra hlt
                    exact hcond (flagFirstIndex_zero_of_lt_local u.isLt (Nat.lt_of_not_ge hlt))
                  exact le_trans hssl
                    (le_of_eq (shifted_log_pos_local hd hl_pos hu_nf hsl_u).2.symm)
                · exact le_of_eq (by rw [ite_eq_right hcond])
            | ordinary _ => exact le_rfl
          · rw [ite_eq_right hb4]
            cases hc : G.clockExpression 0 with
            | primary r0 =>
                dsimp only
                let P0 := G.primary r0
                let l := primaryLead P0
                have hrs := (inner_retirement_order_local hmodel G hc).2.2.2.1
                by_cases hcond : F.coefficient i u - F.coefficient l u ≠ 0
                · rw [ite_eq_left hcond]
                  have hdiff_pos := (inner_retirement_order_local hmodel G hc).2.1
                  have hl_ne : P0.coefficient l ≠ 0 :=
                    (Classical.choose_spec P0.positive_leading).1.ne'
                  have hu_nf : u ∉ Set.range F.freeNode := by
                    by_cases hiu : F.coefficient i u ≠ 0
                    · exact P1.polynomial_logs i hi_coeff_ne u hiu
                    · have hiu0 : F.coefficient i u = 0 := not_ne_iff.mp hiu
                      have hlu : F.coefficient l u ≠ 0 := by
                        intro hlu0; apply hcond; simp [hiu0, hlu0]
                      exact P0.polynomial_logs l hl_ne u hlu
                  have hru : flagFirstIndex (F.coefficient i - F.coefficient l) ≤ u.val := by
                    by_contra hlt
                    exact hcond (flagFirstIndex_zero_of_lt_local u.isLt (Nat.lt_of_not_ge hlt))
                  exact le_trans hrs
                    (le_of_eq (shifted_log_pos_local hd hdiff_pos hu_nf hru).2.symm)
                · exact le_of_eq (by rw [ite_eq_right hcond])
            | ordinary _ => exact le_rfl

/-- Every small argument of the geometric presentation has its first index at or after the first index
`s = σ(i)` of the outer leading row; so no argument is early at a band `j ≤ s`.

Proof sketch: by cases on the slot (`additiveGeomExponent`, `PrefixShiftsBase.lean:1125`; decode the block index as in
`additiveGeom_argument_formulas`, `Pending/PrefixLeadJets/GeomArguments.lean`). Scalar slots: `(1/d) F_i`, `F_i` (first index
`s`, `smul_pos_of_pos_local`); for a primary inner clock `(1/d) F_l`, `F_l` (first index `σ(l) ≥ s`,
`inner_retirement_order_local`) and `(1/d)(F_i − F_l)` (first index `r ≥ s`); the ordinary defaults are `F_i`. Blocks `1`, `3`:
`(1/d) F_i − F_u` with `u ≥ s` (`F_{iu} ≠ 0` resp. `F_{lu} ≠ 0` forces `u ≥ σ(i)` resp. `u ≥ σ(l) ≥ s`,
`flagFirstIndex_zero_of_lt_local`), and `F_u` vanishes at the indices `≤ u` (`F.triangular`), so the first index is `s`.
Blocks `4`, `5`: `(1/d) F_l − F_u` (`u ≥ σ(l)`) and `(1/d)(F_i − F_l) − F_u` (`u ≥ r`), first indices `σ(l)` and `r`. Blocks `0`,
`2`: `F_i − F_u` (`i < u`) and `F_l − F_u` (`l < u`), lex-positive (`additiveGeomBlockExp_pos`) with `u` not free
(`P.primary_logs`); below `s` resp. `σ(l)` the row `F_i` resp. `F_l` vanishes, so a nonzero coordinate there would be a first
nonzero coordinate `−F_u(t) > 0` of `F_u`, against `dependent_coeff_pos_local` (`F_u`'s first nonzero coordinate is positive).
Default exponents of absent blocks are `F_i`. Source: `06-additive.tex:1209–1300`. -/
theorem additiveGeom_firstIndex_ge (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (t : Fin (5 + 6 * m)) :
    flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) ≤
      flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent t) := by
  show flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) ≤
    flagFirstIndex (additiveGeomExponent hmodel X G t)
  unfold additiveGeomExponent
  by_cases ht : t.val < 5
  · rw [dite_eq_left ht]
    exact noEarly_scalarExp_firstIndex_ge hmodel X G t.val
  · rw [dite_eq_right ht]
    have hm : 0 < m := by
      have := t.isLt
      omega
    exact noEarly_blockExp_firstIndex_ge hmodel X G _ ⟨(t.val - 5) % m, Nat.mod_lt _ hm⟩

end Hilbert16.AdditiveA

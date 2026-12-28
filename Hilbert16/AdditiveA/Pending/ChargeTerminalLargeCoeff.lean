import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.GeneratorPositive
import Hilbert16.AdditiveA.Pending.ChargeFamilySummable
import Hilbert16.AdditiveA.Pending.ChargeSupport
import Hilbert16.AdditiveA.Pending.ExponentAdd
import Hilbert16.AdditiveA.Pending.ExponentLeading
import Hilbert16.AdditiveA.Pending.ExponentLeadingConverse
import Hilbert16.AdditiveA.Pending.LateMul
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.AdditiveA.TerminalPositive
import Hilbert16.AdditiveA.TerminalSummable
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.HomogeneousTaylor
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-!
# Coefficients of the canonical terminal array of charge data, large inner clock

For charge data of an additive model the coefficient-weighted large terminal family of
`X.terminal` is summable, so the terminal array is the coefficientwise sum of the family (not the
zero array of `germSum`'s fallback). Source: `06-additive.tex:1253–1269,1394–1434,1713–1748`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The seven small arguments of a large inner clock are strictly positive, for every additive
model. Source: `06-additive.tex:1185–1252`. -/
private theorem chargeLarge_generator_positive (hmodel : IsAdditiveModel model)
    (X : AdditiveATerminalData a) (G : PrimitiveFlagMap model D) {r0 r1 : Fin G.primaryCount}
    (h0 : G.clockExpression 0 = .primary r0) (h1 : G.clockExpression 1 = .primary r1) (g : Fin 7) :
    ArrayPositive (X.largeGenerator G g) := by
  have hd : (0 : ℝ) < X.denominator := Nat.cast_pos.2 X.denominator_pos
  set iq := primaryLead (G.primary r0) with hiq
  set iQ := primaryLead (G.primary r1) with hiQ
  have hord : iQ < iq := additive_lead_order hmodel G h0 h1
  have hdq : iq ∉ Set.range F.freeNode :=
    (G.primary r0).primary_logs _ (primaryLead_spec (G.primary r0)).1.ne'
  have hdQ : iQ ∉ Set.range F.freeNode :=
    (G.primary r1).primary_logs _ (primaryLead_spec (G.primary r1)).1.ne'
  obtain ⟨sQ, -, hsQ, hzQ⟩ := F.leading iQ hdQ
  obtain ⟨sq, -, hsq, hzq⟩ := F.leading iq hdq
  have hw := flag_row_difference_positive D hord hdQ hdq
  obtain ⟨rw', hrw, hzw⟩ := exponent_leading_of_positive _ hw
  -- coordinates of the leading shifts
  have eP : ∀ (j : ℤ) (i : Fin m) (l : Fin m),
      (-((((j : ℤ) : ℝ) / X.denominator) • F.coefficient i)) l = -(j : ℝ) / X.denominator * F.coefficient i l :=
    fun j i l => by simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  -- `q^{-1/d}` and `Q^{-1/d}`: shift `F_i / d`
  have hinv : ∀ (i s : Fin m), 0 < F.coefficient i s → (∀ l, l < s → F.coefficient i l = 0) →
      0 < exponentOfCoordinates m (-((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient i)) := by
    intro i s hs hz
    refine exponent_positive_of_leading _ s ?_ fun l hl => ?_
    · rw [eP]; push_cast; exact mul_pos (by rw [neg_neg]; exact div_pos one_pos hd) hs
    · rw [eP, hz l hl, mul_zero]
  -- the ratio `(q/Q)^{1/d}`: shift `(F_{iQ} - F_{iq}) / d`
  have hratio : 0 < exponentOfCoordinates m (-((((1 : ℤ) : ℝ) / X.denominator) • F.coefficient iq)) +
      exponentOfCoordinates m (-((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient iQ)) := by
    rw [← exponentOfCoordinates_add]
    refine exponent_positive_of_leading _ rw' ?_ fun l hl => ?_
    · simp only [Pi.add_apply, eP]; push_cast
      have := div_pos hrw hd
      simp only [Pi.sub_apply] at this
      linarith [show (-(1 : ℝ) / X.denominator * F.coefficient iq rw' +
        -(-1 : ℝ) / X.denominator * F.coefficient iQ rw') =
          (F.coefficient iQ rw' - F.coefficient iq rw') / X.denominator by ring]
    · have := hzw l hl
      simp only [Pi.sub_apply] at this
      simp only [Pi.add_apply, eP]; push_cast
      have h' : F.coefficient iQ l = F.coefficient iq l := by linarith
      rw [h']; ring
  -- the first index of the inner log row is not before that of the outer log row
  have hqs : ∀ j, F.coefficient iq j ≠ 0 → sQ ≤ j := by
    intro j hj
    by_contra hlt
    push_neg at hlt
    -- `w = F_{iQ} - F_{iq}` equals `-F_{iq}` before `sQ`
    have hwj : (F.coefficient iQ - F.coefficient iq) j ≠ 0 := by
      simp only [Pi.sub_apply, hzQ j hlt, zero_sub, neg_ne_zero]; exact hj
    have hrj : rw' ≤ j := by
      by_contra h; push_neg at h; exact hwj (hzw j h)
    have hrs : rw' < sQ := lt_of_le_of_lt hrj hlt
    have hneg : F.coefficient iq rw' < 0 := by
      have := hrw; simp only [Pi.sub_apply, hzQ rw' hrs, zero_sub] at this; linarith
    by_cases hts : sq < rw'
    · have h1' := hzw sq hts
      simp only [Pi.sub_apply, hzQ sq (hts.trans hrs), zero_sub, neg_eq_zero] at h1'
      exact (ne_of_gt hsq) h1'
    · rcases (not_lt.1 hts).lt_or_eq with h | h
      · exact absurd (hzq rw' h) (ne_of_lt hneg)
      · rw [h] at hneg; exact absurd hsq (not_lt.2 hneg.le)
  -- the inner and outer log rows start at their own leading indices
  have hQs : ∀ j, F.coefficient iQ j ≠ 0 → sQ ≤ j := fun j hj => by
    by_contra h; push_neg at h; exact hj (hzQ j h)
  have hqs' : ∀ j, F.coefficient iq j ≠ 0 → sq ≤ j := fun j hj => by
    by_contra h; push_neg at h; exact hj (hzq j h)
  -- the coordinates of the shift `F_i / d`
  have hinvc : ∀ i s, 0 < F.coefficient i s → (∀ l, l < s → F.coefficient i l = 0) →
      (0 < (-((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient i)) s ∧
        ∀ l, l < s → (-((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient i)) l = 0) := by
    intro i s hs hz
    refine ⟨?_, fun l hl => ?_⟩
    · rw [eP]; push_cast; exact mul_pos (by rw [neg_neg]; exact div_pos one_pos hd) hs
    · rw [eP, hz l hl, mul_zero]
  have hQshift := formalClockPower_shifted (D := D) (primary := G.primary) ((((-1 : ℤ) : ℝ)) / X.denominator) r1
  have hqshift := formalClockPower_shifted (D := D) (primary := G.primary) ((((-1 : ℤ) : ℝ)) / X.denominator) r0
  have hqshift1 := formalClockPower_shifted (D := D) (primary := G.primary) ((((1 : ℤ) : ℝ)) / X.denominator) r0
  fin_cases g
  · -- `(q/Q)^{1/d}`
    show ArrayPositive (X.innerPower G 1 * X.outerPower G (-1))
    simp only [AdditiveATerminalData.innerPower, AdditiveATerminalData.outerPower, h0, h1]
    refine (hqshift1.mul hQshift).positive ?_
    rintro x ⟨a', ha', c', hc', rfl⟩
    rw [Set.mem_singleton_iff] at ha' hc'
    subst ha' hc'
    exact hratio
  · -- `Q^{-1/d}`
    show ArrayPositive (X.outerPower G (-1))
    simp only [AdditiveATerminalData.outerPower, h1]
    refine hQshift.positive ?_
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hinv iQ sQ hsQ hzQ
  · -- `q^{-1/d}`
    show ArrayPositive (X.innerPower G (-1))
    simp only [AdditiveATerminalData.innerPower, h0]
    refine hqshift.positive ?_
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hinv iq sq hsq hzq
  · -- `(q/Q)^{1/d} log (Q/q)`
    show ArrayPositive (X.innerPower G 1 * X.outerPower G (-1) *
      (formalClockLog D (G.clockExpression 1) - formalClockLog D (G.clockExpression 0)))
    simp only [AdditiveATerminalData.innerPower, AdditiveATerminalData.outerPower, h0, h1]
    refine ((hqshift1.mul hQshift).mul (formalClockLog_sub_shifted r1 r0)).positive ?_
    rintro x ⟨y, ⟨a', ha', c', hc', rfl⟩, e, he, rfl⟩
    rw [Set.mem_singleton_iff] at ha' hc'
    subst ha' hc'
    rcases he with he | ⟨j, hj, rfl⟩
    · rw [Set.mem_singleton_iff] at he; subst he; simp only [add_zero]; exact hratio
    · beta_reduce
      rw [← exponentOfCoordinates_add]
      have hjr : rw' ≤ j := by
        by_contra h; push_neg at h
        have := hzw j h; simp only [Pi.sub_apply] at this; exact hj (by linarith)
      have hlead : ∀ l, l < rw' →
          (-((((1 : ℤ) : ℝ) / X.denominator) • F.coefficient iq) +
            -((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient iQ)) l = 0 := by
        intro l hl
        have := hzw l hl
        simp only [Pi.sub_apply] at this
        simp only [Pi.add_apply, eP]; push_cast
        have h' : F.coefficient iQ l = F.coefficient iq l := by linarith
        rw [h']; ring
      have hval : 0 < (-((((1 : ℤ) : ℝ) / X.denominator) • F.coefficient iq) +
            -((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient iQ)) rw' := by
        simp only [Pi.add_apply, eP]; push_cast
        have := div_pos hrw hd
        simp only [Pi.sub_apply] at this
        linarith [show (-(1 : ℝ) / X.denominator * F.coefficient iq rw' +
          -(-1 : ℝ) / X.denominator * F.coefficient iQ rw') =
            (F.coefficient iQ rw' - F.coefficient iq rw') / X.denominator by ring]
      exact shift_sub_row_positive _ rw' hval hlead j hjr
  · -- `Q^{-1/d} log Q`
    show ArrayPositive (X.outerPower G (-1) * formalClockLog D (G.clockExpression 1))
    simp only [AdditiveATerminalData.outerPower, h1]
    refine (hQshift.mul (formalClockLog_shifted r1)).positive ?_
    rintro x ⟨a', ha', e, he, rfl⟩
    rw [Set.mem_singleton_iff] at ha'
    subst ha'
    rcases he with he | ⟨j, hj, rfl⟩
    · rw [Set.mem_singleton_iff] at he; subst he; simp only [add_zero]; exact hinv iQ sQ hsQ hzQ
    · obtain ⟨h1', h2'⟩ := hinvc iQ sQ hsQ hzQ
      exact shift_sub_row_positive _ sQ h1' h2' j (hQs j hj)
  · -- `Q^{-1/d} log q`
    show ArrayPositive (X.outerPower G (-1) * formalClockLog D (G.clockExpression 0))
    simp only [AdditiveATerminalData.outerPower, h0, h1]
    refine (hQshift.mul (formalClockLog_shifted r0)).positive ?_
    rintro x ⟨a', ha', e, he, rfl⟩
    rw [Set.mem_singleton_iff] at ha'
    subst ha'
    rcases he with he | ⟨j, hj, rfl⟩
    · rw [Set.mem_singleton_iff] at he; subst he; simp only [add_zero]; exact hinv iQ sQ hsQ hzQ
    · obtain ⟨h1', h2'⟩ := hinvc iQ sQ hsQ hzQ
      exact shift_sub_row_positive _ sQ h1' h2' j (hqs j hj)
  · -- `q^{-1/d} log q`
    show ArrayPositive (X.innerPower G (-1) * formalClockLog D (G.clockExpression 0))
    simp only [AdditiveATerminalData.innerPower, h0]
    refine (hqshift.mul (formalClockLog_shifted r0)).positive ?_
    rintro x ⟨a', ha', e, he, rfl⟩
    rw [Set.mem_singleton_iff] at ha'
    subst ha'
    rcases he with he | ⟨j, hj, rfl⟩
    · rw [Set.mem_singleton_iff] at he; subst he; simp only [add_zero]; exact hinv iq sq hsq hzq
    · obtain ⟨h1', h2'⟩ := hinvc iq sq hsq hzq
      exact shift_sub_row_positive _ sq h1' h2' j (hqs' j hj)

/-- The coefficient-weighted large terminal family of an additive model is summable, for charge
data whose large coefficients vanish off finitely many prefactors at each charge.
Source: `06-additive.tex:1253–1269,1394–1434`. -/
private theorem chargeLarge_summable (hmodel : IsAdditiveModel model) (X : AdditiveATerminalData a)
    (G : PrimitiveFlagMap model D) {r : Fin G.primaryCount}
    (hr : G.clockExpression 0 = .primary r) (word : List (Fin a)) (sign : Bool)
    (hfin : ∀ N : ℕ, {π | ∃ κ, X.large word sign N π κ ≠ 0}.Finite) :
    ArraySummable fun p => CoefficientArray.constantHom m _ (X.largeGerm G word sign p) *
      X.largeMonomial G p := by
  obtain ⟨r1, h1⟩ := additiveMap_exists_outer_primary hmodel G
  have hord := additive_lead_order hmodel G hr h1
  have hl0 := Classical.choose_spec (G.primary r).positive_leading
  change 0 < (G.primary r).coefficient (primaryLead (G.primary r)) ∧
    ∀ j, j < primaryLead (G.primary r) → (G.primary r).coefficient j = 0 at hl0
  have hl1 := Classical.choose_spec (G.primary r1).positive_leading
  change 0 < (G.primary r1).coefficient (primaryLead (G.primary r1)) ∧
    ∀ j, j < primaryLead (G.primary r1) → (G.primary r1).coefficient j = 0 at hl1
  have hq : ∀ α, ArrayLate (primaryLead (G.primary r1)) (formalClockPower D α (G.clockExpression 0)) :=
    fun α => by rw [hr]; exact (formalClockPower_late α r).mono hord.le
  have hQ : ∀ α, ArrayLate (primaryLead (G.primary r1)) (formalClockPower D α (G.clockExpression 1)) :=
    fun α => by rw [h1]; exact formalClockPower_late α r1
  have hlq : ArrayLate (primaryLead (G.primary r1)) (formalClockLog D (G.clockExpression 0)) := by
    rw [hr]; exact (formalClockLog_late r).mono hord.le
  have hlQ : ArrayLate (primaryLead (G.primary r1)) (formalClockLog D (G.clockExpression 1)) := by
    rw [h1]; exact formalClockLog_late r1
  have hgl : ∀ g, ArrayLate (primaryLead (G.primary r1)) (X.largeGenerator G g) := by
    intro g
    fin_cases g
    · exact (hq _).mul (hQ _)
    · exact hQ _
    · exact hq _
    · exact ((hq _).mul (hQ _)).mul (hlQ.sub hlq)
    · exact (hQ _).mul hlQ
    · exact (hQ _).mul hlq
    · exact (hq _).mul hlq
  have hz := formalCharge_support G h1
  rw [hr] at hz
  have h := arraySummable_charge_family (primaryLead (G.primary r1))
    ((G.primary r1).coefficient - (G.primary r).coefficient)
    (fun j hj => by simp [hl1.2 j hj, hl0.2 j (hj.trans hord)])
    (by simp [hl0.2 _ hord, hl1.1]) (formalCharge G) hz
    (fun π : ℤ × ℤ × ℕ × ℕ => X.innerPower G π.1 * X.outerPower G π.2.1 *
      formalClockLog D (G.clockExpression 0) ^ π.2.2.1 *
      formalClockLog D (G.clockExpression 1) ^ π.2.2.2)
    (fun π => (((hq _).mul (hQ _)).mul (hlq.pow _)).mul (hlQ.pow _))
    (X.largeGenerator G) (chargeLarge_generator_positive hmodel X G hr h1) hgl
    (X.largeGerm G word sign)
    (fun N => (hfin N).subset fun π ⟨κ, hκ⟩ => ⟨κ, fun h0 => hκ (by
      simp only [AdditiveATerminalData.largeGerm, h0, Pi.zero_apply]
      exact ordinaryGermAt_zero)⟩)
  have e : (fun p => CoefficientArray.constantHom m _ (X.largeGerm G word sign p) *
      X.largeMonomial G p) = fun p => CoefficientArray.constantHom m _ (X.largeGerm G word sign p) *
      (formalCharge G ^ p.1 * (X.innerPower G p.2.1.1 * X.outerPower G p.2.1.2.1 *
        formalClockLog D (G.clockExpression 0) ^ p.2.1.2.2.1 *
        formalClockLog D (G.clockExpression 1) ^ p.2.1.2.2.2) *
        ∏ g, X.largeGenerator G g ^ p.2.2 g) := by
    funext p
    simp only [AdditiveATerminalData.largeMonomial]
    ring
  rw [e]
  exact h

/-- Reading the coefficients of an array built from a prefix-left-finite function returns that
function. -/
private theorem chargeLarge_arrayOfCoeff_coeff {R : Type*} [Ring R] (f : FlagExponent m → R)
    (h : PrefixLeftFinite (Function.support f)) : (arrayOfCoeff f).coeff = f := by
  unfold arrayOfCoeff
  rw [dif_pos h]

/- Proof sketch. (1) Summability: copy `additiveA_large_summable` (TerminalSummable.lean:34–90) with
`additiveMap_exists_outer_primary hmodel G` (ChargeChart.lean:55) for `additiveA_outer_primary G`,
`additive_lead_order hmodel G hr h1` (PrefixShifts.lean:464) for `additiveA_lead_order`,
`additive_largeGenerator_positive hmodel` for `additiveA_largeGenerator_positive`, and for
`hX.large_prefactors word sign N` the finite set `(X.prefactors word sign N : Set _)`: by
`AdditiveChargeData.terminal` (ChargeData.lean:298–304) `X.terminal.large word sign N π κ` is `0` unless
`π ∈ X.prefactors word sign N`, so the germ vanishes off that finset (`ordinaryGermAt_zero`).
(2) Identity: `additiveATerminalArray` at `hr` is `germSum (X.terminal.largeGerm G word sign)
(X.terminal.largeMonomial G)` = `arrayOfCoeff f`, `f ν = ∑ᶠ p, c p * (M p).coeff ν`; the coefficient of
`constantHom c * M` at `ν` is `c * M.coeff ν`, so the support of `f` lies in the union of the family's
supports, which is prefix left finite by (1); then `arrayOfCoeff` takes its first branch
(FlagExtraction.lean:39). -/
/-- For charge data of an additive model with a large inner clock, each coefficient of the canonical
terminal array is the finite sum of the coefficient germs times the monomial coefficients.
Source: `06-additive.tex:1253–1269,1394–1434,1713–1748`. -/
theorem additiveChargeTerminal_coeff_large (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) {r : Fin G.primaryCount}
    (hr : G.clockExpression 0 = .primary r) (word : List (Fin a)) (sign : Bool)
    (ν : FlagExponent m) :
    ((additiveATerminalArray X.terminal G word) sign).coeff ν =
      ∑ᶠ p, X.terminal.largeGerm G word sign p * (X.terminal.largeMonomial G p).coeff ν := by
  have hzero : ∀ (N : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (κ : Fin 7 → ℕ),
      π ∉ X.prefactors word sign N → X.terminal.large word sign N π κ = 0 := by
    intro N π κ hπ
    funext y
    simp [AdditiveChargeData.terminal, hπ]
  have hfin : ∀ N : ℕ, {π | ∃ κ, X.terminal.large word sign N π κ ≠ 0}.Finite := fun N =>
    (X.prefactors word sign N).finite_toSet.subset fun π ⟨κ, hκ⟩ => by
      by_contra hπ
      exact hκ (hzero N π κ hπ)
  obtain ⟨-, hplf⟩ := chargeLarge_summable hmodel X.terminal G hr word sign hfin
  have hf : PrefixLeftFinite (Function.support fun ν' : FlagExponent m =>
      ∑ᶠ p, X.terminal.largeGerm G word sign p * (X.terminal.largeMonomial G p).coeff ν') := by
    refine hplf.mono ?_
    intro e he
    simp only [Set.mem_iUnion, Function.mem_support] at he ⊢
    by_contra hall
    push_neg at hall
    apply he
    refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
    have hp := hall p
    rw [CoefficientArray.coeff_constantHom_mul] at hp
    exact hp
  have hA : additiveATerminalArray X.terminal G word sign =
      germSum (X.terminal.largeGerm G word sign) (X.terminal.largeMonomial G) := by
    simp only [additiveATerminalArray, hr]
  rw [hA]
  unfold germSum
  exact congrFun (chargeLarge_arrayOfCoeff_coeff _ hf) ν

end Hilbert16.AdditiveA

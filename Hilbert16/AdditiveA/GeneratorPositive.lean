import Hilbert16.AdditiveA.Pending.ExponentAdd
import Hilbert16.AdditiveA.Pending.ExponentLeading
import Hilbert16.AdditiveA.Pending.ExponentLeadingConverse
import Hilbert16.AdditiveA.Pending.FlagExponentPositive
import Hilbert16.AdditiveA.Pending.LeadOrder
import Hilbert16.AdditiveA.Pending.LogDifferenceSupport
import Hilbert16.AdditiveA.Pending.LogSupport
import Hilbert16.AdditiveA.Pending.PowerSupport
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.AdditiveA.TerminalPositive
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The small arguments of the additive expansion are strictly positive

Each small argument is a product of rational clock powers and logarithms. Its
exponents are a leading shift plus nonnegative exponents of the unit parts: the
shift `(F_{i_Q} - F_{i_q}) / d` of `(q/Q)^{1/d}` is positive because the leading
node of the outer clock precedes that of the inner clock; `F_{i}/d` of `Q^{-1/d}`
and `q^{-1/d}` is positive by the leading log coefficient; multiplying by a log
node `Z_j` subtracts `F_j`, which only involves nodes after `j`, and every such
`j` comes at or after the first index of the leading shift (for `log (Q/q)` the
nodes where the two log formulas differ, for `log q` beside `Q^{-1/d}` because
the first index of `log q` is not earlier than that of `log Q`).

Source: `06-additive.tex:1185–1252` (index order `r ≥ s`, `σ(l) ≥ s`).
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open scoped Topology Pointwise

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Every element of the additive closure of a positive set is nonnegative. -/
theorem closure_nonneg {T : Set (FlagExponent m)} (hT : ∀ ν ∈ T, 0 < ν) :
    ∀ ν ∈ (AddSubmonoid.closure T : Set (FlagExponent m)), 0 ≤ ν := by
  intro ν hν
  induction hν using AddSubmonoid.closure_induction with
  | mem x hx => exact (hT x hx).le
  | zero => exact le_rfl
  | add x y _ _ hx hy => exact add_nonneg hx hy

/-- Every exponent of an array is an element of `A` plus a nonnegative exponent. -/
def ShiftedSupport (x : FlagArray m n b) (A : Set (FlagExponent m)) : Prop :=
  ∀ ν ∈ Function.support x.coeff, ∃ a ∈ A, ∃ t : FlagExponent m, 0 ≤ t ∧ ν = a + t

theorem ShiftedSupport.mul {x y : FlagArray m n b} {A B : Set (FlagExponent m)}
    (hx : ShiftedSupport x A) (hy : ShiftedSupport y B) : ShiftedSupport (x * y) (A + B) := by
  intro ν hν
  obtain ⟨α, hα, β, hβ, rfl⟩ := Retest.CoefficientArray.support_mul_subset x y hν
  obtain ⟨a, ha, t, ht, rfl⟩ := hx α hα
  obtain ⟨c, hc, t', ht', rfl⟩ := hy β hβ
  exact ⟨a + c, Set.add_mem_add ha hc, t + t', add_nonneg ht ht', by abel⟩

theorem ShiftedSupport.positive {x : FlagArray m n b} {A : Set (FlagExponent m)}
    (hx : ShiftedSupport x A) (hA : ∀ a ∈ A, 0 < a) : ArrayPositive x := by
  intro ν hν
  obtain ⟨a, ha, t, ht, rfl⟩ := hx ν hν
  exact add_pos_of_pos_of_nonneg (hA a ha) ht

theorem formalClockPower_shifted {r : ℕ} {primary : Fin r → PrimaryCombination D} (α : ℝ)
    (i : Fin r) :
    ShiftedSupport (formalClockPower D α (ClockExpression.primary (primary := primary) i))
      {exponentOfCoordinates m (-(α • F.coefficient (primaryLead (primary i))))} := by
  intro ν hν
  obtain ⟨a, ha, t, ht, rfl⟩ := formalClockPower_support α i hν
  exact ⟨a, ha, t, closure_nonneg (primaryUnitPart_positive _) t ht, rfl⟩

theorem formalClockLog_shifted {r : ℕ} {primary : Fin r → PrimaryCombination D} (i : Fin r) :
    ShiftedSupport (formalClockLog D (ClockExpression.primary (primary := primary) i))
      ({0} ∪ {ν | ∃ j, F.coefficient (primaryLead (primary i)) j ≠ 0 ∧
          ν = exponentOfCoordinates m (-F.coefficient j)}) := by
  intro ν hν
  rcases formalClockLog_support i hν with h | h
  · exact ⟨ν, h, 0, le_rfl, (add_zero ν).symm⟩
  · exact ⟨0, Or.inl rfl, ν, closure_nonneg (primaryUnitPart_positive _) ν h, (zero_add ν).symm⟩

theorem formalClockLog_sub_shifted {r : ℕ} {primary : Fin r → PrimaryCombination D} (i i' : Fin r) :
    ShiftedSupport (formalClockLog D (ClockExpression.primary (primary := primary) i) -
        formalClockLog D (ClockExpression.primary (primary := primary) i'))
      ({0} ∪ {ν | ∃ j, F.coefficient (primaryLead (primary i)) j ≠
          F.coefficient (primaryLead (primary i')) j ∧ ν = exponentOfCoordinates m (-F.coefficient j)}) := by
  intro ν hν
  rcases formalClockLog_sub_support i i' hν with h | h | h
  · exact ⟨ν, h, 0, le_rfl, (add_zero ν).symm⟩
  · exact ⟨0, Or.inl rfl, ν, closure_nonneg (primaryUnitPart_positive _) ν h, (zero_add ν).symm⟩
  · exact ⟨0, Or.inl rfl, ν, closure_nonneg (primaryUnitPart_positive _) ν h, (zero_add ν).symm⟩

/-- A shift whose first nonzero coordinate `s` is positive stays positive after
subtracting the log row of a node at or after `s`. -/
theorem shift_sub_row_positive (v : Space m) (s : Fin m) (hs : 0 < v s) (hz : ∀ l, l < s → v l = 0)
    (j : Fin m) (hj : s ≤ j) :
    0 < exponentOfCoordinates m v + exponentOfCoordinates m (-F.coefficient j) := by
  rw [← exponentOfCoordinates_add]
  refine exponent_positive_of_leading _ s ?_ fun l hl => ?_
  · simp only [Pi.add_apply, Pi.neg_apply, F.triangular j s hj, neg_zero, add_zero]
    exact hs
  · simp only [Pi.add_apply, Pi.neg_apply, hz l hl, F.triangular j l (hl.le.trans hj), neg_zero,
      add_zero]

/-- Two dependent nodes `i < j`: the difference of their log rows is positive. -/
theorem flag_row_difference_positive (D : RealFlagCoordinates F n b) {i j : Fin m} (hij : i < j) (hi : i ∉ Set.range F.freeNode)
    (hj : j ∉ Set.range F.freeNode) :
    0 < exponentOfCoordinates m (F.coefficient i - F.coefficient j) := by
  apply flag_exponent_positive D.flag
  have hpos : ∀ q, 0 < D.flag.scale q j / D.flag.scale q i :=
    fun q => div_pos (D.flag.positive q j) (D.flag.positive q i)
  have h0 : Tendsto (fun q => D.flag.scale q j / D.flag.scale q i) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨D.flag.hierarchy _ _ hij, Eventually.of_forall hpos⟩
  have hratio : Tendsto (fun q => D.flag.scale q i / D.flag.scale q j) atTop atTop :=
    h0.inv_tendsto_nhdsGT_zero.congr fun q => by simp only [Pi.inv_apply, inv_div]
  have hβ : Tendsto (fun q => D.flag.background q j - D.flag.background q i) atTop
      (𝓝 (D.flag.backgroundLimit j - D.flag.backgroundLimit i)) :=
    (((continuous_apply j).tendsto _).comp D.flag.background_converges).sub
      (((continuous_apply i).tendsto _).comp D.flag.background_converges)
  refine ((Real.tendsto_log_atTop.comp hratio).atTop_add hβ).congr fun q => ?_
  simp only [Function.comp_apply]
  rw [Real.log_div (D.flag.positive q i).ne' (D.flag.positive q j).ne',
    D.flag.exact_dependency q _ hi, D.flag.exact_dependency q _ hj]
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} {C : AdditiveACertificate K S}

/-- The leading data of a primary clock. -/
theorem primaryLead_spec (P : PrimaryCombination D) :
    0 < P.coefficient (primaryLead P) ∧ ∀ j, j < primaryLead P → P.coefficient j = 0 :=
  Classical.choose_spec P.positive_leading

/-- The seven small arguments of a large inner clock are strictly positive.
Source: `06-additive.tex:1185–1252` (index order `r ≥ s`, `σ(l) ≥ s`; components of
`s₀^ρ M₀` and of `h_Q M₀`). -/
theorem additiveA_largeGenerator_positive (X : AdditiveATerminalData a)
    (G : PrimitiveFlagMap (.additiveA S C) D) {r0 r1 : Fin G.primaryCount}
    (h0 : G.clockExpression 0 = .primary r0) (h1 : G.clockExpression 1 = .primary r1) (g : Fin 7) :
    ArrayPositive (X.largeGenerator G g) := by
  have hd : (0 : ℝ) < X.denominator := Nat.cast_pos.2 X.denominator_pos
  set iq := primaryLead (G.primary r0) with hiq
  set iQ := primaryLead (G.primary r1) with hiQ
  have hord : iQ < iq := additiveA_lead_order G h0 h1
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

/-- The two small arguments of a bounded inner clock are strictly positive.
Source: `06-additive.tex:1185–1252`. -/
theorem additiveA_boundedGenerator_positive (X : AdditiveATerminalData a)
    (G : PrimitiveFlagMap (.additiveA S C) D) {r1 : Fin G.primaryCount}
    (h1 : G.clockExpression 1 = .primary r1) (g : Fin 2) :
    ArrayPositive (X.boundedGenerator G g) := by
  have hd : (0 : ℝ) < X.denominator := Nat.cast_pos.2 X.denominator_pos
  set iQ := primaryLead (G.primary r1) with hiQ
  have hdQ : iQ ∉ Set.range F.freeNode :=
    (G.primary r1).primary_logs _ (primaryLead_spec (G.primary r1)).1.ne'
  obtain ⟨sQ, -, hsQ, hzQ⟩ := F.leading iQ hdQ
  have eP : ∀ (j : ℤ) (i : Fin m) (l : Fin m),
      (-((((j : ℤ) : ℝ) / X.denominator) • F.coefficient i)) l = -(j : ℝ) / X.denominator * F.coefficient i l :=
    fun j i l => by simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h1c : 0 < (-((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient iQ)) sQ := by
    rw [eP]; push_cast; exact mul_pos (by rw [neg_neg]; exact div_pos one_pos hd) hsQ
  have h2c : ∀ l, l < sQ → (-((((-1 : ℤ) : ℝ) / X.denominator) • F.coefficient iQ)) l = 0 :=
    fun l hl => by rw [eP, hzQ l hl, mul_zero]
  have hQs : ∀ j, F.coefficient iQ j ≠ 0 → sQ ≤ j := fun j hj => by
    by_contra h; push_neg at h; exact hj (hzQ j h)
  have hQshift := formalClockPower_shifted (D := D) (primary := G.primary) ((((-1 : ℤ) : ℝ)) / X.denominator) r1
  fin_cases g
  · show ArrayPositive (X.outerPower G (-1))
    simp only [AdditiveATerminalData.outerPower, h1]
    refine hQshift.positive ?_
    rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact exponent_positive_of_leading _ sQ h1c h2c
  · show ArrayPositive (X.outerPower G (-1) * formalClockLog D (G.clockExpression 1))
    simp only [AdditiveATerminalData.outerPower, h1]
    refine (hQshift.mul (formalClockLog_shifted r1)).positive ?_
    rintro x ⟨a', ha', e, he, rfl⟩
    rw [Set.mem_singleton_iff] at ha'
    subst ha'
    rcases he with he | ⟨j, hj, rfl⟩
    · rw [Set.mem_singleton_iff] at he; subst he; simp only [add_zero]
      exact exponent_positive_of_leading _ sQ h1c h2c
    · exact shift_sub_row_positive _ sQ h1c h2c j (hQs j hj)

end Hilbert16.AdditiveA

import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableFiberSuprema
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.ChartClockBounds
import Hilbert16.TerminalModels.RatioClockBands
/-! # A parameter floor for the chart clock

The chart clock is positive. Its negation is bounded above on every
nonempty fiber, so the two-stage fiber supremum of the negation is a
nonpositive function of the parameters. Negating that supremum is a
subanalytic floor. A negative pure-time power bounded by `ε` is at most
`ε` at a positive floor, drops below a later tolerance on the upper-ratio
band, and has coefficient zero where the floor is zero.
Source: 09-subdivision.tex:113–146.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.ScalarSubdivision Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def negChartClock (P : ScalarIdentityPiece A) (x : Space (a + 2)) : ℝ :=
  -1 * chartClock P x

theorem negChartClock_definable (P : ScalarIdentityPiece A) :
    GloballySubanalyticOn P.region (negChartClock P) := by
  unfold negChartClock
  exact globallySubanalyticOn_const_mul (chartClock_definable P) (-1)

theorem negChartClock_nonpos (P : ScalarIdentityPiece A) {x : Space (a + 2)}
    (hx : x ∈ P.region) : negChartClock P x ≤ 0 := by
  have hpos : 0 < chartClock P x := by
    unfold chartClock
    exact P.positive_clock x hx
  unfold negChartClock
  rw [neg_one_mul]
  linarith

theorem negChartClock_state_bounded (P : ScalarIdentityPiece A) (p : Space (a + 1)) :
    p ∈ boundedFiberBase P.region (negChartClock P) := by
  refine ⟨0, (mem_fiberUpperBounds_iff P.region (negChartClock P) p 0).mpr ?_⟩
  intro t ht
  exact negChartClock_nonpos P ht

def negClockStateGood (P : ScalarIdentityPiece A) : Set (Space (a + 1)) :=
  boundedNonemptyFiberBase P.region (negChartClock P)

def negClockStateSup (P : ScalarIdentityPiece A) : Space (a + 1) → ℝ :=
  fiberSupremum (boundedFiberRegion P.region (negChartClock P)) (negChartClock P)

theorem negClockStateGood_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (negClockStateGood P) := by
  simpa [negClockStateGood] using
    boundedNonemptyFiberBase_definable (negChartClock_definable P)

theorem negClockStateGood_eq (P : ScalarIdentityPiece A) :
    negClockStateGood P = nonemptyFiberBase P.region := by
  ext p
  constructor
  · intro hp
    exact hp.1
  · intro hp
    exact ⟨hp, negChartClock_state_bounded P p⟩

theorem negClockStateSup_definable (P : ScalarIdentityPiece A) :
    GloballySubanalyticOn (negClockStateGood P) (negClockStateSup P) := by
  have h := boundedFiberSupremum_definable (negChartClock_definable P)
  rw [nonemptyFiberBase_boundedFiberRegion P.region (negChartClock P)] at h
  simpa [negClockStateSup, negClockStateGood] using h

theorem negClockStateSup_nonpos (P : ScalarIdentityPiece A) {q : Space (a + 1)}
    (hq : q ∈ negClockStateGood P) : negClockStateSup P q ≤ 0 := by
  have hne : ((fun t => negChartClock P (Fin.snoc q t)) ''
      {t | Fin.snoc q t ∈ boundedFiberRegion P.region (negChartClock P)}).Nonempty := by
    have hqmem : q ∈ nonemptyFiberBase P.region := by
      have hq0 := hq
      rw [negClockStateGood_eq] at hq0
      exact hq0
    obtain ⟨t, ht⟩ := hqmem
    have htmem : Fin.snoc q t ∈ boundedFiberRegion P.region (negChartClock P) := by
      refine ⟨ht, ?_⟩
      rw [Fin.init_snoc]
      simpa [negClockStateGood] using hq
    exact ⟨negChartClock P (Fin.snoc q t), t, htmem, rfl⟩
  apply csSup_le hne
  intro y hy
  obtain ⟨t, ht, rfl⟩ := hy
  exact negChartClock_nonpos P ht.1

theorem negClock_param_bounded (P : ScalarIdentityPiece A) (p : Space a) :
    p ∈ boundedFiberBase (negClockStateGood P) (negClockStateSup P) := by
  refine ⟨0, (mem_fiberUpperBounds_iff (negClockStateGood P) (negClockStateSup P) p 0).mpr ?_⟩
  intro t ht
  exact negClockStateSup_nonpos P ht

def negClockGoodBase (P : ScalarIdentityPiece A) : Set (Space a) :=
  {p | p ∈ nonemptyFiberBase (negClockStateGood P) ∧
    p ∈ boundedFiberBase (negClockStateGood P) (negClockStateSup P)}

theorem negClockGoodBase_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (negClockGoodBase P) := by
  convert (nonemptyFiberBase_definable (negClockStateGood_definable P)).inter
      (boundedFiberBase_definable (negClockStateSup_definable P)) using 1
  ext p
  simp only [negClockGoodBase, mem_inter_iff, mem_ofPred_eq]

theorem negClockGoodBase_eq (P : ScalarIdentityPiece A) :
    negClockGoodBase P = nonemptyFiberBase (negClockStateGood P) := by
  ext p
  constructor
  · intro hp
    exact hp.1
  · intro hp
    exact ⟨hp, negClock_param_bounded P p⟩

def negClockGoodRaw (P : ScalarIdentityPiece A) : Set (Space (a + 1)) :=
  {q | q ∈ negClockStateGood P ∧ Fin.init q ∈ negClockGoodBase P}

theorem negClockGoodRaw_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (negClockGoodRaw P) := by
  convert (negClockStateGood_definable P).inter
      (initMember_definable (negClockGoodBase_definable P)) using 1
  ext q
  simp only [negClockGoodRaw, mem_inter_iff, mem_ofPred_eq]

theorem nonemptyFiberBase_negClockGoodRaw (P : ScalarIdentityPiece A) :
    nonemptyFiberBase (negClockGoodRaw P) = negClockGoodBase P := by
  ext p
  constructor
  · rintro ⟨t, ht⟩
    simpa [Fin.init_snoc] using ht.2
  · intro hp
    have hp0 := hp
    rw [negClockGoodBase_eq] at hp
    obtain ⟨t, ht⟩ := hp
    exact ⟨t, ht, by simpa [Fin.init_snoc] using hp0⟩

theorem negClockGoodRaw_bddAbove (P : ScalarIdentityPiece A) (p : Space a)
    (hne : ∃ t, Fin.snoc p t ∈ negClockGoodRaw P) :
    BddAbove ((fun t => negClockStateSup P (Fin.snoc p t)) ''
      {t | Fin.snoc p t ∈ negClockGoodRaw P}) := by
  obtain ⟨t, ht⟩ := hne
  have hp : p ∈ negClockGoodBase P := by simpa [Fin.init_snoc] using ht.2
  obtain ⟨M, hM⟩ := hp.2
  have hbound :=
    (mem_fiberUpperBounds_iff (negClockStateGood P) (negClockStateSup P) p M).mp hM
  refine ⟨M, ?_⟩
  intro y hy
  obtain ⟨s, hs, rfl⟩ := hy
  exact hbound s hs.1

def negClockCeiling (P : ScalarIdentityPiece A) : Space a → ℝ :=
  fiberSupremum (negClockGoodRaw P) (negClockStateSup P)

theorem negClockCeiling_definable (P : ScalarIdentityPiece A) :
    GloballySubanalyticOn (negClockGoodBase P) (negClockCeiling P) := by
  have h := fiberSupremum_definable
    (globallySubanalyticOn_mono (negClockStateSup_definable P)
      (negClockGoodRaw_definable P) (fun _ hq => hq.1))
    (fun p hp => negClockGoodRaw_bddAbove P p hp)
  have hbase : {p | ∃ t, Fin.snoc p t ∈ negClockGoodRaw P} = negClockGoodBase P := by
    simpa [nonemptyFiberBase] using nonemptyFiberBase_negClockGoodRaw P
  rw [hbase] at h
  unfold negClockCeiling
  exact h

def chartClockFloor (P : ScalarIdentityPiece A) : Space a → ℝ :=
  fun p => -1 * negClockCeiling P p

theorem chartClockFloor_definable (P : ScalarIdentityPiece A) :
    GloballySubanalyticOn (negClockGoodBase P) (chartClockFloor P) := by
  unfold chartClockFloor
  exact globallySubanalyticOn_const_mul (negClockCeiling_definable P) (-1)

theorem negClock_le_ceiling (P : ScalarIdentityPiece A) {x : Space (a + 2)}
    (hx : x ∈ P.region) (hp : chartParameters x ∈ negClockGoodBase P) :
    negChartClock P x ≤ negClockCeiling P (chartParameters x) := by
  have hqne : Fin.init x ∈ nonemptyFiberBase P.region :=
    ⟨x (Fin.last (a + 1)), by simpa [Fin.snoc_init_self] using hx⟩
  have hqbd : Fin.init x ∈ boundedFiberBase P.region (negChartClock P) :=
    negChartClock_state_bounded P (Fin.init x)
  have hqgood : Fin.init x ∈ negClockStateGood P := ⟨hqne, hqbd⟩
  have hxmem : x ∈ boundedFiberRegion P.region (negChartClock P) := ⟨hx, hqgood⟩
  have hstate : negChartClock P x ≤ negClockStateSup P (Fin.init x) := by
    apply le_csSup
      (boundedFiberRegion_bddAbove (Fin.init x)
        ⟨x (Fin.last (a + 1)), by simpa [Fin.snoc_init_self] using hxmem⟩)
    refine ⟨x (Fin.last (a + 1)), ?_, ?_⟩
    · simpa [Fin.snoc_init_self] using hxmem
    · simp [Fin.snoc_init_self]
  have hqraw : Fin.init x ∈ negClockGoodRaw P := by
    refine ⟨hqgood, ?_⟩
    simpa [chartParameters_eq_init] using hp
  have hraw : negClockStateSup P (Fin.init x) ≤
      negClockCeiling P (chartParameters x) := by
    apply le_csSup (negClockGoodRaw_bddAbove P (chartParameters x) ?_)
    · refine ⟨(Fin.init x) (Fin.last a), ?_, ?_⟩
      · have hsnoc :
            Fin.snoc (chartParameters x) ((Fin.init x) (Fin.last a)) = Fin.init x := by
          rw [chartParameters_eq_init]
          exact Fin.snoc_init_self (Fin.init x)
        simpa [hsnoc] using hqraw
      · simp [chartParameters_eq_init, Fin.snoc_init_self]
    · refine ⟨(Fin.init x) (Fin.last a), ?_⟩
      have hsnoc :
          Fin.snoc (chartParameters x) ((Fin.init x) (Fin.last a)) = Fin.init x := by
        rw [chartParameters_eq_init]
        exact Fin.snoc_init_self (Fin.init x)
      simpa [hsnoc] using hqraw
  exact le_trans hstate hraw

theorem chartClock_ge_floor (P : ScalarIdentityPiece A) {x : Space (a + 2)}
    (hx : x ∈ P.region) (hp : chartParameters x ∈ negClockGoodBase P) :
    chartClockFloor P (chartParameters x) ≤ chartClock P x := by
  have h := negClock_le_ceiling P hx hp
  unfold negChartClock at h
  rw [neg_one_mul] at h
  unfold chartClockFloor
  rw [neg_one_mul]
  linarith

theorem negClock_approaches_ceiling (P : ScalarIdentityPiece A) {p : Space a}
    (hp : p ∈ negClockGoodBase P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ P.region, chartParameters x = p ∧
      negClockCeiling P p - δ < negChartClock P x ∧
      negChartClock P x ≤ negClockCeiling P p := by
  have hdrop : negClockCeiling P p - δ < negClockCeiling P p := sub_lt_self _ hδ
  obtain ⟨t0, ht0⟩ := hp.1
  have ht0raw : Fin.snoc p t0 ∈ negClockGoodRaw P :=
    ⟨ht0, by simpa [Fin.init_snoc] using hp⟩
  have hneRaw : ((fun t => negClockStateSup P (Fin.snoc p t)) ''
      {t | Fin.snoc p t ∈ negClockGoodRaw P}).Nonempty :=
    ⟨negClockStateSup P (Fin.snoc p t0), t0, ht0raw, rfl⟩
  obtain ⟨y, hy, hylt⟩ := exists_lt_of_lt_csSup hneRaw hdrop
  obtain ⟨t, ht, rfl⟩ := hy
  have hqne : Fin.snoc p t ∈
      nonemptyFiberBase (boundedFiberRegion P.region (negChartClock P)) := by
    have hsg : Fin.snoc p t ∈ negClockStateGood P := ht.1
    simpa [negClockStateGood, nonemptyFiberBase_boundedFiberRegion] using hsg
  obtain ⟨s0, hs0⟩ := hqne
  have hfiber : ((fun s => negChartClock P (Fin.snoc (Fin.snoc p t) s)) ''
      {s | Fin.snoc (Fin.snoc p t) s ∈
        boundedFiberRegion P.region (negChartClock P)}).Nonempty :=
    ⟨negChartClock P (Fin.snoc (Fin.snoc p t) s0), s0, hs0, rfl⟩
  obtain ⟨z, hz, hzlt⟩ := exists_lt_of_lt_csSup hfiber hylt
  obtain ⟨s, hs, rfl⟩ := hz
  refine ⟨Fin.snoc (Fin.snoc p t) s, hs.1, chartParameters_snoc_snoc p t s, hzlt, ?_⟩
  have hstate : negChartClock P (Fin.snoc (Fin.snoc p t) s) ≤
      negClockStateSup P (Fin.snoc p t) :=
    le_csSup (boundedFiberRegion_bddAbove (Fin.snoc p t) ⟨s, hs⟩) ⟨s, hs, rfl⟩
  have hraw : negClockStateSup P (Fin.snoc p t) ≤ negClockCeiling P p :=
    le_csSup (negClockGoodRaw_bddAbove P p ⟨t, ht⟩) ⟨t, ht, rfl⟩
  exact le_trans hstate hraw

theorem chartClock_approaches_floor (P : ScalarIdentityPiece A) {p : Space a}
    (hp : p ∈ negClockGoodBase P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ P.region, chartParameters x = p ∧
      chartClockFloor P p ≤ chartClock P x ∧
      chartClock P x < chartClockFloor P p + δ := by
  obtain ⟨x, hx, hparam, hlo, hhi⟩ := negClock_approaches_ceiling P hp hδ
  refine ⟨x, hx, hparam, ?_, ?_⟩
  · have h := hhi
    unfold negChartClock at h
    rw [neg_one_mul] at h
    unfold chartClockFloor
    rw [neg_one_mul]
    linarith
  · have h := hlo
    unfold negChartClock at h
    rw [neg_one_mul] at h
    unfold chartClockFloor
    rw [neg_one_mul]
    linarith

theorem chartClockFloor_nonneg (P : ScalarIdentityPiece A) {p : Space a}
    (hp : p ∈ negClockGoodBase P) : 0 ≤ chartClockFloor P p := by
  have hne : ((fun t => negClockStateSup P (Fin.snoc p t)) ''
      {t | Fin.snoc p t ∈ negClockGoodRaw P}).Nonempty := by
    obtain ⟨t, ht⟩ := (nonemptyFiberBase_negClockGoodRaw P).symm ▸ hp
    exact ⟨negClockStateSup P (Fin.snoc p t), t, ht, rfl⟩
  have hceil : negClockCeiling P p ≤ 0 := by
    apply csSup_le hne
    intro y hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact negClockStateSup_nonpos P ht.1
  unfold chartClockFloor
  rw [neg_one_mul]
  linarith

def chartClockPositiveFloorBase (P : ScalarIdentityPiece A) : Set (Space a) :=
  {p | p ∈ negClockGoodBase P ∧ 0 < chartClockFloor P p}

theorem chartClockPositiveFloorBase_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (chartClockPositiveFloorBase P) := by
  have h0 : GloballySubanalyticOn (negClockGoodBase P) (fun _ => (0 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn
      (negClockGoodBase_definable P) (MvPolynomial.C 0)
  convert globallySubanalytic_lt h0 (chartClockFloor_definable P) using 1
  ext p
  simp only [chartClockPositiveFloorBase, mem_ofPred_eq]

theorem chartClockFloor_positive_definable (P : ScalarIdentityPiece A) :
    GloballySubanalyticOn (chartClockPositiveFloorBase P) (chartClockFloor P) :=
  globallySubanalyticOn_mono (chartClockFloor_definable P)
    (chartClockPositiveFloorBase_definable P) (fun _ hp => hp.1)

theorem chartClockFloor_monomial_le (P : ScalarIdentityPiece A) (b : Space a → ℝ)
    {r ε : ℝ} (hr : r < 0)
    (hsmall : ∀ x ∈ P.region, |b (chartParameters x)| * chartClock P x ^ r < ε)
    {p : Space a} (hp : p ∈ chartClockPositiveFloorBase P) :
    |b p| * chartClockFloor P p ^ r ≤ ε := by
  apply monomial_floor_endpoint_le_of_approaching hr hp.2
  intro δ hδ
  obtain ⟨x, hx, hparam, hlo, hhi⟩ := chartClock_approaches_floor P hp.1 hδ
  exact ⟨chartClock P x, hlo, hhi, by simpa [hparam] using hsmall x hx⟩

theorem chartClock_vanish_on_zero_floor (P : ScalarIdentityPiece A) (b : Space a → ℝ)
    {r ε : ℝ} (hr : r < 0) (hε : 0 < ε)
    (hsmall : ∀ x ∈ P.region, |b (chartParameters x)| * chartClock P x ^ r < ε)
    {p : Space a} (hp : p ∈ negClockGoodBase P) (hfloor : chartClockFloor P p = 0) :
    b p = 0 := by
  apply monomial_vanish_of_small_values hr hε
  intro δ hδ
  obtain ⟨x, hx, hparam, -, hhi⟩ := chartClock_approaches_floor P hp hδ
  refine ⟨chartClock P x, ?_, ?_, ?_⟩
  · unfold chartClock
    exact P.positive_clock x hx
  · simpa [hparam, hfloor] using hhi
  · simpa [hparam] using hsmall x hx

theorem chartClock_upper_monomial_lt (P : ScalarIdentityPiece A) (b : Space a → ℝ)
    {r ε η : ℝ} (hr : r < 0) (hε : 0 < ε) (hη : 0 < η)
    (hsmall : ∀ x ∈ P.region, |b (chartParameters x)| * chartClock P x ^ r < ε)
    (x : Space (a + 2))
    (hx : x ∈ (upperClockPiece P (chartClockFloor_positive_definable P)
      ((η / ε) ^ r⁻¹)).region) :
    |b (chartParameters x)| * chartClock P x ^ r < η := by
  have hendpoint : ∀ p ∈ chartClockPositiveFloorBase P,
      |b p| * chartClockFloor P p ^ r ≤ ε :=
    fun p hp => chartClockFloor_monomial_le P b hr hsmall hp
  unfold chartClock chartParameters
  exact upperClockPiece_monomial_lt P (chartClockFloor_positive_definable P)
    (fun p hp => hp.2) b hr hε hη hendpoint x hx

theorem exists_chartClock_floor_contact (P : ScalarIdentityPiece A)
    (b : Space a → ℝ) {r ε η ρ : ℝ} (hr : r < 0) (hε : 0 < ε) (hη : 0 < η)
    (hρ : 0 < ρ)
    (hsmall : ∀ x ∈ P.region, |b (chartParameters x)| * chartClock P x ^ r < ε) :
    ∃ q : ℕ, ∃ k : Fin q → ℝ, (∀ i, 0 < k i) ∧
      ∀ x ∈ P.region, chartParameters x ∈ chartClockPositiveFloorBase P →
        chartClockFloor P (chartParameters x) < chartClock P x →
        |b (chartParameters x)| * chartClock P x ^ r < η ∨
          ∃ i, x ∈ (contactClockPiece P
            (scaledCeiling_definable (chartClockFloor_positive_definable P) (k i)) ρ).region := by
  have hendpoint : ∀ p ∈ chartClockPositiveFloorBase P,
      |b p| * chartClockFloor P p ^ r ≤ ε :=
    fun p hp => chartClockFloor_monomial_le P b hr hsmall hp
  obtain ⟨q, k, hk, hsplit⟩ := floor_clock_split P
    (chartClockFloor_positive_definable P) (fun p hp => hp.2) b hr hε hη hρ hendpoint
  refine ⟨q, k, hk, fun x hx hp hτ => ?_⟩
  unfold chartClock chartParameters
  exact hsplit x hx hp hτ

#print axioms negChartClock_definable
#print axioms chartClockFloor_definable
#print axioms chartClockFloor_nonneg
#print axioms chartClock_ge_floor
#print axioms chartClock_approaches_floor
#print axioms chartClockFloor_monomial_le
#print axioms chartClock_vanish_on_zero_floor
#print axioms chartClock_upper_monomial_lt
#print axioms exists_chartClock_floor_contact

end Hilbert16.TerminalModels

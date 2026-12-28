import Mathlib.Order.Bounds.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.DefinableFiberSuprema
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.RatioClockBands
/-! # A parameter ceiling for the chart clock

The chart clock is globally subanalytic on the piece. Its supremum over the
raw state, then over the raw clock, is a function of the parameters on the
bases whose fibers are bounded. Realized clocks approach that ceiling, so a
positive pure-time power bounded by `ε` is at most `ε` there. A parameter
whose chart clock is unbounded forces that coefficient to vanish.
Source: 09-subdivision.tex:113–146.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.ScalarSubdivision Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

def nonemptyFiberBase {n : ℕ} (U : Set (Space (n + 1))) : Set (Space n) :=
  {p | ∃ t, Fin.snoc p t ∈ U}

theorem nonemptyFiberBase_definable {n : ℕ} {U : Set (Space (n + 1))}
    (hU : GloballySubanalytic U) : GloballySubanalytic (nonemptyFiberBase U) := by
  simpa [nonemptyFiberBase] using hU.projection

def boundedFiberBase {n : ℕ} (U : Set (Space (n + 1))) (f : Space (n + 1) → ℝ) :
    Set (Space n) :=
  {p | ∃ M, Fin.snoc p M ∈ fiberUpperBounds U f}

theorem mem_fiberUpperBounds_iff {n : ℕ} (U : Set (Space (n + 1)))
    (f : Space (n + 1) → ℝ) (p : Space n) (M : ℝ) :
    Fin.snoc p M ∈ fiberUpperBounds U f ↔
      ∀ t, Fin.snoc p t ∈ U → f (Fin.snoc p t) ≤ M := by
  simp only [fiberUpperBounds, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]

theorem boundedFiberBase_definable {n : ℕ} {U : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (hf : GloballySubanalyticOn U f) :
    GloballySubanalytic (boundedFiberBase U f) := by
  simpa [boundedFiberBase] using (fiberUpperBounds_definable hf).projection

def boundedNonemptyFiberBase {n : ℕ} (U : Set (Space (n + 1)))
    (f : Space (n + 1) → ℝ) : Set (Space n) :=
  nonemptyFiberBase U ∩ boundedFiberBase U f

theorem boundedNonemptyFiberBase_definable {n : ℕ} {U : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (hf : GloballySubanalyticOn U f) :
    GloballySubanalytic (boundedNonemptyFiberBase U f) := by
  simpa [boundedNonemptyFiberBase] using
    (nonemptyFiberBase_definable (globallySubanalyticOn_domain hf)).inter
      (boundedFiberBase_definable hf)

def boundedFiberRegion {n : ℕ} (U : Set (Space (n + 1))) (f : Space (n + 1) → ℝ) :
    Set (Space (n + 1)) :=
  {x | x ∈ U ∧ Fin.init x ∈ boundedNonemptyFiberBase U f}

theorem init_eq_castSucc {n : ℕ} (x : Space (n + 1)) :
    Fin.init x = fun i => x i.castSucc := by
  funext i
  rfl

theorem initMember_definable {n : ℕ} {B : Set (Space n)} (hB : GloballySubanalytic B) :
    GloballySubanalytic {x : Space (n + 1) | Fin.init x ∈ B} := by
  have h := hB.polynomialPreimage (fun i => MvPolynomial.X i.castSucc)
  simp only [MvPolynomial.eval_X] at h
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, init_eq_castSucc]

theorem boundedFiberRegion_definable {n : ℕ} {U : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (hf : GloballySubanalyticOn U f) :
    GloballySubanalytic (boundedFiberRegion U f) := by
  convert (globallySubanalyticOn_domain hf).inter
      (initMember_definable (boundedNonemptyFiberBase_definable hf)) using 1
  ext x
  simp only [boundedFiberRegion, mem_inter_iff, mem_ofPred_eq]

theorem nonemptyFiberBase_boundedFiberRegion {n : ℕ} (U : Set (Space (n + 1)))
    (f : Space (n + 1) → ℝ) :
    nonemptyFiberBase (boundedFiberRegion U f) = boundedNonemptyFiberBase U f := by
  ext p
  constructor
  · rintro ⟨t, ht⟩
    simpa [Fin.init_snoc] using ht.2
  · intro hp
    obtain ⟨t, ht⟩ := hp.1
    exact ⟨t, ht, by simpa [Fin.init_snoc] using hp⟩

theorem boundedFiberRegion_bddAbove {n : ℕ} {U : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (p : Space n)
    (hne : ∃ t, Fin.snoc p t ∈ boundedFiberRegion U f) :
    BddAbove ((fun t => f (Fin.snoc p t)) '' {t | Fin.snoc p t ∈ boundedFiberRegion U f}) := by
  obtain ⟨t, ht⟩ := hne
  have hp : p ∈ boundedNonemptyFiberBase U f := by simpa [Fin.init_snoc] using ht.2
  obtain ⟨M, hM⟩ := hp.2
  have hbound := (mem_fiberUpperBounds_iff U f p M).mp hM
  refine ⟨M, ?_⟩
  intro y hy
  obtain ⟨s, hs, rfl⟩ := hy
  exact hbound s hs.1

theorem boundedFiberSupremum_definable {n : ℕ} {U : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (hf : GloballySubanalyticOn U f) :
    GloballySubanalyticOn (nonemptyFiberBase (boundedFiberRegion U f))
      (fiberSupremum (boundedFiberRegion U f) f) :=
  fiberSupremum_definable
    (globallySubanalyticOn_mono hf (boundedFiberRegion_definable hf) (fun _ hx => hx.1))
    (fun p hp => boundedFiberRegion_bddAbove p hp)

theorem globallySubanalytic_union {n : ℕ} {S T : Set (Space n)}
    (hS : GloballySubanalytic S) (hT : GloballySubanalytic T) :
    GloballySubanalytic (S ∪ T) := by
  convert (hS.compl.inter hT.compl).compl using 1
  ext x
  simp only [mem_union, mem_inter_iff, mem_compl_iff]
  tauto

theorem castAdd_two_eq_double_castSucc {n : ℕ} (i : Fin n) :
    Fin.castAdd 2 i = i.castSucc.castSucc := by
  ext
  rfl

def chartParameters {a : ℕ} (x : Space (a + 2)) : Space a :=
  fun i => x (Fin.castAdd 2 i)

theorem chartParameters_eq_init {a : ℕ} (x : Space (a + 2)) :
    chartParameters x = Fin.init (Fin.init x) := by
  funext i
  simp only [chartParameters, init_eq_castSucc]
  rw [castAdd_two_eq_double_castSucc]

theorem chartParameters_snoc_snoc {a : ℕ} (p : Space a) (t s : ℝ) :
    chartParameters (Fin.snoc (Fin.snoc p t) s) = p := by
  rw [chartParameters_eq_init, Fin.init_snoc, Fin.init_snoc]

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def chartClock (P : ScalarIdentityPiece A) (x : Space (a + 2)) : ℝ :=
  (P.coordinate x).1

theorem chartClock_definable (P : ScalarIdentityPiece A) :
    GloballySubanalyticOn P.region (chartClock P) := by
  unfold chartClock
  simpa using P.coordinate_definable 0

def chartClockStateGood (P : ScalarIdentityPiece A) : Set (Space (a + 1)) :=
  boundedNonemptyFiberBase P.region (chartClock P)

def chartClockStateBad (P : ScalarIdentityPiece A) : Set (Space (a + 1)) :=
  {q | q ∈ nonemptyFiberBase P.region ∧ q ∉ boundedFiberBase P.region (chartClock P)}

def chartClockStateSup (P : ScalarIdentityPiece A) : Space (a + 1) → ℝ :=
  fiberSupremum (boundedFiberRegion P.region (chartClock P)) (chartClock P)

theorem chartClockStateGood_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (chartClockStateGood P) := by
  simpa [chartClockStateGood] using
    boundedNonemptyFiberBase_definable (chartClock_definable P)

theorem chartClockStateBad_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (chartClockStateBad P) := by
  convert (nonemptyFiberBase_definable P.region_definable).inter
      (boundedFiberBase_definable (chartClock_definable P)).compl using 1
  ext q
  simp only [chartClockStateBad, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]

theorem chartClockStateSup_definable (P : ScalarIdentityPiece A) :
    GloballySubanalyticOn (chartClockStateGood P) (chartClockStateSup P) := by
  have h := boundedFiberSupremum_definable (chartClock_definable P)
  rw [nonemptyFiberBase_boundedFiberRegion P.region (chartClock P)] at h
  simpa [chartClockStateSup, chartClockStateGood] using h

def chartClockBadStateParameters (P : ScalarIdentityPiece A) : Set (Space a) :=
  nonemptyFiberBase (chartClockStateBad P)

def chartClockUnboundedSupParameters (P : ScalarIdentityPiece A) : Set (Space a) :=
  {p | p ∈ nonemptyFiberBase (chartClockStateGood P) ∧
    p ∉ boundedFiberBase (chartClockStateGood P) (chartClockStateSup P)}

def chartClockUnboundedBase (P : ScalarIdentityPiece A) : Set (Space a) :=
  chartClockBadStateParameters P ∪ chartClockUnboundedSupParameters P

def chartClockGoodBase (P : ScalarIdentityPiece A) : Set (Space a) :=
  {p | p ∈ nonemptyFiberBase (chartClockStateGood P) ∧
    p ∈ boundedFiberBase (chartClockStateGood P) (chartClockStateSup P) ∧
    p ∉ chartClockBadStateParameters P}

theorem chartClockBadStateParameters_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (chartClockBadStateParameters P) := by
  unfold chartClockBadStateParameters nonemptyFiberBase
  exact (chartClockStateBad_definable P).projection

theorem chartClockUnboundedSupParameters_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (chartClockUnboundedSupParameters P) := by
  convert (nonemptyFiberBase_definable (chartClockStateGood_definable P)).inter
      (boundedFiberBase_definable (chartClockStateSup_definable P)).compl using 1
  ext p
  simp only [chartClockUnboundedSupParameters, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]

theorem chartClockUnboundedBase_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (chartClockUnboundedBase P) := by
  simpa [chartClockUnboundedBase] using
    globallySubanalytic_union (chartClockBadStateParameters_definable P)
      (chartClockUnboundedSupParameters_definable P)

theorem chartClockGoodBase_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (chartClockGoodBase P) := by
  convert ((nonemptyFiberBase_definable (chartClockStateGood_definable P)).inter
      (boundedFiberBase_definable (chartClockStateSup_definable P))).inter
      (chartClockBadStateParameters_definable P).compl using 1
  ext p
  simp only [chartClockGoodBase, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
  tauto

def chartClockGoodRaw (P : ScalarIdentityPiece A) : Set (Space (a + 1)) :=
  {q | q ∈ chartClockStateGood P ∧ Fin.init q ∈ chartClockGoodBase P}

theorem chartClockGoodRaw_definable (P : ScalarIdentityPiece A) :
    GloballySubanalytic (chartClockGoodRaw P) := by
  convert (chartClockStateGood_definable P).inter
      (initMember_definable (chartClockGoodBase_definable P)) using 1
  ext q
  simp only [chartClockGoodRaw, mem_inter_iff, mem_ofPred_eq]

theorem nonemptyFiberBase_chartClockGoodRaw (P : ScalarIdentityPiece A) :
    nonemptyFiberBase (chartClockGoodRaw P) = chartClockGoodBase P := by
  ext p
  constructor
  · rintro ⟨t, ht⟩
    simpa [Fin.init_snoc] using ht.2
  · intro hp
    obtain ⟨t, ht⟩ := hp.1
    exact ⟨t, ht, by simpa [Fin.init_snoc] using hp⟩

theorem chartClockGoodRaw_bddAbove (P : ScalarIdentityPiece A) (p : Space a)
    (hne : ∃ t, Fin.snoc p t ∈ chartClockGoodRaw P) :
    BddAbove ((fun t => chartClockStateSup P (Fin.snoc p t)) ''
      {t | Fin.snoc p t ∈ chartClockGoodRaw P}) := by
  obtain ⟨t, ht⟩ := hne
  have hp : p ∈ chartClockGoodBase P := by simpa [Fin.init_snoc] using ht.2
  obtain ⟨M, hM⟩ := hp.2.1
  have hbound :=
    (mem_fiberUpperBounds_iff (chartClockStateGood P) (chartClockStateSup P) p M).mp hM
  refine ⟨M, ?_⟩
  intro y hy
  obtain ⟨s, hs, rfl⟩ := hy
  exact hbound s hs.1

def chartClockCeiling (P : ScalarIdentityPiece A) : Space a → ℝ :=
  fiberSupremum (chartClockGoodRaw P) (chartClockStateSup P)

theorem chartClockCeiling_definable (P : ScalarIdentityPiece A) :
    GloballySubanalyticOn (chartClockGoodBase P) (chartClockCeiling P) := by
  have h := fiberSupremum_definable
    (globallySubanalyticOn_mono (chartClockStateSup_definable P)
      (chartClockGoodRaw_definable P) (fun _ hq => hq.1))
    (fun p hp => chartClockGoodRaw_bddAbove P p hp)
  have hbase : {p | ∃ t, Fin.snoc p t ∈ chartClockGoodRaw P} = chartClockGoodBase P := by
    simpa [nonemptyFiberBase] using nonemptyFiberBase_chartClockGoodRaw P
  rw [hbase] at h
  unfold chartClockCeiling
  exact h

theorem chartClock_le_ceiling (P : ScalarIdentityPiece A) {x : Space (a + 2)}
    (hx : x ∈ P.region) (hp : chartParameters x ∈ chartClockGoodBase P) :
    chartClock P x ≤ chartClockCeiling P (chartParameters x) := by
  have hqne : Fin.init x ∈ nonemptyFiberBase P.region :=
    ⟨x (Fin.last (a + 1)), by simpa [Fin.snoc_init_self] using hx⟩
  have hqbd : Fin.init x ∈ boundedFiberBase P.region (chartClock P) := by
    by_contra hnot
    have hqbad : Fin.init x ∈ chartClockStateBad P := ⟨hqne, hnot⟩
    have hpbad : chartParameters x ∈ chartClockBadStateParameters P := by
      refine ⟨(Fin.init x) (Fin.last a), ?_⟩
      have hsnoc :
          Fin.snoc (chartParameters x) ((Fin.init x) (Fin.last a)) = Fin.init x := by
        rw [chartParameters_eq_init]
        exact Fin.snoc_init_self (Fin.init x)
      simpa [chartClockBadStateParameters, hsnoc] using hqbad
    exact hp.2.2 hpbad
  have hqgood : Fin.init x ∈ chartClockStateGood P := ⟨hqne, hqbd⟩
  have hxmem : x ∈ boundedFiberRegion P.region (chartClock P) := ⟨hx, hqgood⟩
  have hstate : chartClock P x ≤ chartClockStateSup P (Fin.init x) := by
    apply le_csSup
      (boundedFiberRegion_bddAbove (Fin.init x)
        ⟨x (Fin.last (a + 1)), by simpa [Fin.snoc_init_self] using hxmem⟩)
    refine ⟨x (Fin.last (a + 1)), ?_, ?_⟩
    · simpa [Fin.snoc_init_self] using hxmem
    · simp [Fin.snoc_init_self]
  have hqraw : Fin.init x ∈ chartClockGoodRaw P := by
    refine ⟨hqgood, ?_⟩
    simpa [chartParameters_eq_init] using hp
  have hraw : chartClockStateSup P (Fin.init x) ≤
      chartClockCeiling P (chartParameters x) := by
    apply le_csSup (chartClockGoodRaw_bddAbove P (chartParameters x) ?_)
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

theorem chartClock_approaches_ceiling (P : ScalarIdentityPiece A) {p : Space a}
    (hp : p ∈ chartClockGoodBase P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ P.region, chartParameters x = p ∧
      chartClockCeiling P p - δ < chartClock P x ∧
      chartClock P x ≤ chartClockCeiling P p := by
  have hdrop : chartClockCeiling P p - δ < chartClockCeiling P p := sub_lt_self _ hδ
  obtain ⟨t0, ht0⟩ := hp.1
  have ht0raw : Fin.snoc p t0 ∈ chartClockGoodRaw P :=
    ⟨ht0, by simpa [Fin.init_snoc] using hp⟩
  have hneRaw : ((fun t => chartClockStateSup P (Fin.snoc p t)) ''
      {t | Fin.snoc p t ∈ chartClockGoodRaw P}).Nonempty :=
    ⟨chartClockStateSup P (Fin.snoc p t0), t0, ht0raw, rfl⟩
  obtain ⟨y, hy, hylt⟩ := exists_lt_of_lt_csSup hneRaw hdrop
  obtain ⟨t, ht, rfl⟩ := hy
  have hqne : Fin.snoc p t ∈
      nonemptyFiberBase (boundedFiberRegion P.region (chartClock P)) := by
    have hsg : Fin.snoc p t ∈ chartClockStateGood P := ht.1
    simpa [chartClockStateGood, nonemptyFiberBase_boundedFiberRegion] using hsg
  obtain ⟨s0, hs0⟩ := hqne
  have hfiber : ((fun s => chartClock P (Fin.snoc (Fin.snoc p t) s)) ''
      {s | Fin.snoc (Fin.snoc p t) s ∈
        boundedFiberRegion P.region (chartClock P)}).Nonempty :=
    ⟨chartClock P (Fin.snoc (Fin.snoc p t) s0), s0, hs0, rfl⟩
  obtain ⟨z, hz, hzlt⟩ := exists_lt_of_lt_csSup hfiber hylt
  obtain ⟨s, hs, rfl⟩ := hz
  refine ⟨Fin.snoc (Fin.snoc p t) s, hs.1, chartParameters_snoc_snoc p t s, hzlt, ?_⟩
  have hstate : chartClock P (Fin.snoc (Fin.snoc p t) s) ≤
      chartClockStateSup P (Fin.snoc p t) :=
    le_csSup (boundedFiberRegion_bddAbove (Fin.snoc p t) ⟨s, hs⟩) ⟨s, hs, rfl⟩
  have hraw : chartClockStateSup P (Fin.snoc p t) ≤ chartClockCeiling P p :=
    le_csSup (chartClockGoodRaw_bddAbove P p ⟨t, ht⟩) ⟨t, ht, rfl⟩
  exact le_trans hstate hraw

theorem chartClockCeiling_pos (P : ScalarIdentityPiece A) {p : Space a}
    (hp : p ∈ chartClockGoodBase P) : 0 < chartClockCeiling P p := by
  obtain ⟨x, hx, hparam, -, hle⟩ := chartClock_approaches_ceiling P hp zero_lt_one
  have hτ : 0 < chartClock P x := by
    unfold chartClock
    exact P.positive_clock x hx
  exact lt_of_lt_of_le hτ (by simpa [hparam] using hle)

theorem chartClockState_not_bddAbove (P : ScalarIdentityPiece A) {q : Space (a + 1)}
    (hq : q ∈ chartClockStateBad P) :
    ¬ BddAbove ((fun s => chartClock P (Fin.snoc q s)) '' {s | Fin.snoc q s ∈ P.region}) := by
  intro hbd
  obtain ⟨M, hM⟩ := hbd
  have hup : Fin.snoc q M ∈ fiberUpperBounds P.region (chartClock P) := by
    rw [mem_fiberUpperBounds_iff]
    intro s hs
    exact (mem_upperBounds.mp hM) (chartClock P (Fin.snoc q s)) ⟨s, hs, rfl⟩
  exact hq.2 ⟨M, hup⟩

theorem chartClockSup_not_bddAbove (P : ScalarIdentityPiece A) {p : Space a}
    (hp : p ∈ chartClockUnboundedSupParameters P) :
    ¬ BddAbove ((fun t => chartClockStateSup P (Fin.snoc p t)) ''
      {t | Fin.snoc p t ∈ chartClockStateGood P}) := by
  intro hbd
  obtain ⟨M, hM⟩ := hbd
  have hup : Fin.snoc p M ∈
      fiberUpperBounds (chartClockStateGood P) (chartClockStateSup P) := by
    rw [mem_fiberUpperBounds_iff]
    intro t ht
    exact (mem_upperBounds.mp hM) (chartClockStateSup P (Fin.snoc p t)) ⟨t, ht, rfl⟩
  exact hp.2 ⟨M, hup⟩

theorem chartClock_arbitrarily_large (P : ScalarIdentityPiece A) {p : Space a}
    (hp : p ∈ chartClockUnboundedBase P) :
    ∀ M : ℝ, ∃ x ∈ P.region, chartParameters x = p ∧ M < chartClock P x := by
  intro M
  rcases (mem_union _ _ _).mp hp with hp | hp
  · obtain ⟨t, ht⟩ := hp
    obtain ⟨y, hy, hyM⟩ :=
      (not_bddAbove_iff.mp (chartClockState_not_bddAbove P ht)) M
    obtain ⟨s, hs, rfl⟩ := hy
    exact ⟨Fin.snoc (Fin.snoc p t) s, hs, chartParameters_snoc_snoc p t s, hyM⟩
  · obtain ⟨y, hy, hyM⟩ :=
      (not_bddAbove_iff.mp (chartClockSup_not_bddAbove P hp)) M
    obtain ⟨t, ht, rfl⟩ := hy
    have hqne : Fin.snoc p t ∈
        nonemptyFiberBase (boundedFiberRegion P.region (chartClock P)) := by
      simpa [chartClockStateGood, nonemptyFiberBase_boundedFiberRegion] using ht
    obtain ⟨s0, hs0⟩ := hqne
    have hfiber : ((fun s => chartClock P (Fin.snoc (Fin.snoc p t) s)) ''
        {s | Fin.snoc (Fin.snoc p t) s ∈
          boundedFiberRegion P.region (chartClock P)}).Nonempty :=
      ⟨chartClock P (Fin.snoc (Fin.snoc p t) s0), s0, hs0, rfl⟩
    obtain ⟨z, hz, hzM⟩ := exists_lt_of_lt_csSup hfiber hyM
    obtain ⟨s, hs, rfl⟩ := hz
    exact ⟨Fin.snoc (Fin.snoc p t) s, hs.1, chartParameters_snoc_snoc p t s, hzM⟩

theorem monomial_vanish_on_unbounded_chart_clock (P : ScalarIdentityPiece A)
    (b : Space a → ℝ) {r ε : ℝ} (hr : 0 < r)
    (hsmall : ∀ x ∈ P.region, |b (chartParameters x)| * chartClock P x ^ r < ε)
    {p : Space a} (hp : p ∈ chartClockUnboundedBase P) : b p = 0 := by
  apply monomial_vanish_of_large_values (b := b p) hr
  intro M
  obtain ⟨x, hx, hparam, hτ⟩ := chartClock_arbitrarily_large P hp M
  exact ⟨chartClock P x, hτ, by simpa [hparam] using hsmall x hx⟩

theorem chartClockCeiling_monomial_le (P : ScalarIdentityPiece A) (b : Space a → ℝ)
    {r ε : ℝ} (hr : 0 < r)
    (hsmall : ∀ x ∈ P.region, |b (chartParameters x)| * chartClock P x ^ r < ε)
    {p : Space a} (hp : p ∈ chartClockGoodBase P) :
    |b p| * chartClockCeiling P p ^ r ≤ ε := by
  apply monomial_endpoint_le_of_approaching (b := b p) hr (chartClockCeiling_pos P hp)
  intro δ hδ
  obtain ⟨x, hx, hparam, hlo, hhi⟩ := chartClock_approaches_ceiling P hp hδ
  exact ⟨chartClock P x, hlo, hhi, by simpa [hparam] using hsmall x hx⟩

theorem chartClock_ratio_monomial_lt (P : ScalarIdentityPiece A) (b : Space a → ℝ)
    {r ε η : ℝ} (hr : 0 < r) (hε : 0 < ε) (hη : 0 < η)
    (hsmall : ∀ x ∈ P.region, |b (chartParameters x)| * chartClock P x ^ r < ε)
    (x : Space (a + 2))
    (hx : x ∈ (ratioClockPiece P (chartClockCeiling_definable P) 0
      ((η / ε) ^ r⁻¹)).region) :
    |b (chartParameters x)| * chartClock P x ^ r < η := by
  have hendpoint : ∀ p ∈ chartClockGoodBase P,
      |b p| * chartClockCeiling P p ^ r ≤ ε :=
    fun p hp => chartClockCeiling_monomial_le P b hr hsmall hp
  unfold chartClock chartParameters
  exact ratioClockPiece_monomial_lt P (chartClockCeiling_definable P) b hr hε hη
    hendpoint x hx

theorem exists_chartClock_nonsmall_contact (P : ScalarIdentityPiece A)
    (b : Space a → ℝ) {r ε η ρ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hη : 0 < η)
    (hρ : 0 < ρ)
    (hsmall : ∀ x ∈ P.region, |b (chartParameters x)| * chartClock P x ^ r < ε) :
    ∃ q : ℕ, ∃ k : Fin q → ℝ, (∀ i, 0 < k i) ∧
      ∀ x ∈ P.region, chartParameters x ∈ chartClockGoodBase P →
        η ≤ |b (chartParameters x)| * chartClock P x ^ r →
        ∃ i, x ∈ (contactClockPiece P
          (scaledCeiling_definable (chartClockCeiling_definable P) (k i)) ρ).region := by
  obtain ⟨q, k, hk, hcover⟩ := exists_ceiling_contact_cover_le P
    (chartClockCeiling_definable P) (fun p hp => chartClockCeiling_pos P hp)
    (θ := (η / ε) ^ r⁻¹) (smallness_ratio_pos hε hη) hρ
  refine ⟨q, k, hk, fun x hx hp hlow => ?_⟩
  have hg0 : 0 < chartClockCeiling P (chartParameters x) := chartClockCeiling_pos P hp
  have hbound := chartClockCeiling_monomial_le P b hr hsmall hp
  have hτ0 : 0 < chartClock P x := P.positive_clock x hx
  have hτle : chartClock P x ≤ chartClockCeiling P (chartParameters x) :=
    chartClock_le_ceiling P hx hp
  have hratio :
      (η / ε) ^ r⁻¹ ≤ chartClock P x / chartClockCeiling P (chartParameters x) ∧
        chartClock P x / chartClockCeiling P (chartParameters x) ≤ 1 := by
    rcases lt_or_eq_of_le hτle with hlt | heq
    · have hpair := nonsmall_monomial_ratio (b := b (chartParameters x))
        (g := chartClockCeiling P (chartParameters x)) (τ := chartClock P x)
        hr hg0 hε hη hτ0 hlt hbound hlow
      exact ⟨hpair.1, le_of_lt hpair.2⟩
    · have hηε : η ≤ ε := by
        have hle : |b (chartParameters x)| * chartClock P x ^ r ≤ ε := by
          simpa [heq] using hbound
        exact le_trans hlow hle
      have hθ1 := smallness_ratio_le_one hε hη hηε hr
      have h1 : chartClock P x / chartClockCeiling P (chartParameters x) = 1 := by
        rw [heq, div_self (ne_of_gt hg0)]
      exact ⟨by simpa [h1] using hθ1, le_of_eq h1⟩
  exact hcover x hx hp hratio.1 hratio.2

def chartParameterRegion (P : ScalarIdentityPiece A) (B : Set (Space a)) :
    Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ chartParameters x ∈ B}

theorem chartParameterRegion_definable (P : ScalarIdentityPiece A) {B : Set (Space a)}
    (hB : GloballySubanalytic B) :
    GloballySubanalytic (chartParameterRegion P B) := by
  have hbase := hB.polynomialPreimage (fun i => MvPolynomial.X (Fin.castAdd 2 i))
  simp only [MvPolynomial.eval_X] at hbase
  convert P.region_definable.inter hbase using 1
  ext x
  unfold chartParameterRegion chartParameters
  simp only [mem_ofPred_eq, mem_inter_iff]

theorem chartParameterRegion_fiber_open (P : ScalarIdentityPiece A) (B : Set (Space a))
    (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ chartParameterRegion P B} := by
  by_cases hp : p ∈ B
  · convert P.region_fiber_open p using 1
    ext z
    unfold chartParameterRegion chartParameters
    simp only [mem_ofPred_eq, Fin.append_left, hp, and_true]
  · convert (isOpen_empty : IsOpen (∅ : Set Plane)) using 1
    ext z
    unfold chartParameterRegion chartParameters
    simp only [mem_ofPred_eq, Fin.append_left, hp, and_false, mem_empty_iff_false]

def chartParameterPiece (P : ScalarIdentityPiece A) {B : Set (Space a)}
    (hB : GloballySubanalytic B) : ScalarIdentityPiece A :=
  restrictScalarPiece P (chartParameterRegion P B) (fun _ hx => hx.1)
    (chartParameterRegion_fiber_open P B) (chartParameterRegion_definable P hB)

theorem chartClock_good_or_unbounded (P : ScalarIdentityPiece A) {x : Space (a + 2)}
    (hx : x ∈ P.region) :
    chartParameters x ∈ chartClockGoodBase P ∨
      chartParameters x ∈ chartClockUnboundedBase P := by
  have hqne : Fin.init x ∈ nonemptyFiberBase P.region :=
    ⟨x (Fin.last (a + 1)), by simpa [Fin.snoc_init_self] using hx⟩
  by_cases hqbd : Fin.init x ∈ boundedFiberBase P.region (chartClock P)
  · have hqgood : Fin.init x ∈ chartClockStateGood P := ⟨hqne, hqbd⟩
    have hpne : chartParameters x ∈ nonemptyFiberBase (chartClockStateGood P) := by
      refine ⟨(Fin.init x) (Fin.last a), ?_⟩
      have hsnoc :
          Fin.snoc (chartParameters x) ((Fin.init x) (Fin.last a)) = Fin.init x := by
        rw [chartParameters_eq_init]
        exact Fin.snoc_init_self (Fin.init x)
      simpa [hsnoc] using hqgood
    by_cases hpbd : chartParameters x ∈
        boundedFiberBase (chartClockStateGood P) (chartClockStateSup P)
    · by_cases hpbad : chartParameters x ∈ chartClockBadStateParameters P
      · exact Or.inr (by
          simpa [chartClockUnboundedBase, mem_union] using Or.inl hpbad)
      · exact Or.inl ⟨hpne, hpbd, hpbad⟩
    · exact Or.inr (by
        simpa [chartClockUnboundedBase, chartClockUnboundedSupParameters, mem_union] using
          Or.inr ⟨hpne, hpbd⟩)
  · have hqbad : Fin.init x ∈ chartClockStateBad P := ⟨hqne, hqbd⟩
    have hpbad : chartParameters x ∈ chartClockBadStateParameters P := by
      refine ⟨(Fin.init x) (Fin.last a), ?_⟩
      have hsnoc :
          Fin.snoc (chartParameters x) ((Fin.init x) (Fin.last a)) = Fin.init x := by
        rw [chartParameters_eq_init]
        exact Fin.snoc_init_self (Fin.init x)
      simpa [chartClockBadStateParameters, hsnoc] using hqbad
    exact Or.inr (by simpa [chartClockUnboundedBase, mem_union] using Or.inl hpbad)

#print axioms boundedFiberSupremum_definable
#print axioms chartClock_definable
#print axioms chartClockCeiling_definable
#print axioms chartClock_le_ceiling
#print axioms chartClock_approaches_ceiling
#print axioms chartClockCeiling_monomial_le
#print axioms monomial_vanish_on_unbounded_chart_clock
#print axioms chartClock_ratio_monomial_lt
#print axioms exists_chartClock_nonsmall_contact
#print axioms chartParameterPiece
#print axioms chartClock_good_or_unbounded

end Hilbert16.TerminalModels

import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.LeadingNormalization
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomialCalculus
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacketTuple
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacketTupleEvalMap
import Hilbert16.Blueprint.FlagCalculus.Symbols.PacketExponentialMonomial
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.NormalizationSupport
import Hilbert16.Blueprint.Matching.ReferenceCoverage
import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.Matching.ZeroNormalization
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalRecords.PrimitiveTransport
import Hilbert16.TerminalRecords.TerminalCommonFlagPackets
/-! # Terminal raw packet scalar normalization: elementary monomial identities

Finite joint arithmetic for the terminal scalar stage. The monomial
evaluated at exponent zero is one; monomials add over exponent addition.
These are pure facts about the current-scale evaluation, used to combine
the per-residual normalizations into the common scalar.
-/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

universe u

/-- Finite sums of analytic functions are analytic. -/
theorem analyticOnNhd_finset_sum {ι : Type} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Finset ι} {t : Set E} {f : ι → E → F}
    (hs : IsOpen t) (hf : ∀ i ∈ s, AnalyticOnNhd ℝ (f i) t) :
    AnalyticOnNhd ℝ (fun x => ∑ i ∈ s, f i x) t := by
  classical
  revert hf
  induction s using Finset.induction with
  | empty =>
    intro
    simpa using analyticOnNhd_const (v := (0 : F))
  | @insert a s has ih =>
    intro hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact AnalyticOnNhd.congr hs (AnalyticOnNhd.add h1 h2) (fun x _ => by
      rw [Finset.sum_insert has]
      exact Pi.add_apply _ _ _)

/-- The exponent-zero monomial is one at every point. -/
theorem monomial_zero {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (x : Space (n + k)) :
    P.monomial 0 x = 1 := by
  have h0 : exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
    rw [← exponentOfCoordinates_zero m, exponentCoordinates_ofCoordinates]
  simp [RealPacketField.monomial, h0]

/-- Exponent coordinates preserve addition. -/
theorem exponentCoordinates_add (m : ℕ) (x y : Retest.FlagExponent m) :
    exponentCoordinates m (x + y) =
      exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have h1 : ofLex (x + y) = ofLex x + ofLex y := ofLex_add _ _
    have hfst : (ofLex (x + y)).1 = (ofLex x).1 + (ofLex y).1 := by
      rw [h1]; rfl
    have hsnd : (ofLex (x + y)).2 = (ofLex x).2 + (ofLex y).2 := by
      rw [h1]; rfl
    simp only [exponentCoordinates, hfst, hsnd, ih]
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [Pi.add_apply]

/-- Monomials add over exponent addition. -/
theorem monomial_add {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b)
    (ν μ : Retest.FlagExponent m) (x : Space (n + k)) :
    P.monomial (ν + μ) x = P.monomial ν x * P.monomial μ x := by
  have hcoords : exponentCoordinates m (ν + μ) =
      exponentCoordinates m ν + exponentCoordinates m μ :=
    exponentCoordinates_add m ν μ
  simp only [RealPacketField.monomial, hcoords]
  rw [← Real.exp_add]
  congr 1
  have hsum : ∑ i, ((exponentCoordinates m ν + exponentCoordinates m μ) i *
        P.scale x i) =
      (∑ i, exponentCoordinates m ν i * P.scale x i) +
        (∑ i, exponentCoordinates m μ i * P.scale x i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.add_apply, add_mul]
  rw [hsum, neg_add]

/-- Monomials at opposite exponents multiply to one. -/
theorem monomial_inv {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b)
    (δ : Retest.FlagExponent m) (x : Space (n + k)) :
    P.monomial δ x * P.monomial (-δ) x = 1 := by
  rw [← monomial_add, add_neg_cancel, monomial_zero P x]

/-- Shifted normalization identity: dividing then multiplying by a monomial
recovers the original value. Used for nonzero residuals with the common
lower bound exponent. -/
theorem shifted_normalization_identity {Tag : Type} {m k n : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (δ : Retest.FlagExponent m) (x : Space (n + k)) :
    P.value x = P.monomial δ x * (P.value x * P.monomial (-δ) x) := by
  have hinv := monomial_inv P δ x
  calc P.value x = P.value x * 1 := by ring
    _ = P.value x * (P.monomial δ x * P.monomial (-δ) x) := by rw [hinv]
    _ = P.monomial δ x * (P.value x * P.monomial (-δ) x) := by ring

/-- Monomial tuple cores project to the base and monomial cores. -/
theorem monomialTuple_cores {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {γ : Space m} (M : MonomialPacket C γ) :
    (monomialPacketTuple C D V M).core 0 = C ∧
      (monomialPacketTuple C D V M).core 1 = M.core := by
  refine ⟨rfl, rfl⟩


/-- Every monomial value is nonzero. -/
theorem monomial_ne_zero {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b)
    (ν : Retest.FlagExponent m) (x : Space (n + k)) :
    P.monomial ν x ≠ 0 :=
  Real.exp_ne_zero _

/-- Current scales are analytic on the real domain. -/
theorem scale_analytic {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (i : Fin m) :
    AnalyticOnNhd ℝ (fun x => P.scale x i) P.core.realDomain := by
  have hcoord : AnalyticOnNhd ℝ (fun x => P.core.realScaleFunction x i)
      P.core.realDomain :=
    (analyticOnNhd_pi_iff.mp P.core.realScale_analytic) i
  exact AnalyticOnNhd.congr P.core.realDomain_open hcoord
    (fun x hx => (RealPacketField.scale_eq_realScale P hx i).symm)

/-- Exponential monomials are analytic on the real domain. -/
theorem monomial_analytic {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b)
    (ν : Retest.FlagExponent m) :
    AnalyticOnNhd ℝ (fun x => P.monomial ν x) P.core.realDomain := by
  have hsum : AnalyticOnNhd ℝ
      (fun x => ∑ i, exponentCoordinates m ν i * P.scale x i)
      P.core.realDomain := by
    apply analyticOnNhd_finset_sum P.core.realDomain_open
    intro i _
    have h := scale_analytic P i
    have h2 : AnalyticOnNhd ℝ ((exponentCoordinates m ν i) •
        (fun x => P.scale x i)) P.core.realDomain :=
      AnalyticOnNhd.const_smul h
    exact AnalyticOnNhd.congr P.core.realDomain_open h2 (fun x _ => by
      simp [Pi.smul_apply, smul_eq_mul])
  exact (hsum.neg).rexp

/-- Monomials as complex exponentials of the real exponent. -/
theorem monomial_complex {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b)
    (ν : Retest.FlagExponent m) (x : Space (n + k)) :
    ((P.monomial ν x : ℝ) : ℂ) =
      Complex.exp
        ((-(∑ i, exponentCoordinates m ν i * P.scale x i) : ℝ) : ℂ) := by
  rw [RealPacketField.monomial, Complex.ofReal_exp]

/-- A finite sum of real squares vanishes iff every term vanishes. -/
theorem sum_squares_eq_zero_iff {s : ℕ} (f : Fin s → ℝ) :
    ∑ j, f j ^ 2 = 0 ↔ ∀ j, f j = 0 := by
  constructor
  · intro h j
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ f i ^ 2 := fun i _ => sq_nonneg _
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h j (Finset.mem_univ j)
    simpa [sq_eq_zero_iff] using hzero
  · intro h
    simp [h]

private theorem representative_value_eq {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} {l l' : Tag} {x x' : ComplexSpace d}
    (hfunction : g = h) (hlift : l = l') (hpoint : x = x')
    (r : RepresentativeAt g l x) (s : RepresentativeAt h l' x') :
    r.value = s.value := by
  cases hpoint
  cases hlift
  cases hfunction
  exact g.overlap r.representative s.representative
    (r.same_lift.trans s.same_lift.symm) ⟨r.contains, s.contains⟩

/-- Restricted packet cores share real logarithm values via lift overlap. -/
def RestrictionLogarithmStatement : Prop :=
  ∀ {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {C D : PacketCore Tag F n b} (h : PacketRestriction C D)
    {x : Space (n + k)} (hxD : x ∈ D.realDomain) (i : Fin m),
    (D.realLogarithm x hxD i).value =
      (C.realLogarithm x (h.real_subset hxD) i).value

theorem restriction_realLogarithm_eq : RestrictionLogarithmStatement := by
  intro Tag m k n F b C D h x hxD i
  have hfirst : D.firstBand = C.firstBand := by
    apply Fin.ext
    rw [D.firstBand_zero, C.firstBand_zero]
  have hlog : D.logarithm true D.firstBand i =
      C.logarithm true C.firstBand i := by
    rw [hfirst, h.logarithm]
  have hlift : D.realLift x = C.realLift x := congrFun h.lift x
  exact representative_value_eq hlog hlift rfl
    (D.realLogarithm x hxD i)
    (C.realLogarithm x (h.real_subset hxD) i)

/-- Restricted packet cores share real background values via lift overlap. -/
def RestrictionBackgroundStatement : Prop :=
  ∀ {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {C D : PacketCore Tag F n b} (h : PacketRestriction C D)
    {x : Space (n + k)} (hxD : x ∈ D.realDomain) (i : Fin m),
    (D.realBackground x hxD i).value =
      (C.realBackground x (h.real_subset hxD) i).value

theorem restriction_realBackground_eq : RestrictionBackgroundStatement := by
  intro Tag m k n F b C D h x hxD i
  have hfirst : D.firstBand = C.firstBand := by
    apply Fin.ext
    rw [D.firstBand_zero, C.firstBand_zero]
  have hbackground : D.background true D.firstBand i =
      C.background true C.firstBand i := by
    rw [hfirst, h.background]
  have hlift : D.realLift x = C.realLift x := congrFun h.lift x
  exact representative_value_eq hbackground hlift rfl
    (D.realBackground x hxD i)
    (C.realBackground x (h.real_subset hxD) i)

/-- Formally zero raw packets normalize by the identity monomial. -/
theorem zero_case_normalization {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b)
    (hzero : P.core.tree.array.IsZero) :
    P.Positive ∧ ∀ x, P.value x = P.monomial 0 x * P.value x :=
  RealPacketField.zero_array_identity_normalization P hzero

/-- Finitely many residual arrays share one common lower exponent. -/
theorem common_lower_bound_all {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T) :
    ∃ δ : Retest.FlagExponent source.scaleCount, ∀ (j : Fin T.equationCount)
      (sign : Bool) (ν : Retest.FlagExponent source.scaleCount),
      ν < δ → ((source.raw j).core.tree.array sign).coeff ν = 0 := by
  classical
  by_cases heq : T.equationCount = 0
  · refine ⟨0, fun j sign ν _ => ?_⟩
    have hj := j.isLt
    omega
  · have hpos : 0 < T.equationCount := Nat.pos_of_ne_zero heq
    have hδ : ∀ j : Fin T.equationCount, ∃ δ,
        ∀ sign ν, ν < δ →
          ((source.raw j).core.tree.array sign).coeff ν = 0 := by
      intro j
      exact PairedArray.common_lower_bound _
    choose δ hδ using hδ
    let s := Finset.univ.image (fun j : Fin T.equationCount => δ j)
    have h0 : Fin T.equationCount := ⟨0, hpos⟩
    have hsne : s.Nonempty :=
      ⟨δ h0, Finset.mem_image_of_mem _ (Finset.mem_univ h0)⟩
    set δmin := s.min' hsne with hδmin
    refine ⟨δmin, fun j sign ν hν => ?_⟩
    have hjmem : δ j ∈ s :=
      Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hle : δmin ≤ δ j := Finset.min'_le s (δ j) hjmem
    exact hδ j sign ν (lt_of_lt_of_le hν hle)

/-- Common-shifted products with positive units stay positive, uniformly over
finitely many residuals and both signs. -/
theorem shifted_family_positive {m n : ℕ} {b : Space n} {s : ℕ}
    (A : Fin s → PairedArray m n b)
    (U : ∀ (j : Fin s) (sign : Bool),
      HahnSeries (Retest.FlagExponent m) (ComplexOrdinaryGerm b))
    (δ : Retest.FlagExponent m)
    (hlower : ∀ (j : Fin s) (sign : Bool)
      (ν : Retest.FlagExponent m),
      ν < δ → (A j sign).coeff ν = 0)
    (hpos : ∀ (j : Fin s) (sign : Bool)
      (ν : Retest.FlagExponent m),
      ν < 0 → (U j sign).coeff ν = 0) :
    ∀ (j : Fin s) (sign : Bool) (ν : Retest.FlagExponent m),
      ν < 0 →
        ((HahnSeries.single (-δ) 1 * (A j sign).toHahnSeries) *
          (U j sign)).coeff ν = 0 := by
  intro j sign ν hν
  exact shifted_series_positive _ _ δ
    (fun ν hν => hlower j sign ν hν) (fun ν hν => hpos j sign ν hν) ν hν

/-- Finite sums of pairwise squares of positive series stay positive. -/
theorem sum_squares_series_positive {m n : ℕ} {b : Space n} {s : ℕ}
    (A : Fin s → HahnSeries (Retest.FlagExponent m) (ComplexOrdinaryGerm b))
    (hpos : ∀ (j : Fin s) (ν : Retest.FlagExponent m),
      ν < 0 → (A j).coeff ν = 0) :
    ∀ (ν : Retest.FlagExponent m), ν < 0 →
      ((∑ j, (A j) * (A j))).coeff ν = 0 := by
  intro ν hν
  have hprod : ∀ (j : Fin s), ((A j) * (A j)).coeff ν = 0 := by
    intro j
    by_contra hcoeff
    have hsupport : ν ∈ ((A j) * (A j)).support := hcoeff
    obtain ⟨p, hp, q, hq, hpq⟩ := HahnSeries.support_mul_subset hsupport
    have hpzero : 0 ≤ p := le_of_not_gt (fun hlt => hp (hpos j p hlt))
    have hqzero : 0 ≤ q := le_of_not_gt (fun hlt => hq (hpos j q hlt))
    have hνzero : 0 ≤ ν := by
      rw [← hpq]
      exact add_nonneg hpzero hqzero
    exact (not_le_of_gt hν) hνzero
  rw [HahnSeries.coeff_sum]
  simp [hprod]

/-- Sum-of-squares residual polynomial on `s` inputs. -/
def sumSquaresPoly (s : ℕ) : PacketPolynomial s :=
  (Finset.univ.toList.map
    (fun j : Fin s => PacketPolynomial.mul (PacketPolynomial.input j)
      (PacketPolynomial.input j))).foldl PacketPolynomial.add
    (PacketPolynomial.constant 0)

/-- The sum-of-squares polynomial evaluates to the sum of squares. -/
theorem sumSquaresPoly_eval (s : ℕ) (x : ComplexSpace s) :
    (sumSquaresPoly s).eval x = ∑ j, (x j) ^ 2 := by
  unfold sumSquaresPoly
  have heval : ∀ (l : List (PacketPolynomial s)) (init : PacketPolynomial s),
      ((l.foldl PacketPolynomial.add init).eval x =
        init.eval x + (l.map (fun p => p.eval x)).sum) := by
    intros l init
    induction l generalizing init with
    | nil => simp [PacketPolynomial.eval]
    | cons p ps ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      simp only [PacketPolynomial.eval]
      ring
  rw [heval _ (PacketPolynomial.constant 0)]
  simp only [PacketPolynomial.eval, zero_add]
  have hmap : ((Finset.univ.toList.map
      (fun j : Fin s => PacketPolynomial.mul (PacketPolynomial.input j)
        (PacketPolynomial.input j))).map (fun p => p.eval x)) =
      Finset.univ.toList.map (fun j : Fin s => (x j) ^ 2) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    exact (pow_two _).symm
  rw [hmap]
  rw [← Multiset.sum_coe]
  rw [← Multiset.map_coe]
  rw [Finset.coe_toList]
  rfl

/-- The sum-of-squares polynomial series is the sum of pairwise products. -/
theorem sumSquaresPoly_series {m n : ℕ} {b : Space n}
    (s : ℕ) (A : Fin s → Retest.CoefficientArray m (ComplexOrdinaryGerm b)) :
    (sumSquaresPoly s).series A =
      ∑ j, ((A j).toHahnSeries * (A j).toHahnSeries) := by
  unfold sumSquaresPoly
  have hseries : ∀ (l : List (PacketPolynomial s)) (init : PacketPolynomial s),
      ((l.foldl PacketPolynomial.add init).series A =
        init.series A + (l.map (fun p => p.series A)).sum) := by
    intros l init
    induction l generalizing init with
    | nil => simp [PacketPolynomial.series]
    | cons p ps ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      simp only [PacketPolynomial.series]
      abel
  rw [hseries _ (PacketPolynomial.constant 0)]
  have h0 : (PacketPolynomial.constant (0 : ℂ)).series A = 0 := by
    have hzero : ComplexOrdinaryGerm.ofFun (fun _ => (0 : ℂ)) analyticAt_const
        = (0 : ComplexOrdinaryGerm b) := by
      rw [← ComplexOrdinaryGerm.ofFun_representative (0 : ComplexOrdinaryGerm b)]
      rw [ComplexOrdinaryGerm.ofFun_eq_iff]
      have hval : ((0 : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) = 0 :=
        ZeroMemClass.coe_zero _
      have hcoe : ((fun _ : Space n => (0 : ℂ)) : Germ (𝓝 b) ℂ) = 0 :=
        Germ.coe_zero
      have hrep := ComplexOrdinaryGerm.germ_representative
        (0 : ComplexOrdinaryGerm b)
      have h3 : ((fun _ : Space n => (0 : ℂ)) : Germ (𝓝 b) ℂ) =
          ((ComplexOrdinaryGerm.representative
            (0 : ComplexOrdinaryGerm b)) : Germ (𝓝 b) ℂ) := by
        rw [hcoe, hrep, hval]
      exact Germ.coe_eq.mp h3
    show HahnSeries.single 0
      (ComplexOrdinaryGerm.ofFun (fun _ => (0 : ℂ)) analyticAt_const) = 0
    rw [hzero, HahnSeries.single_eq_zero]
  rw [h0, zero_add]
  have hmap : ((Finset.univ.toList.map
      (fun j : Fin s => PacketPolynomial.mul (PacketPolynomial.input j)
        (PacketPolynomial.input j))).map (fun p => p.series A)) =
      Finset.univ.toList.map
        (fun j : Fin s => ((A j).toHahnSeries * (A j).toHahnSeries)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    rfl
  rw [hmap]
  rw [← Multiset.sum_coe]
  rw [← Multiset.map_coe]
  rw [Finset.coe_toList]
  rfl

/-- Normalized residuals and positive sum-of-squares scalar from jointly
compiled raw packets, retaining the source flag, rooms and recovery data.
This is the finite-arithmetic output (F4) consumed by the tail-shift
assembly into a common flag packet system. -/
structure ScalarNormalizationData {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T) where
  normalized : Fin T.equationCount →
    RealPacketField source.Tag source.signature source.ordinaryCount source.point
  exponent : Fin T.equationCount → Retest.FlagExponent source.scaleCount
  positive : ∀ j, (normalized j).Positive
  normalized_flag : ∀ j, FieldFlagIdentity (normalized j) source.coordinates
  raw_room : ∀ j, (normalized j).core.realDomain ⊆ (source.raw j).core.realDomain
  normalization : ∀ j x, x ∈ (normalized j).core.realDomain →
    (source.raw j).value x =
      (normalized j).monomial (exponent j) x * (normalized j).value x
  scalar : RealPacketField source.Tag source.signature source.ordinaryCount source.point
  scalar_flag : FieldFlagIdentity scalar source.coordinates
  scalar_positive : scalar.Positive
  scalar_room : ∀ j, scalar.core.realDomain ⊆ (normalized j).core.realDomain
  sum_squares : ∀ x ∈ scalar.core.realDomain,
    scalar.value x = ∑ j, (normalized j).value x ^ 2
  scalar_context_subset : scalar.core.realDomain ⊆ source.context.core.realDomain
  scalar_target : ∀ x ∈ scalar.core.realDomain, x ∈ source.selected → source.map x ∈ T.domain

/-- Tail-shift assembly from jointly compiled raw data and normalized scalar
into a common flag packet system, following the finite-regime flag
transport. Scalar anchors are obtained on a cofinal reference tail; call
inputs transport to the shifted chart; free recovery passes through
sum-of-squares and monomial zero equivalences. -/
theorem scalar_assembly {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (N : ScalarNormalizationData source) :
    Nonempty (CommonFlagPacketSystem T) := by
  classical
  open Set Filter in
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp N.scalar_flag.covered
  set sub : ℕ → ℕ := fun q => q + N₀ with hsub
  have hsubmono : StrictMono sub := by
    intro x y hxy
    show x + N₀ < y + N₀
    omega
  have hshiftT : Tendsto sub atTop atTop := hsubmono.tendsto_atTop
  obtain ⟨B, hBsat, hBscale, hBbg, hBlim⟩ :=
    Hilbert16.TerminalRecords.shiftedFlag_proof source.coordinates.flag
      source.coordinates.flag_saturated N₀
  set C' : RealFlagCoordinates source.signature source.ordinaryCount source.point :=
    ⟨source.coordinates.ordinaryDomain, source.coordinates.ordinary_open,
    source.coordinates.ordinary_contains, source.coordinates.freeDomain,
    source.coordinates.free_open, source.coordinates.scale,
    source.coordinates.scale_analytic,
    source.coordinates.background, source.coordinates.background_analytic,
    source.coordinates.backgroundBound,
    source.coordinates.backgroundBound_positive,
    source.coordinates.background_bounded, source.coordinates.positive,
    source.coordinates.free_identity, source.coordinates.dependency,
    (fun q => source.coordinates.reference (q + N₀)),
    (fun q => source.coordinates.reference_ordinary (q + N₀)),
    (fun q => source.coordinates.reference_free (q + N₀)),
    (source.coordinates.ordinary_limit.comp hshiftT),
    B, hBsat,
    (fun q => (hBscale q).trans (source.coordinates.reference_scale (q + N₀))),
    (fun q => (hBbg q).trans
      (source.coordinates.reference_background (q + N₀)))⟩ with hC'
  have hRef : ∀ q, C'.reference q = source.coordinates.reference (sub q) :=
    fun q => rfl
  have hCov : ∀ q, C'.reference q ∈ N.scalar.core.realDomain := by
    intro q
    show source.coordinates.reference (q + N₀) ∈ N.scalar.core.realDomain
    exact hN₀ _ (by omega)
  have hOrd : C'.ordinaryDomain = source.coordinates.ordinaryDomain := rfl
  have hFree : C'.freeDomain = source.coordinates.freeDomain := rfl
  have hScale : C'.scale = source.coordinates.scale := rfl
  have hBg : C'.background = source.coordinates.background := rfl
  have hDom : C'.domain = source.coordinates.domain := by
    simp only [RealFlagCoordinates.domain, hOrd, hFree]
  have hrawDom : ∀ j, (source.raw j).core.realDomain ⊆ C'.domain := by
    intro j
    rw [hDom]
    exact (source.raw_flag j).domain
  have hrawCov : ∀ (j : Fin T.equationCount),
      ∀ᶠ q in atTop, C'.reference q ∈ (source.raw j).core.realDomain := by
    intro j
    exact Filter.Eventually.of_forall
      (fun q => N.raw_room j (N.scalar_room j (hCov q)))
  have hnormCov : ∀ (j : Fin T.equationCount),
      ∀ᶠ q in atTop, C'.reference q ∈ (N.normalized j).core.realDomain := by
    intro j
    exact Filter.Eventually.of_forall (fun q => N.scalar_room j (hCov q))
  have hscDom : N.scalar.core.realDomain ⊆ C'.domain := by
    rw [hDom]
    exact N.scalar_flag.domain
  have hscCov : ∀ᶠ q in atTop, C'.reference q ∈ N.scalar.core.realDomain :=
    Filter.Eventually.of_forall hCov
  have hinput : ∀ j, Nonempty (TerminalCallFlagInput (T.call j) C' source.map) := by
    intro j
    cases hj : source.input j with
    | ordinary arguments analytic identity room room_open admitted extension
        extension_analytic extension_identity =>
      refine ⟨.ordinary arguments (by simpa [hOrd] using analytic) ?_ room
        room_open ?_ extension extension_analytic extension_identity⟩
      · intro x hx
        exact identity x (by simpa [hDom] using hx)
      · intro t ht
        exact admitted t (by simpa [hOrd] using ht)
    | primitive A identity =>
      obtain ⟨A', hArgs⟩ :=
        Hilbert16.TerminalRecords.primitiveMapTransport_proof
          (T.call j).primitive.model source.coordinates C' sub N₀ hsub
          hOrd hScale hRef hDom hshiftT A
      refine ⟨.primitive A' ?_⟩
      intro x hx
      rw [hArgs]
      exact identity x (by simpa [hDom] using hx)
  have input' : ∀ j, TerminalCallFlagInput (T.call j) C' source.map :=
    fun j => Classical.choice (hinput j)
  have hAdmC : ∀ q, C'.reference q ∈ N.scalar.core.realDomain := hCov
  have hFlagScale : ∀ (q : ℕ) (i : Fin source.scaleCount),
      C'.flag.scale q i =
        Real.exp
          (N.scalar.core.realLogarithm (C'.reference q) (hAdmC q) i).value.re := by
    intro q i
    have h1 := C'.reference_scale q
    have h2 := N.scalar_flag.scales (C'.reference q) (hAdmC q)
    have h3 : N.scalar.scale (C'.reference q) i =
        Real.exp
          (N.scalar.core.realLogarithm (C'.reference q) (hAdmC q) i).value.re := by
      simp only [RealPacketField.scale, dif_pos (hAdmC q)]
    have h2' : N.scalar.scale (C'.reference q) = C'.scale (C'.reference q) := by
      rw [hScale]
      exact h2
    rw [h1, ← congrFun h2' i, h3]
  have hFlagBg : ∀ (q : ℕ) (i : Fin source.scaleCount),
      C'.flag.background q i =
        (N.scalar.core.realBackground (C'.reference q) (hAdmC q) i).value.re := by
    intro q i
    have h1 := C'.reference_background q
    have h2 := N.scalar_flag.backgrounds (C'.reference q) (hAdmC q) i
    have h3 : ((C'.background
        (fun k => C'.reference q (Fin.castAdd source.freeCount k)) i : ℂ)).re =
        C'.background (fun k => C'.reference q (Fin.castAdd source.freeCount k)) i := by
      simp
    rw [h1]
    have h4 := congrArg Complex.re h2
    rw [hBg] at h4
    simpa [h3] using h4.symm
  let anchors : PacketRegimeWitness N.scalar.core :=
    ⟨C'.reference, hAdmC, C'.ordinary_limit, C'.flag, C'.flag_saturated,
      hFlagScale, hFlagBg⟩
  have hmapCont : ContinuousOn source.map C'.domain := by
    simpa [hDom] using source.map_continuous
  have hsubMono : StrictMono (source.subsequence ∘ sub) :=
    source.strictMono.comp hsubmono
  have hhit : ∀ q, source.map (anchors.point q) =
      Fin.append (sequence (T.subsequence ((source.subsequence ∘ sub) q)))
        (T.graph.branch
          (sequence (T.subsequence ((source.subsequence ∘ sub) q)))) := by
    intro q
    show source.map (C'.reference q) = _
    rw [hRef q]
    exact source.hit (sub q)
  refine ⟨source.scaleCount, source.freeCount, source.ordinaryCount,
    source.signature, source.point, C', source.Tag, source.raw, ?_,
    source.map, hmapCont, input', source.selected, source.selected_open,
    (fun q => by rw [hRef q]; exact source.reference_selected (sub q)), ?_,
    N.normalized, N.exponent, N.positive, ?_, ?_, ?_, N.scalar, ?_,
    N.scalar_positive, ?_, ?_, N.scalar_target, anchors, (fun q => rfl), _,
    hsubMono, hhit, source.retainedFree, (fun q => source.recover (sub q)), ?_⟩
  · intro j
    refine ⟨hrawDom j, ?_, ?_, hrawCov j⟩
    · intro x hx
      have h := (source.raw_flag j).scales x hx
      rw [hScale]
      simpa using h
    · intro x hx i
      have h := (source.raw_flag j).backgrounds x hx i
      rw [hBg]
      simpa using h
  · intro j x hx hs
    exact source.raw_identity j x hx hs
  · intro j
    refine ⟨?_, ?_, ?_, hnormCov j⟩
    · rw [hDom]
      exact (N.normalized_flag j).domain
    · intro x hx
      have h := (N.normalized_flag j).scales x hx
      rw [hScale]
      simpa using h
    · intro x hx i
      have h := (N.normalized_flag j).backgrounds x hx i
      rw [hBg]
      simpa using h
  · intro j
    exact N.raw_room j
  · intro j x hx
    exact N.normalization j x hx
  · refine ⟨hscDom, ?_, ?_, hscCov⟩
    · intro x hx
      have h := N.scalar_flag.scales x hx
      rw [hScale]
      simpa using h
    · intro x hx i
      have h := N.scalar_flag.backgrounds x hx i
      rw [hBg]
      simpa using h
  · intro j
    exact N.scalar_room j
  · intro x hx
    exact N.sum_squares x hx
  · intro q
    have hsrc := source.free_recovery (sub q)
    rw [← hRef q] at hsrc
    refine hsrc.mono fun x hsrc hx hs hx0 => ?_
    have hxN : ∀ j, x ∈ (N.normalized j).core.realDomain :=
      fun j => N.scalar_room j hx
    have hsum : ∑ j, (N.normalized j).value x ^ 2 = 0 := by
      rw [← N.sum_squares x hx, hx0]
    have hnorm_zero : ∀ j, (N.normalized j).value x = 0 :=
      (sum_squares_eq_zero_iff _).mp hsum
    have hxRawDom : ∀ j, x ∈ (source.raw j).core.realDomain :=
      fun j => N.raw_room j (hxN j)
    have hraw_zero : ∀ j, (source.raw j).value x = 0 := by
      intro j
      rw [N.normalization j x (hxN j), hnorm_zero j, mul_zero]
    have hxCtx : x ∈ source.context.core.realDomain :=
      N.scalar_context_subset hx
    exact hsrc hxCtx hs (fun j => ⟨hxRawDom j, hraw_zero j⟩)

/-- Raw packets as a tuple on the shared context core. -/
def rawTuple {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T) :
    PacketTuple source.context.core T.equationCount where
  core := fun j => (source.raw j).core
  data := fun j => (source.raw j).data
  path_supply := fun j => (source.raw j).path_supply
  backgroundAtlas := source.backgroundAtlas
  background := source.background
  logarithm := source.logarithm
  lift := source.lift
  free_domain := source.free_domain

/-- Scalar sum-of-squares value is analytic on the product domain. -/
theorem scalar_value_analytic {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (Q : PolynomialPacket (rawTuple source) (sumSquaresPoly T.equationCount)) :
    AnalyticOnNhd ℝ
      (fun x => ∑ j, (source.raw j).value x ^ 2) Q.core.realDomain := by
  apply analyticOnNhd_finset_sum Q.core.realDomain_open
  intro j _
  have hsub : Q.core.realDomain ⊆ (source.raw j).core.realDomain := by
    have h := Q.actual.input_room j
    simpa [rawTuple] using h
  have hraw : AnalyticOnNhd ℝ (fun x => (source.raw j).value x)
      Q.core.realDomain :=
    (source.raw j).analytic.mono hsub
  have hsq : AnalyticOnNhd ℝ ((fun x => (source.raw j).value x) *
      (fun x => (source.raw j).value x)) Q.core.realDomain :=
    hraw.mul hraw
  exact AnalyticOnNhd.congr Q.core.realDomain_open hsq (fun x _ => by
    simp [pow_two, Pi.mul_apply])

/-- Scalar central values are the complex sum of squares of raw values. -/
theorem scalar_central_eq {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (Q : PolynomialPacket (rawTuple source) (sumSquaresPoly T.equationCount))
    {x : Space (source.ordinaryCount + source.freeCount)}
    (hx : x ∈ Q.core.realDomain) :
    (Q.core.realCentral x hx).value =
      ((∑ j, (source.raw j).value x ^ 2 : ℝ) : ℂ) := by
  have hreal := Q.actual.real_identity x hx
  have hraw : ∀ (j : Fin T.equationCount),
      (((rawTuple source).core j).realCentral x
        (Q.actual.input_room j hx)).value =
        ((source.raw j).value x : ℂ) := by
    intro j
    have hmem : x ∈ (source.raw j).core.realDomain :=
      Q.actual.input_room j hx
    have h := (source.raw j).actual x hmem
    simpa [rawTuple] using h
  have heval := sumSquaresPoly_eval T.equationCount
    (fun j => (((rawTuple source).core j).realCentral x
      (Q.actual.input_room j hx)).value)
  rw [hreal, heval]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hraw j]

/-- Scalar product domain lies in the flag domain. -/
theorem scalar_domain_subset {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (Q : PolynomialPacket (rawTuple source) (sumSquaresPoly T.equationCount)) :
    Q.core.realDomain ⊆ source.coordinates.domain := by
  have hsub : Q.core.realDomain ⊆ source.context.core.realDomain :=
    Q.actual.restriction.real_subset
  exact hsub.trans source.context_flag.domain

/-- Scalar map lands in the terminal domain via context retention. -/
theorem scalar_target_all_zero {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (Q : PolynomialPacket (rawTuple source) (sumSquaresPoly T.equationCount))
    {x : Space (source.ordinaryCount + source.freeCount)}
    (hx : x ∈ Q.core.realDomain) (hs : x ∈ source.selected) : source.map x ∈ T.domain :=
  source.target_room x (Q.actual.restriction.real_subset hx) hs

/-- Scalar scales agree with the flag scales on the product domain. -/
theorem scalar_scale_eq_Q {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (Q : PolynomialPacket (rawTuple source) (sumSquaresPoly T.equationCount))
    {x : Space (source.ordinaryCount + source.freeCount)}
    (hx : x ∈ Q.core.realDomain) (i : Fin source.scaleCount) :
    Real.exp ((Q.core.realLogarithm x hx i).value.re) =
      source.coordinates.scale x i := by
  have hxC := Q.actual.restriction.real_subset hx
  have hlog := restriction_realLogarithm_eq Q.actual.restriction hx i
  have hctx := source.context_flag.scales x hxC
  have hscale : source.context.scale x i = source.coordinates.scale x i :=
    congrFun hctx i
  have hctxscale : source.context.scale x i =
      Real.exp ((source.context.core.realLogarithm x hxC i).value.re) := by
    simp only [RealPacketField.scale, dif_pos hxC]
  rw [hctxscale] at hscale
  rw [hlog]
  exact hscale

/-- Scalar backgrounds agree with the flag backgrounds on the product domain. -/
theorem scalar_background_eq_Q {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (Q : PolynomialPacket (rawTuple source) (sumSquaresPoly T.equationCount))
    {x : Space (source.ordinaryCount + source.freeCount)}
    (hx : x ∈ Q.core.realDomain) (i : Fin source.scaleCount) :
    (Q.core.realBackground x hx i).value =
      (source.coordinates.background
        (fun j => x (Fin.castAdd source.freeCount j)) i : ℂ) := by
  have hxC := Q.actual.restriction.real_subset hx
  have hbg := restriction_realBackground_eq Q.actual.restriction hx i
  have hctx := source.context_flag.backgrounds x hxC i
  rw [hbg]
  exact hctx

/-- Every packet request type is nonempty (empty collections, unit bounds,
zero backstep, ball rooms). Needed to feed cofinal reference coverage for
constructed scalar domains. -/
def PacketRequestNonemptyStatement : Prop :=
  ∀ (m n k : ℕ) (b : Space n), Nonempty (PacketRequest m n k b)

/-- Ball rooms witness packet request nonemptiness at every germ. -/
theorem packet_request_exists : PacketRequestNonemptyStatement := by
  intro m n k b
  let c : ComplexSpace n := fun j => (b j : ℂ)
  refine ⟨{
    labels := ∅
    retainedJoins := ∅
    domainUses := []
    minimumSideWeight := 1
    minimumSideWeight_positive := by norm_num
    maximumJoinEpsilon := fun _ => 1
    maximumJoinEpsilon_positive := by intro j; norm_num
    derivatives := ∅
    derivatives_sublist := Hilbert16.Blueprint.SublistClosed.empty
    transitions := []
    normalizations := ∅
    jetOrder := 0
    taylorOrder := 0
    backstep := 1
    backstep_positive := one_pos
    angularBufferPowers := []
    safeIntervalLength := 1
    safeIntervalLength_positive := by norm_num
    collarWindowConstant := 1
    collarWindowConstant_positive := by norm_num
    ordinary := {
      smaller := Metric.ball c (1 / 3 : ℝ)
      larger := Metric.ball c (4 / 3 : ℝ)
      smaller_open := Metric.isOpen_ball
      larger_open := Metric.isOpen_ball
      smaller_convex := convex_ball c (1 / 3 : ℝ)
      larger_convex := convex_ball c (4 / 3 : ℝ)
      contains_germ := by exact Metric.mem_ball_self (by norm_num)
      compact_closure := by
        apply (isCompact_closedBall c (1 / 3 : ℝ)).of_isClosed_subset
          isClosed_closure
        exact Metric.closure_ball_subset_closedBall
      larger_compact_closure := by
        apply (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        exact Metric.closure_ball_subset_closedBall
      closure_inside := by
        exact Metric.closure_ball_subset_closedBall.trans
          (Metric.closedBall_subset_ball (by norm_num))
      slack := 1
      slack_positive := by norm_num
      slack_ball := by
        intro x hx y hy
        rw [Metric.mem_ball]
        have hxClosed : x ∈ Metric.closedBall c (1 / 3 : ℝ) :=
          Metric.closure_ball_subset_closedBall hx
        have hx' : dist c x ≤ (1 / 3 : ℝ) := by
          rw [dist_comm]
          exact Metric.mem_closedBall.mp hxClosed
        have hy' : dist x y < 1 := by
          have h : dist y x < (1 : ℝ) := Metric.mem_ball.mp hy
          simpa [dist_comm] using h
        have hxSym : dist x c ≤ (1 / 3 : ℝ) := by
          simpa only [dist_comm] using hx'
        have hySym : dist y x < (1 : ℝ) := by
          simpa only [dist_comm] using hy'
        have hsum : dist y x + dist x c < 1 + (1 / 3 : ℝ) := by
          linarith
        calc
          dist y c ≤ dist y x + dist x c := dist_triangle y x c
          _ < 1 + (1 / 3 : ℝ) := hsum
          _ = (4 / 3 : ℝ) := by norm_num
    }
  }⟩

/-- Scalar product domain eventually contains the flag reference. -/
theorem scalar_covered_all_zero {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (Q : PolynomialPacket (rawTuple source) (sumSquaresPoly T.equationCount))
    (R : PacketRequest source.scaleCount source.ordinaryCount
      source.freeCount source.point) :
    ∀ᶠ q in atTop, source.coordinates.reference q ∈ Q.core.realDomain := by
  have hcov := PacketRestriction.reference_covered source.context_flag
    Q.actual.restriction R
  simpa using hcov

/-- Scalar product domain lies in each raw domain (all-zero inputs). -/
theorem scalar_room_all_zero {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (Q : PolynomialPacket (rawTuple source) (sumSquaresPoly T.equationCount))
    (j : Fin T.equationCount) :
    Q.core.realDomain ⊆ (source.raw j).core.realDomain := by
  have h := Q.actual.input_room j
  simpa [rawTuple] using h

/-- Shifted product values are analytic on the product domain. -/
theorem shifted_value_analytic {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (M : MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : PolynomialPacket
      (monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M)
      (PacketPolynomial.mul (PacketPolynomial.input 0)
        (PacketPolynomial.input 1))) :
    AnalyticOnNhd ℝ
      (fun x => (source.raw j).value x *
        (source.raw j).monomial (-δ) x) P.core.realDomain := by
  have hsub : P.core.realDomain ⊆ (source.raw j).core.realDomain :=
    P.actual.restriction.real_subset
  have hraw : AnalyticOnNhd ℝ (fun x => (source.raw j).value x)
      P.core.realDomain :=
    (source.raw j).analytic.mono hsub
  have hmon : AnalyticOnNhd ℝ
      (fun x => (source.raw j).monomial (-δ) x) P.core.realDomain := by
    have h := monomial_analytic (source.raw j) (-δ)
    exact h.mono hsub
  exact hraw.mul hmon

/-- Shifted central values are the complex product of raw and monomial values. -/
theorem shifted_central_eq {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (M : MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : PolynomialPacket
      (monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M)
      (PacketPolynomial.mul (PacketPolynomial.input 0)
        (PacketPolynomial.input 1)))
    {x : Space (source.ordinaryCount + source.freeCount)}
    (hx : x ∈ P.core.realDomain) :
    (P.core.realCentral x hx).value =
      (((source.raw j).value x * (source.raw j).monomial (-δ) x : ℝ) : ℂ) := by
  classical
  have hreal' : (P.core.realCentral x hx).value =
      (((monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M).core 0).realCentral x
          (P.actual.input_room 0 hx)).value *
        (((monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M).core 1).realCentral x
          (P.actual.input_room 1 hx)).value := by
    exact P.actual.real_identity x hx
  have hraw : (((monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M).core 0).realCentral x
          (P.actual.input_room 0 hx)).value =
      ((source.raw j).value x : ℂ) := by
    exact (source.raw j).actual x (P.actual.input_room 0 hx)
  have hM : (((monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M).core 1).realCentral x
          (P.actual.input_room 1 hx)).value =
      Complex.exp (-∑ i, ((exponentCoordinates source.scaleCount (-δ) i : ℝ) : ℂ) *
        ((source.raw j).core.realScaleFunction x i : ℝ) : ℂ) := by
    have hmemM : x ∈ M.core.realDomain := P.actual.input_room 1 hx
    have hMid := M.real_identity x hmemM
    have hM0 : (((monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M).core 1).realCentral x
          (P.actual.input_room 1 hx)).value =
        (M.core.realCentral x hmemM).value := rfl
    rw [hM0, hMid]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hxC : x ∈ (source.raw j).core.realDomain :=
      M.actual.restriction.real_subset hmemM
    have him : ((source.raw j).core.realLogarithm x hxC i).value.im = 0 :=
      (source.raw j).core.real_logarithm_values x hxC i
    have hscale : (source.raw j).core.realScaleFunction x i =
        Real.exp ((source.raw j).core.realLogarithm x hxC i).value.re :=
      ((source.raw j).core.realScale_identity x hxC i)
    have hexp : Complex.exp ((source.raw j).core.realLogarithm x hxC i).value =
        (((source.raw j).core.realScaleFunction x i : ℝ) : ℂ) := by
      rw [hscale, Complex.ofReal_exp]
      congr 1
      apply Complex.ext <;> simp [him]
    rw [hexp]
  have hmono : (((source.raw j).monomial (-δ) x : ℝ) : ℂ) =
      Complex.exp (-∑ i, ((exponentCoordinates source.scaleCount (-δ) i : ℝ) : ℂ) *
        ((source.raw j).core.realScaleFunction x i : ℝ) : ℂ) := by
    have hmc := monomial_complex (source.raw j) (-δ) x
    have hsub : x ∈ (source.raw j).core.realDomain :=
      P.actual.restriction.real_subset hx
    have hscale_eq : ∀ i, (source.raw j).scale x i =
        (source.raw j).core.realScaleFunction x i := fun i =>
      RealPacketField.scale_eq_realScale _ hsub i
    simp only [hscale_eq] at hmc
    -- hmc : ((monomial):ℂ) = Complex.exp((-(∑ coords*realScale):ℝ):ℂ)
    -- rewrite RHS as complex sum
    have hpush : ((-(∑ i, exponentCoordinates source.scaleCount (-δ) i *
        (source.raw j).core.realScaleFunction x i) : ℝ) : ℂ) =
        (-∑ i, ((exponentCoordinates source.scaleCount (-δ) i : ℝ) : ℂ) *
          (((source.raw j).core.realScaleFunction x i : ℝ) : ℂ) : ℂ) := by
      push_cast
      ring
    rw [hpush] at hmc
    exact hmc
  rw [hreal', hraw, hM, ← hmono, Complex.ofReal_mul]

/-- Shifted product cores are formally positive from a common lower bound. -/
theorem shifted_positive {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (hlower : ∀ (sign : Bool) (ν : Retest.FlagExponent source.scaleCount),
      ν < δ → ((source.raw j).core.tree.array sign).coeff ν = 0)
    (M : MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : PolynomialPacket
      (monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M)
      (PacketPolynomial.mul (PacketPolynomial.input 0)
        (PacketPolynomial.input 1))) :
    (P.core.tree.array.IsPositive) := by
  classical
  intro sign ν hν
  have hform := P.formal sign
  have hMform := M.formal sign
  have hround : exponentOfCoordinates source.scaleCount
      (exponentCoordinates source.scaleCount (-δ)) = -δ :=
    exponentOfCoordinates_coordinates source.scaleCount (-δ)
  rw [hround] at hMform
  -- polynomial series for the product is the product of the two input series
  have hprod : (PacketPolynomial.mul (PacketPolynomial.input 0)
      (PacketPolynomial.input 1)).series
      (fun i => ((monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M).core i).tree.array sign) =
      ((source.raw j).core.tree.array sign).toHahnSeries *
        ((M.core.tree.array sign).toHahnSeries) := rfl
  -- combine to shifted form
  have hcomb : (P.core.tree.array sign).toHahnSeries =
      ((HahnSeries.single (-δ) 1 *
        ((source.raw j).core.tree.array sign).toHahnSeries) *
        ((M.formalUnit sign).toHahnSeries)) := by
    rw [hform, hprod, hMform]
    ring
  have hcoeff := shifted_series_positive
    (((source.raw j).core.tree.array sign).toHahnSeries)
    (((M.formalUnit sign).toHahnSeries)) δ
    (fun μ hμ => hlower sign μ hμ)
    (fun μ hμ => M.unit_positive sign μ hμ) ν hν
  have htohahn : ((P.core.tree.array sign).toHahnSeries).coeff ν = 0 := by
    rw [hcomb]
    exact hcoeff
  exact htohahn

/-- Shifted product field from raw and inverse monomial values. -/
def shiftedField {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (M : MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : PolynomialPacket
      (monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M)
      (PacketPolynomial.mul (PacketPolynomial.input 0)
        (PacketPolynomial.input 1))) :
    RealPacketField source.Tag source.signature source.ordinaryCount source.point where
  core := P.core
  data := P.data
  path_supply := P.path_supply
  value := fun x => (source.raw j).value x * (source.raw j).monomial (-δ) x
  analytic := shifted_value_analytic source j δ M P
  actual := fun x hx => shifted_central_eq source j δ M P hx

/-- Shifted product domain lies in the flag domain. -/
theorem shifted_domain_subset {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (M : MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : PolynomialPacket
      (monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M)
      (PacketPolynomial.mul (PacketPolynomial.input 0)
        (PacketPolynomial.input 1))) :
    (shiftedField source j δ M P).core.realDomain ⊆ source.coordinates.domain := by
  have hsub : P.core.realDomain ⊆ (source.raw j).core.realDomain :=
    P.actual.restriction.real_subset
  have hraw := (source.raw_flag j).domain
  have h : P.core.realDomain ⊆ source.coordinates.domain := hsub.trans hraw
  simpa [shiftedField] using h

/-- Shifted scales agree with the flag scales. -/
theorem shifted_scale_eq {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (M : MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : PolynomialPacket
      (monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M)
      (PacketPolynomial.mul (PacketPolynomial.input 0)
        (PacketPolynomial.input 1)))
    {x : Space (source.ordinaryCount + source.freeCount)}
    (hx : x ∈ (shiftedField source j δ M P).core.realDomain)
    (i : Fin source.scaleCount) :
    Real.exp (((shiftedField source j δ M P).core.realLogarithm x hx i).value.re) =
      source.coordinates.scale x i := by
  have hxP : x ∈ P.core.realDomain := by simpa [shiftedField] using hx
  have hxR : x ∈ (source.raw j).core.realDomain :=
    P.actual.restriction.real_subset hxP
  have hlog := restriction_realLogarithm_eq P.actual.restriction hxP i
  have hctx := (source.raw_flag j).scales x hxR
  have hraw_scale : (source.raw j).scale x i = source.coordinates.scale x i :=
    congrFun hctx i
  have hraw_eq : (source.raw j).scale x i =
      Real.exp (((source.raw j).core.realLogarithm x hxR i).value.re) := by
    simp only [RealPacketField.scale, dif_pos hxR]
  have hshift_def : (((shiftedField source j δ M P).core.realLogarithm x hx i).value.re) =
      (((P.core.realLogarithm x hxP i).value.re)) := rfl
  have hP_raw : Real.exp (((P.core.realLogarithm x hxP i).value.re)) =
      Real.exp (((source.raw j).core.realLogarithm x hxR i).value.re) := by
    have hre : ((P.core.realLogarithm x hxP i).value.re) =
        (((source.raw j).core.realLogarithm x hxR i).value.re) :=
      congrArg Complex.re hlog
    rw [hre]
  rw [hshift_def, hP_raw, ← hraw_eq]
  exact hraw_scale

/-- Shifted backgrounds agree with the flag backgrounds. -/
theorem shifted_background_eq {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (M : MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : PolynomialPacket
      (monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M)
      (PacketPolynomial.mul (PacketPolynomial.input 0)
        (PacketPolynomial.input 1)))
    {x : Space (source.ordinaryCount + source.freeCount)}
    (hx : x ∈ (shiftedField source j δ M P).core.realDomain)
    (i : Fin source.scaleCount) :
    ((shiftedField source j δ M P).core.realBackground x hx i).value =
      (source.coordinates.background
        (fun j => x (Fin.castAdd source.freeCount j)) i : ℂ) := by
  have hxP : x ∈ P.core.realDomain := by simpa [shiftedField] using hx
  have hxR : x ∈ (source.raw j).core.realDomain :=
    P.actual.restriction.real_subset hxP
  have hbg := restriction_realBackground_eq P.actual.restriction hxP i
  have hshift_def : (((shiftedField source j δ M P).core.realBackground x hx i).value) =
      (((P.core.realBackground x hxP i).value)) := rfl
  have hctx := (source.raw_flag j).backgrounds x hxR i
  rw [hshift_def, hbg]
  exact hctx

/-- Shifted product domain eventually contains the flag reference. -/
theorem shifted_covered_all {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (M : MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : PolynomialPacket
      (monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M)
      (PacketPolynomial.mul (PacketPolynomial.input 0)
        (PacketPolynomial.input 1)))
    (R : PacketRequest source.scaleCount source.ordinaryCount
      source.freeCount source.point) :
    ∀ᶠ q in atTop, source.coordinates.reference q ∈
      (shiftedField source j δ M P).core.realDomain := by
  have hcov := PacketRestriction.reference_covered (source.raw_flag j)
    P.actual.restriction R
  simpa [shiftedField] using hcov

/-- Shifted fields share the source flag via clean overlap and cofinal tails. -/
theorem shifted_flag_all {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (M : MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : PolynomialPacket
      (monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M)
      (PacketPolynomial.mul (PacketPolynomial.input 0)
        (PacketPolynomial.input 1))) :
    FieldFlagIdentity (shiftedField source j δ M P) source.coordinates := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact shifted_domain_subset source j δ M P
  · intro x hx
    funext i
    have hsc := shifted_scale_eq source j δ M P hx i
    simp only [RealPacketField.scale, dif_pos hx]
    exact hsc
  · intro x hx i
    exact shifted_background_eq source j δ M P hx i
  · obtain ⟨R⟩ := packet_request_exists source.scaleCount
      source.ordinaryCount source.freeCount source.point
    exact shifted_covered_all source j δ M P R

/-- Shifted product domain lies in the raw domain. -/
theorem shifted_room_all {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (M : MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : PolynomialPacket
      (monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M)
      (PacketPolynomial.mul (PacketPolynomial.input 0)
        (PacketPolynomial.input 1))) :
    (shiftedField source j δ M P).core.realDomain ⊆
      (source.raw j).core.realDomain := by
  have h : P.core.realDomain ⊆ (source.raw j).core.realDomain :=
    P.actual.restriction.real_subset
  simpa [shiftedField] using h

/-- Shifted monomials agree with raw monomials on the shifted domain. -/
theorem shifted_monomial_agree {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (M : MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : PolynomialPacket
      (monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M)
      (PacketPolynomial.mul (PacketPolynomial.input 0)
        (PacketPolynomial.input 1)))
    (ν : Retest.FlagExponent source.scaleCount)
    {x : Space (source.ordinaryCount + source.freeCount)}
    (hx : x ∈ (shiftedField source j δ M P).core.realDomain) :
    (source.raw j).monomial ν x = (shiftedField source j δ M P).monomial ν x := by
  have hxP : x ∈ P.core.realDomain := by simpa [shiftedField] using hx
  have hxR : x ∈ (source.raw j).core.realDomain :=
    P.actual.restriction.real_subset hxP
  have hscale_raw : ∀ i, (source.raw j).scale x i =
      (shiftedField source j δ M P).scale x i := by
    intro i
    have hraw : (source.raw j).scale x i = source.coordinates.scale x i := by
      have h := (source.raw_flag j).scales x hxR
      exact congrFun h i
    have hshift : (shiftedField source j δ M P).scale x i =
        source.coordinates.scale x i := by
      have h := (shifted_flag_all source j δ M P).scales x hx
      exact congrFun h i
    rw [hraw, hshift]
  simp only [RealPacketField.monomial]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hscale_raw i]

/-- Shifted fields factor raw values by the common monomial. -/
theorem shifted_normalization_eq {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (M : MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : PolynomialPacket
      (monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M)
      (PacketPolynomial.mul (PacketPolynomial.input 0)
        (PacketPolynomial.input 1)))
    {x : Space (source.ordinaryCount + source.freeCount)}
    (hx : x ∈ (shiftedField source j δ M P).core.realDomain) :
    (source.raw j).value x =
      (shiftedField source j δ M P).monomial δ x *
        (shiftedField source j δ M P).value x := by
  have hident := shifted_normalization_identity (source.raw j) δ x
  have hval : (source.raw j).value x * (source.raw j).monomial (-δ) x =
      (shiftedField source j δ M P).value x := rfl
  have hmono : (source.raw j).monomial δ x =
      (shiftedField source j δ M P).monomial δ x :=
    shifted_monomial_agree source j δ M P δ hx
  rw [hmono, hval] at hident
  exact hident

/-- Same-flag cores share real logarithm values via lift overlap. -/
theorem sameFlag_log_eq {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {P Q : RealPacketField Tag F n b} (h : SamePacketFlag P Q)
    {x : Space (n + k)} (hxQ : x ∈ Q.core.realDomain) (i : Fin m) :
    (Q.core.realLogarithm x hxQ i).value =
      (P.core.realLogarithm x (h.domain_subset hxQ) i).value := by
  have hfirst : Q.core.firstBand = P.core.firstBand := by
    apply Fin.ext
    rw [Q.core.firstBand_zero, P.core.firstBand_zero]
  have hlog : Q.core.logarithm true Q.core.firstBand i =
      P.core.logarithm true P.core.firstBand i := by
    rw [hfirst, h.logarithm]
  have hlift : Q.core.realLift x = P.core.realLift x := h.lift x hxQ
  exact representative_value_eq hlog hlift rfl
    (Q.core.realLogarithm x hxQ i)
    (P.core.realLogarithm x (h.domain_subset hxQ) i)

/-- Same-flag cores share real background values via lift overlap. -/
theorem sameFlag_bg_eq {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {P Q : RealPacketField Tag F n b} (h : SamePacketFlag P Q)
    {x : Space (n + k)} (hxQ : x ∈ Q.core.realDomain) (i : Fin m) :
    (Q.core.realBackground x hxQ i).value =
      (P.core.realBackground x (h.domain_subset hxQ) i).value := by
  have hfirst : Q.core.firstBand = P.core.firstBand := by
    apply Fin.ext
    rw [Q.core.firstBand_zero, P.core.firstBand_zero]
  have hbg : Q.core.background true Q.core.firstBand i =
      P.core.background true P.core.firstBand i := by
    rw [hfirst, h.background]
  have hlift : Q.core.realLift x = P.core.realLift x := h.lift x hxQ
  exact representative_value_eq hbg hlift rfl
    (Q.core.realBackground x hxQ i)
    (P.core.realBackground x (h.domain_subset hxQ) i)

/-- Leading normalizations retain cofinal reference coverage via rooms. -/
theorem leading_covered {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {S : RealPacketField Tag F n b} (N : LeadingNormalization S)
    (C : RealFlagCoordinates F n b)
    (hS_cov : ∀ᶠ q in atTop, C.reference q ∈ S.core.realDomain) :
    ∀ᶠ q in atTop, C.reference q ∈ N.normalized.core.realDomain := by
  classical
  have hball : Metric.ball b N.ordinaryLimit.room ∈ 𝓝 b :=
    Metric.ball_mem_nhds b N.ordinaryLimit.room_positive
  have hOrdEvent : ∀ᶠ q in atTop,
      (fun j => C.reference q (Fin.castAdd k j)) ∈ Metric.ball b N.ordinaryLimit.room :=
    C.ordinary_limit.eventually hball
  have hOrd : ∀ᶠ q in atTop,
      (fun j => C.reference q (Fin.castAdd k j)) ∈ N.normalized.core.ordinaryDomain := by
    apply hOrdEvent.mono
    intro q hq
    exact N.ordinaryLimit.room_inside hq
  have hFree : ∀ᶠ q in atTop,
      (fun j => C.reference q (Fin.natAdd n j)) ∈ N.normalized.core.freeDomain := by
    filter_upwards [hS_cov] with q hq
    have hfree : (fun j => C.reference q (Fin.natAdd n j)) ∈ S.core.freeDomain :=
      ((S.core.real_domain_product _).mp hq).2
    rw [N.flag.free_eq]
    exact hfree
  filter_upwards [hOrd, hFree] with q hq hfq
  exact (N.normalized.core.real_domain_product _).mpr ⟨hq, hfq⟩

/-- Leading normalizations inherit the source flag via same-flag transport. -/
theorem leading_flag {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {S : RealPacketField Tag F n b} (N : LeadingNormalization S)
    (C : RealFlagCoordinates F n b) (hS_flag : FieldFlagIdentity S C) :
    FieldFlagIdentity N.normalized C := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (N.flag.domain_subset.trans hS_flag.domain)
  · intro x hx
    have hxS : x ∈ S.core.realDomain := N.flag.domain_subset hx
    exact (N.flag.scale x hx).trans (hS_flag.scales x hxS)
  · intro x hx i
    have hxS : x ∈ S.core.realDomain := N.flag.domain_subset hx
    have hN := sameFlag_bg_eq N.flag hx i
    have hS := hS_flag.backgrounds x hxS i
    -- hN : N.bg = S.bg (with S membership via domain_subset), need S.bg with hxS
    have hSeq : (S.core.realBackground x (N.flag.domain_subset hx) i).value =
        (S.core.realBackground x hxS i).value := by
      apply representative_value_eq rfl rfl rfl _ _
    rw [hN, hSeq]
    exact hS
  · exact leading_covered N C hS_flag.covered

/-- Same-flag monomials agree on the smaller domain. -/
theorem sameFlag_monomial_agree {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {P Q : RealPacketField Tag F n b} (h : SamePacketFlag P Q)
    (ν : Retest.FlagExponent m)
    {x : Space (n + k)} (hx : x ∈ Q.core.realDomain) :
    P.monomial ν x = Q.monomial ν x := by
  have hscale : ∀ i, P.scale x i = Q.scale x i := by
    intro i
    have hsc := h.scale x hx
    exact congrFun hsc.symm i
  simp only [RealPacketField.monomial]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hscale i]

/-- Leading domains lie in the raw domain. -/
theorem leading_room_all {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {S : RealPacketField Tag F n b} (N : LeadingNormalization S)
    {C : PacketCore Tag F n b} (hsub : S.core.realDomain ⊆ C.realDomain) :
    N.normalized.core.realDomain ⊆ C.realDomain :=
  N.flag.domain_subset.trans hsub

/-- Combined raw factorization through shifted and leading steps. -/
theorem leading_normalization_combine {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (M : MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : PolynomialPacket
      (monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M)
      (PacketPolynomial.mul (PacketPolynomial.input 0)
        (PacketPolynomial.input 1)))
    (N : LeadingNormalization (shiftedField source j δ M P))
    {x : Space (source.ordinaryCount + source.freeCount)}
    (hx : x ∈ N.normalized.core.realDomain) :
    (source.raw j).value x =
      N.normalized.monomial (δ + N.exponent) x * N.normalized.value x := by
  have hxS : x ∈ (shiftedField source j δ M P).core.realDomain :=
    N.flag.domain_subset hx
  have hshift := shifted_normalization_eq source j δ M P hxS
  have hlead := N.factorization x hx
  have hadd : (shiftedField source j δ M P).monomial (δ + N.exponent) x =
      (shiftedField source j δ M P).monomial δ x *
        (shiftedField source j δ M P).monomial N.exponent x :=
    monomial_add _ δ N.exponent x
  have hagree : (shiftedField source j δ M P).monomial (δ + N.exponent) x =
      N.normalized.monomial (δ + N.exponent) x :=
    sameFlag_monomial_agree N.flag (δ + N.exponent) hx
  calc (source.raw j).value x
      = (shiftedField source j δ M P).monomial δ x *
        (shiftedField source j δ M P).value x := hshift
    _ = (shiftedField source j δ M P).monomial δ x *
        ((shiftedField source j δ M P).monomial N.exponent x *
          N.normalized.value x) := by rw [hlead]
    _ = ((shiftedField source j δ M P).monomial δ x *
        (shiftedField source j δ M P).monomial N.exponent x) *
        N.normalized.value x := by ring
    _ = (shiftedField source j δ M P).monomial (δ + N.exponent) x *
        N.normalized.value x := by rw [← hadd]
    _ = N.normalized.monomial (δ + N.exponent) x * N.normalized.value x := by
        rw [hagree]

/-- General scalar sum-of-squares value is analytic on the product domain. -/
theorem general_scalar_value_analytic {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (normalized : Fin T.equationCount → RealPacketField source.Tag source.signature
      source.ordinaryCount source.point)
    (normTuple : PacketTuple source.context.core T.equationCount)
    (htuple : ∀ j, normTuple.core j = (normalized j).core)
    (Q : PolynomialPacket normTuple (sumSquaresPoly T.equationCount)) :
    AnalyticOnNhd ℝ
      (fun x => ∑ j, (normalized j).value x ^ 2) Q.core.realDomain := by
  apply analyticOnNhd_finset_sum Q.core.realDomain_open
  intro j _
  have hsub : Q.core.realDomain ⊆ (normalized j).core.realDomain := by
    have h := Q.actual.input_room j
    rw [htuple j] at h
    exact h
  have hraw : AnalyticOnNhd ℝ (fun x => (normalized j).value x)
      Q.core.realDomain :=
    (normalized j).analytic.mono hsub
  have hsq : AnalyticOnNhd ℝ ((fun x => (normalized j).value x) *
      (fun x => (normalized j).value x)) Q.core.realDomain :=
    hraw.mul hraw
  exact AnalyticOnNhd.congr Q.core.realDomain_open hsq (fun x _ => by
    simp [pow_two, Pi.mul_apply])

/-- All-zero normalization data: formally zero residuals normalize by identity
and the scalar is the sum-of-squares product on the raw tuple. Uses one named
polynomial calculus package; flag via clean overlap, rooms via operation
fields, positivity via series helpers. -/
theorem scalar_normalization_all_zero {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence}
    (source : TerminalRawPacketData T)
    (eval : ∀ j, PreparedPacketEvaluationMap source.context.core (source.raw j).core)
    (hzero : ∀ j, (source.raw j).core.tree.array.IsZero) :
    Nonempty (ScalarNormalizationData source) := by
  classical
  -- Identity normalization for formally zero residuals (pure).
  have hpos : ∀ j, (source.raw j).Positive := fun j => (hzero j).positive
  have hnorm : ∀ (j : Fin T.equationCount) (x : Space _),
      (source.raw j).value x =
        (source.raw j).monomial 0 x * (source.raw j).value x := by
    intro j x
    exact (RealPacketField.zero_array_identity_normalization _ (hzero j)).2 x
  -- Raw tuple on the shared context core (pure, via source fields).
  set A := rawTuple source with hA
  -- Sum-of-squares polynomial with eval/series correctness (pure).
  set p := sumSquaresPoly T.equationCount with hp
  -- Scalar packet core from the named polynomial calculus package.
  obtain ⟨Q⟩ := Packages.packet_polynomial_calculus source.context.core
    source.context.data source.context.path_supply A eval p
  -- Scalar field from raw sum of squares (analytic/actual via helpers).
  set S : RealPacketField source.Tag source.signature source.ordinaryCount
    source.point :=
    { core := Q.core
      data := Q.data
      path_supply := Q.path_supply
      value := fun x => ∑ j, (source.raw j).value x ^ 2
      analytic := by
        have hana := scalar_value_analytic source Q
        simpa using hana
      actual := by
        intro x hx
        exact scalar_central_eq source Q hx }
  -- Scalar positivity from normalized (raw) positivity via series helpers.
  have hSpos : S.Positive := by
    intro sign ν hν
    have hformal := Q.formal sign
    have hseries := sumSquaresPoly_series
      (s := T.equationCount)
      (fun j => (source.raw j).core.tree.array sign)
    have hpos_raw : ∀ (j : Fin T.equationCount)
        (μ : Retest.FlagExponent source.scaleCount),
        μ < 0 → (((source.raw j).core.tree.array sign).toHahnSeries).coeff μ = 0 := by
      intro j μ hμ
      exact (hzero j).positive sign μ hμ
    have hsum := sum_squares_series_positive
      (fun j => ((source.raw j).core.tree.array sign).toHahnSeries)
      (fun j μ hμ => hpos_raw j μ hμ) ν hν
    have heq : (S.core.tree.array sign).toHahnSeries =
        ∑ j, (((source.raw j).core.tree.array sign).toHahnSeries *
          ((source.raw j).core.tree.array sign).toHahnSeries) := by
      have hQ : S.core = Q.core := rfl
      rw [hQ, hformal, hp, hA]
      simpa [rawTuple] using hseries
    have hcoeff : ((S.core.tree.array sign).toHahnSeries).coeff ν = 0 := by
      rw [heq]
      exact hsum
    exact hcoeff
  -- Scalar flag from restriction overlap and context flag (clean).
  have hSflag : FieldFlagIdentity S source.coordinates := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact scalar_domain_subset source Q
    · intro x hx
      funext i
      have hxQ : x ∈ Q.core.realDomain := hx
      have hsc := scalar_scale_eq_Q source Q hxQ i
      simp only [RealPacketField.scale, dif_pos hx]
      exact hsc
    · intro x hx i
      have hxQ : x ∈ Q.core.realDomain := hx
      have hbg := scalar_background_eq_Q source Q hxQ i
      exact hbg
    · obtain ⟨R⟩ := packet_request_exists source.scaleCount
        source.ordinaryCount source.freeCount source.point
      exact scalar_covered_all_zero source Q R
  -- Scalar rooms/target from operation fields (clean).
  have hSroom : ∀ j, S.core.realDomain ⊆ (source.raw j).core.realDomain := by
    intro j
    exact scalar_room_all_zero source Q j
  have hSctx : S.core.realDomain ⊆ source.context.core.realDomain :=
    Q.actual.restriction.real_subset
  have hSsum : ∀ x ∈ S.core.realDomain,
      S.value x = ∑ j, (source.raw j).value x ^ 2 := fun x _ => rfl
  have hStarget : ∀ x ∈ S.core.realDomain, x ∈ source.selected → source.map x ∈ T.domain :=
    fun x hx hs => scalar_target_all_zero source Q hx hs
  -- Assemble normalization data with identity residuals (pure).
  refine ⟨{
    normalized := fun j => source.raw j
    exponent := fun _ => 0
    positive := hpos
    normalized_flag := fun j => source.raw_flag j
    raw_room := fun j => Subset.rfl
    normalization := by
      intro j x hx
      exact hnorm j x
    scalar := S
    scalar_flag := hSflag
    scalar_positive := hSpos
    scalar_room := hSroom
    sum_squares := hSsum
    scalar_context_subset := hSctx
    scalar_target := hStarget }⟩

/-- Shifted real lifts agree with context lifts as functions. -/
theorem shifted_lift_eq {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T)
    (j : Fin T.equationCount) (δ : Retest.FlagExponent source.scaleCount)
    (M : MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (P : PolynomialPacket
      (monomialPacketTuple (source.raw j).core (source.raw j).data
        (source.raw j).path_supply M)
      (PacketPolynomial.mul (PacketPolynomial.input 0)
        (PacketPolynomial.input 1))) :
    (shiftedField source j δ M P).core.realLift = source.context.core.realLift := by
  have hPR : P.core.realLift = (source.raw j).core.realLift :=
    P.actual.restriction.lift
  have hSrc : (source.raw j).core.realLift = source.context.core.realLift :=
    source.lift j
  have hDef : (shiftedField source j δ M P).core.realLift = P.core.realLift := rfl
  rw [hDef, hPR, hSrc]

/-- Leading real lifts agree with context lifts on the leading domain. -/
theorem leading_lift_pointwise {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} {S : RealPacketField Tag F n b}
    (N : LeadingNormalization S)
    {C : PacketCore Tag F n b}
    (hS_lift : S.core.realLift = C.realLift)
    {x : Space (n + k)} (hx : x ∈ N.normalized.core.realDomain) :
    N.normalized.core.realLift x = C.realLift x := by
  have hxS : x ∈ S.core.realDomain := N.flag.domain_subset hx
  have hNS : N.normalized.core.realLift x = S.core.realLift x :=
    N.flag.lift x hx
  have hSC : S.core.realLift x = C.realLift x := congrFun hS_lift x
  rw [hNS, hSC]

/-- Finite-arithmetic normalization existence (F4): jointly compiled raw
packets yield normalized residuals and positive sum-of-squares scalar with
flag, rooms and recovery data, via common lower bounds, monomial shifts,
polynomial calculus and cofinal reference tails. Uses named calculus
packages. -/
theorem scalar_normalization_existence_maps {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (hzero : ∀ q, sequence q ∈ G.zeros)
    (source : TerminalRawPacketData T)
    (eval : ∀ j, PreparedPacketEvaluationMap source.context.core (source.raw j).core) :
    Nonempty (ScalarNormalizationData source) := by
  classical
  by_cases hAllZero : ∀ j, (source.raw j).core.tree.array.IsZero
  · exact scalar_normalization_all_zero source eval hAllZero
  · obtain ⟨δcommon, hδcommon⟩ := common_lower_bound_all source
    have hPerJ : ∀ (j : Fin T.equationCount),
        ∃ (Nfield : RealPacketField source.Tag source.signature
          source.ordinaryCount source.point)
          (e : Retest.FlagExponent source.scaleCount)
          (evalMap : PreparedPacketEvaluationMap source.context.core Nfield.core),
          Nfield.Positive ∧ FieldFlagIdentity Nfield source.coordinates ∧
          Nfield.core.realDomain ⊆ (source.raw j).core.realDomain ∧
          (∀ x ∈ Nfield.core.realDomain,
            (source.raw j).value x = Nfield.monomial e x * Nfield.value x) ∧
          Nfield.core.freeDomain = source.context.core.freeDomain ∧
          Nfield.core.backgroundAtlas = source.context.core.backgroundAtlas ∧
          Nfield.core.background = source.context.core.background ∧
          Nfield.core.logarithm = source.context.core.logarithm ∧
          Nfield.core.realLift = source.context.core.realLift := by
      intro j
      by_cases hj : (source.raw j).core.tree.array.IsZero
      · refine ⟨source.raw j, 0, eval j, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hj.positive
        · exact source.raw_flag j
        · exact Subset.rfl
        · intro x hx
          exact (RealPacketField.zero_array_identity_normalization _ hj).2 x
        · exact source.free_domain j
        · exact source.backgroundAtlas j
        · exact source.background j
        · exact source.logarithm j
        · exact source.lift j
      · obtain ⟨M⟩ := Packages.packet_exponential_monomial (source.raw j).core
          (source.raw j).data (source.raw j).path_supply
          (exponentCoordinates source.scaleCount (-δcommon))
        obtain ⟨P⟩ := Packages.packet_polynomial_calculus (source.raw j).core
          (source.raw j).data (source.raw j).path_supply
          (monomialPacketTuple (source.raw j).core (source.raw j).data
            (source.raw j).path_supply M)
          (monomialPacketTupleEvalMap (source.raw j).core (source.raw j).data
            (source.raw j).path_supply M)
          (PacketPolynomial.mul (PacketPolynomial.input 0)
            (PacketPolynomial.input 1))
        have hlower : ∀ (sign : Bool) (ν : Retest.FlagExponent source.scaleCount),
            ν < δcommon → ((source.raw j).core.tree.array sign).coeff ν = 0 :=
          fun sign ν hν => hδcommon j sign ν hν
        have hSpos : (shiftedField source j δcommon M P).Positive := by
          have h := shifted_positive source j δcommon hlower M P
          exact h
        have hSflag := shifted_flag_all source j δcommon M P
        have hSroom := shifted_room_all source j δcommon M P
        refine ⟨shiftedField source j δcommon M P, δcommon,
          (eval j).comp P.evaluationMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hSpos
        · exact hSflag
        · exact hSroom
        · intro x hx
          exact shifted_normalization_eq source j δcommon M P hx
        · have h1 : P.core.freeDomain = (source.raw j).core.freeDomain :=
            P.free_domain
          have h2 : (source.raw j).core.freeDomain = source.context.core.freeDomain :=
            source.free_domain j
          have hDef : (shiftedField source j δcommon M P).core.freeDomain = P.core.freeDomain := rfl
          rw [hDef, h1, h2]
        · have h1 : P.core.backgroundAtlas = (source.raw j).core.backgroundAtlas := by
            have h := P.actual.restriction.backgroundAtlas
            simpa [shiftedField] using h
            -- fallback via defeq below if simpa fails; kept as trans chain
          have h2 : (source.raw j).core.backgroundAtlas = source.context.core.backgroundAtlas :=
            source.backgroundAtlas j
          have hDef : (shiftedField source j δcommon M P).core.backgroundAtlas = P.core.backgroundAtlas := rfl
          rw [hDef, h1, h2]
        · have h1 : P.core.background = (source.raw j).core.background := P.actual.restriction.background
          have h2 : (source.raw j).core.background = source.context.core.background :=
            source.background j
          have hDef : (shiftedField source j δcommon M P).core.background = P.core.background := rfl
          rw [hDef, h1, h2]
        · have h1 : P.core.logarithm = (source.raw j).core.logarithm := P.actual.restriction.logarithm
          have h2 : (source.raw j).core.logarithm = source.context.core.logarithm :=
            source.logarithm j
          have hDef : (shiftedField source j δcommon M P).core.logarithm = P.core.logarithm := rfl
          rw [hDef, h1, h2]
        · have h1 : P.core.realLift = (source.raw j).core.realLift := P.actual.restriction.lift
          have h2 : (source.raw j).core.realLift = source.context.core.realLift :=
            source.lift j
          have hDef : (shiftedField source j δcommon M P).core.realLift = P.core.realLift := rfl
          rw [hDef, h1, h2]
    choose N e normEvalMap hP using hPerJ
    let normTuple : PacketTuple source.context.core T.equationCount :=
      { core := fun j => (N j).core
        data := fun j => (N j).data
        path_supply := fun j => (N j).path_supply
        backgroundAtlas := fun j => by
          obtain ⟨_,_,_,_,_,hbgAtlas,_,_,_⟩ := hP j
          exact hbgAtlas
        background := fun j => by
          obtain ⟨_,_,_,_,_,_,hbg,_,_⟩ := hP j
          exact hbg
        logarithm := fun j => by
          obtain ⟨_,_,_,_,_,_,_,hlog,_⟩ := hP j
          exact hlog
        lift := fun j => by
          obtain ⟨_,_,_,_,_,_,_,_,hlift⟩ := hP j
          exact hlift
        free_domain := fun j => by
          obtain ⟨_,_,_,_,hfree,_,_,_,_⟩ := hP j
          exact hfree }
    have htuple : ∀ j, normTuple.core j = (N j).core := fun j => rfl
    obtain ⟨Q⟩ := Packages.packet_polynomial_calculus source.context.core
      source.context.data source.context.path_supply normTuple normEvalMap
      (sumSquaresPoly T.equationCount)
    let Ssc : RealPacketField source.Tag source.signature source.ordinaryCount
      source.point :=
      { core := Q.core
        data := Q.data
        path_supply := Q.path_supply
        value := fun x => ∑ j, (N j).value x ^ 2
        analytic := by
          have hana := general_scalar_value_analytic source N normTuple htuple Q
          simpa using hana
        actual := by
          intro x hx
          have hreal := Q.actual.real_identity x hx
          have heval := sumSquaresPoly_eval T.equationCount
            (fun j => ((normTuple.core j).realCentral x (Q.actual.input_room j hx)).value)
          rw [hreal, heval]
          push_cast
          refine Finset.sum_congr rfl ?_
          intro j _
          have hmem : x ∈ (N j).core.realDomain := Q.actual.input_room j hx
          have h := (N j).actual x hmem
          have hcore : ((normTuple.core j).realCentral x (Q.actual.input_room j hx)).value =
              (((N j).value x : ℝ) : ℂ) := h
          rw [hcore] }
    have hSpos : Ssc.Positive := by
      intro sign ν hν
      have hformal := Q.formal sign
      have hseries := sumSquaresPoly_series
        (s := T.equationCount)
        (fun j => (N j).core.tree.array sign)
      have hposN : ∀ (j : Fin T.equationCount)
          (μ : Retest.FlagExponent source.scaleCount),
          μ < 0 → (((N j).core.tree.array sign).toHahnSeries).coeff μ = 0 := by
        intro j μ hμ
        obtain ⟨hpos,_,_,_,_,_,_,_,_⟩ := hP j
        exact hpos sign μ hμ
      have hsum := sum_squares_series_positive
        (fun j => ((N j).core.tree.array sign).toHahnSeries)
        (fun j μ hμ => hposN j μ hμ) ν hν
      have heq : (Ssc.core.tree.array sign).toHahnSeries =
          ∑ j, (((N j).core.tree.array sign).toHahnSeries *
            ((N j).core.tree.array sign).toHahnSeries) := by
        have hQ : Ssc.core = Q.core := rfl
        rw [hQ, hformal]
        exact hseries
      have hcoeff : ((Ssc.core.tree.array sign).toHahnSeries).coeff ν = 0 := by
        rw [heq]
        exact hsum
      exact hcoeff
    have hSflag : FieldFlagIdentity Ssc source.coordinates := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hsub : Q.core.realDomain ⊆ source.context.core.realDomain :=
          Q.actual.restriction.real_subset
        exact hsub.trans source.context_flag.domain
      · intro x hx
        funext i
        have hxQ : x ∈ Q.core.realDomain := hx
        have hxC : x ∈ source.context.core.realDomain :=
          Q.actual.restriction.real_subset hxQ
        have hlog := restriction_realLogarithm_eq Q.actual.restriction hxQ i
        have hctx := source.context_flag.scales x hxC
        have hscale : source.context.scale x i = source.coordinates.scale x i :=
          congrFun hctx i
        have hctxscale : source.context.scale x i =
            Real.exp ((source.context.core.realLogarithm x hxC i).value.re) := by
          simp only [RealPacketField.scale, dif_pos hxC]
        rw [hctxscale] at hscale
        have hSscale : Ssc.scale x i =
            Real.exp ((Q.core.realLogarithm x hxQ i).value.re) := by
          simp only [RealPacketField.scale, dif_pos hx]
          rfl
        rw [hSscale, hlog]
        exact hscale
      · intro x hx i
        have hxQ : x ∈ Q.core.realDomain := hx
        have hxC : x ∈ source.context.core.realDomain :=
          Q.actual.restriction.real_subset hxQ
        have hbg := restriction_realBackground_eq Q.actual.restriction hxQ i
        have hctx := source.context_flag.backgrounds x hxC i
        have hSbg : ((Ssc.core.realBackground x hx i).value) =
            ((Q.core.realBackground x hxQ i).value) := rfl
        rw [hSbg, hbg]
        exact hctx
      · obtain ⟨R⟩ := packet_request_exists source.scaleCount
          source.ordinaryCount source.freeCount source.point
        have hcov := PacketRestriction.reference_covered source.context_flag
          Q.actual.restriction R
        simpa using hcov
    have hSroom : ∀ j, Ssc.core.realDomain ⊆ (N j).core.realDomain := by
      intro j
      have hS : Ssc.core.realDomain = Q.core.realDomain := rfl
      rw [hS]
      exact Q.actual.input_room j
    have hSctx : Ssc.core.realDomain ⊆ source.context.core.realDomain :=
      Q.actual.restriction.real_subset
    have hSsum : ∀ x ∈ Ssc.core.realDomain,
        Ssc.value x = ∑ j, (N j).value x ^ 2 := fun x _ => rfl
    have hStarget : ∀ x ∈ Ssc.core.realDomain, x ∈ source.selected → source.map x ∈ T.domain :=
      fun x hx hs => source.target_room x (Q.actual.restriction.real_subset hx) hs
    have hNorm : ∀ j, (N j).Positive := fun j => (hP j).1
    have hFlag : ∀ j, FieldFlagIdentity (N j) source.coordinates := fun j => (hP j).2.1
    have hRoom : ∀ j, (N j).core.realDomain ⊆ (source.raw j).core.realDomain :=
      fun j => (hP j).2.2.1
    have hNormEq : ∀ (j : Fin T.equationCount) (x : Space _),
        x ∈ (N j).core.realDomain →
        (source.raw j).value x = (N j).monomial (e j) x * (N j).value x :=
      fun j x hx => (hP j).2.2.2.1 x hx
    refine ⟨{
      normalized := N
      exponent := e
      positive := hNorm
      normalized_flag := hFlag
      raw_room := hRoom
      normalization := by
        intro j x hx
        exact hNormEq j x hx
      scalar := Ssc
      scalar_flag := hSflag
      scalar_positive := hSpos
      scalar_room := hSroom
      sum_squares := hSsum
      scalar_context_subset := hSctx
      scalar_target := hStarget }⟩

end Hilbert16.RawPackets

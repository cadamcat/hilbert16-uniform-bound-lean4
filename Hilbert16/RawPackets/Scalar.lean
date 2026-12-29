import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.ExponentialMonomial.MonomialOutputBounds
import Hilbert16.TerminalRecords.PrimitiveTransport
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.TerminalRecords.TerminalCommonFlagPackets
import Hilbert16.Blueprint.Matching.NormalizationSupport
import Hilbert16.Blueprint.Matching.ReferenceCoverage
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.Matching.ZeroNormalization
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

end Hilbert16.RawPackets

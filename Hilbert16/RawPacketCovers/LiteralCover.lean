import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomialCalculus
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ReferenceCoverage
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
/-!
# Literal residual packets on one terminal flag

A divergent terminal graph carries one saturated flag, compatible call
inputs, and one actual residual packet per equation. Those packets share
the context field's background atlas, logarithms, real lift and free
domain, so finite polynomial operations stay on that chart.
Source: 11-counting.tex:838–871; 04-calculus.tex:245–354,623–652.
-/

noncomputable section

namespace Hilbert16.RawPacketCovers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Real constants in a finite packet polynomial. -/
def polynomialIsReal {s : ℕ} : PacketPolynomial s → Prop
  | .constant z => z.im = 0
  | .input _ => True
  | .add f g => polynomialIsReal f ∧ polynomialIsReal g
  | .mul f g => polynomialIsReal f ∧ polynomialIsReal g

/-- Evaluation of a real packet polynomial at real inputs. -/
def polynomialRealEval {s : ℕ} : PacketPolynomial s → (Fin s → ℝ) → ℝ
  | .constant z, _ => z.re
  | .input i, v => v i
  | .add f g, v => polynomialRealEval f v + polynomialRealEval g v
  | .mul f g, v => polynomialRealEval f v * polynomialRealEval g v

/-- A real packet polynomial evaluates to the real combination of its inputs. -/
theorem polynomialRealEval_spec {s : ℕ} (p : PacketPolynomial s) (hp : polynomialIsReal p)
    (v : Fin s → ℝ) :
    p.eval (fun i => (v i : ℂ)) = (polynomialRealEval p v : ℂ) := by
  induction p with
  | constant z =>
    have hz : z.im = 0 := by simpa [polynomialIsReal] using hp
    apply Complex.ext
    · simp [PacketPolynomial.eval, polynomialRealEval]
    · simpa [PacketPolynomial.eval, polynomialRealEval] using hz
  | input _ =>
    simp [PacketPolynomial.eval, polynomialRealEval]
  | add f g ihf ihg =>
    have hp' : polynomialIsReal f ∧ polynomialIsReal g := by
      simpa [polynomialIsReal] using hp
    have hfeval : (PacketPolynomial.add f g).eval (fun i => (v i : ℂ)) =
        f.eval (fun i => (v i : ℂ)) + g.eval (fun i => (v i : ℂ)) := rfl
    rw [hfeval, ihf hp'.1, ihg hp'.2]
    simp [polynomialRealEval, Complex.ofReal_add]
  | mul f g ihf ihg =>
    have hp' : polynomialIsReal f ∧ polynomialIsReal g := by
      simpa [polynomialIsReal] using hp
    have hfeval : (PacketPolynomial.mul f g).eval (fun i => (v i : ℂ)) =
        f.eval (fun i => (v i : ℂ)) * g.eval (fun i => (v i : ℂ)) := rfl
    rw [hfeval, ihf hp'.1, ihg hp'.2]
    simp [polynomialRealEval, Complex.ofReal_mul]

/-- Overlapping representatives of one lifted function agree at the point. -/
private theorem representative_value_eq {d : ℕ}
    {g h : LiftedFunction Tag d} {l l' : Tag} {x x' : ComplexSpace d}
    (hfunction : g = h) (hlift : l = l') (hpoint : x = x')
    (r : RepresentativeAt g l x) (s : RepresentativeAt h l' x') :
    r.value = s.value := by
  cases hpoint
  cases hlift
  cases hfunction
  exact g.overlap r.representative s.representative
    (r.same_lift.trans s.same_lift.symm) ⟨r.contains, s.contains⟩

/-- A packet restriction preserves real logarithm values. -/
theorem restriction_realLogarithm_eq {C D : PacketCore Tag F n b}
    (h : PacketRestriction C D) {x : Space (n + k)} (hxD : x ∈ D.realDomain)
    (i : Fin m) :
    (D.realLogarithm x hxD i).value =
      (C.realLogarithm x (h.real_subset hxD) i).value := by
  have hfirst : D.firstBand = C.firstBand := by
    apply Fin.ext
    rw [D.firstBand_zero, C.firstBand_zero]
  have hlog : D.logarithm true D.firstBand i = C.logarithm true C.firstBand i := by
    rw [hfirst, h.logarithm]
  have hlift : D.realLift x = C.realLift x := congrFun h.lift x
  exact representative_value_eq hlog hlift rfl
    (D.realLogarithm x hxD i) (C.realLogarithm x (h.real_subset hxD) i)

/-- A packet restriction preserves real background values. -/
theorem restriction_realBackground_eq {C D : PacketCore Tag F n b}
    (h : PacketRestriction C D) {x : Space (n + k)} (hxD : x ∈ D.realDomain)
    (i : Fin m) :
    (D.realBackground x hxD i).value =
      (C.realBackground x (h.real_subset hxD) i).value := by
  have hfirst : D.firstBand = C.firstBand := by
    apply Fin.ext
    rw [D.firstBand_zero, C.firstBand_zero]
  have hbackground : D.background true D.firstBand i =
      C.background true C.firstBand i := by
    rw [hfirst, h.background]
  have hlift : D.realLift x = C.realLift x := congrFun h.lift x
  exact representative_value_eq hbackground hlift rfl
    (D.realBackground x hxD i) (C.realBackground x (h.real_subset hxD) i)

/-- Every finite packet request is inhabited by empty controls and one ball. -/
theorem packet_request_exists (m n k : ℕ) (b : Space n) :
    Nonempty (PacketRequest m n k b) := by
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

/-- One residual packet on the context chart: the same flag, and the
context's background atlas, logarithms, lift and free domain. -/
structure LiteralPacketOn (coordinates : RealFlagCoordinates F n b)
    (context : RealPacketField Tag F n b) where
  field : RealPacketField Tag F n b
  flag : FieldFlagIdentity field coordinates
  evalMap : PreparedPacketEvaluationMap context.core field.core
  backgroundAtlas : field.core.backgroundAtlas = context.core.backgroundAtlas
  background : field.core.background = context.core.background
  logarithm : field.core.logarithm = context.core.logarithm
  lift : field.core.realLift = context.core.realLift
  free_domain : field.core.freeDomain = context.core.freeDomain

/-- Residual packets with literal common data form a packet tuple on the
context core. -/
def literalPacketTuple {s : ℕ} {coordinates : RealFlagCoordinates F n b}
    {context : RealPacketField Tag F n b}
    (leaf : Fin s → LiteralPacketOn coordinates context) :
    PacketTuple context.core s where
  core := fun i => (leaf i).field.core
  data := fun i => (leaf i).field.data
  path_supply := fun i => (leaf i).field.path_supply
  backgroundAtlas := fun i => (leaf i).backgroundAtlas
  background := fun i => (leaf i).background
  logarithm := fun i => (leaf i).logarithm
  lift := fun i => (leaf i).lift
  free_domain := fun i => (leaf i).free_domain

/-- Finite real polynomial calculus preserves the literal context chart and
the flag reference. The output value is the polynomial in the leaf values.
Source: 04-calculus.tex:245–354; 11-counting.tex:854–871. -/
theorem polynomial_literal_packet {s : ℕ}
    (coordinates : RealFlagCoordinates F n b)
    (context : RealPacketField Tag F n b)
    (context_flag : FieldFlagIdentity context coordinates)
    (leaf : Fin s → LiteralPacketOn coordinates context)
    (p : PacketPolynomial s) (hp : polynomialIsReal p) :
    ∃ Q : LiteralPacketOn coordinates context,
      Q.field.core.realDomain ⊆ context.core.realDomain ∧
      ∀ x ∈ Q.field.core.realDomain,
        Q.field.value x =
          polynomialRealEval p (fun i => (leaf i).field.value x) := by
  classical
  let tuple : PacketTuple context.core s := literalPacketTuple leaf
  obtain ⟨poly⟩ := Packages.packet_polynomial_calculus context.core context.data
    context.path_supply tuple (fun i => (leaf i).evalMap) p
  let f : Space (n + k) → ℝ :=
    fun x => polynomialRealEval p (fun i => (leaf i).field.value x)
  have hargs : ∀ x (hx : x ∈ poly.core.realDomain),
      (fun i => ((tuple.core i).realCentral x (poly.actual.input_room i hx)).value) =
        fun i => ((leaf i).field.value x : ℂ) := by
    intro x hx
    funext i
    exact (leaf i).field.actual x (poly.actual.input_room i hx)
  have hfun_eq : ∀ x ∈ poly.core.realDomain, poly.core.realFunction x = (f x : ℂ) := by
    intro x hx
    rw [← poly.core.realFunction_identity x hx, poly.actual.real_identity x hx,
      hargs x hx, polynomialRealEval_spec p hp]
  have him : ∀ x ∈ poly.core.realDomain, (poly.core.realFunction x).im = 0 := by
    intro x hx
    rw [hfun_eq x hx]
    simp
  let Qfield : RealPacketField Tag F n b :=
    RealPacketField.ofCore poly.core poly.data him
  have hflag : FieldFlagIdentity Qfield coordinates := by
    refine ⟨poly.actual.restriction.real_subset.trans context_flag.domain, ?_, ?_, ?_⟩
    · intro x hx
      funext i
      have hxC : x ∈ context.core.realDomain := poly.actual.restriction.real_subset hx
      have hlog := restriction_realLogarithm_eq poly.actual.restriction hx i
      have hctx := congrFun (context_flag.scales x hxC) i
      have hctxscale : context.scale x i =
          Real.exp ((context.core.realLogarithm x hxC i).value.re) := by
        simp only [RealPacketField.scale, dif_pos hxC]
      rw [hctxscale] at hctx
      have hQ : Qfield.scale x i =
          Real.exp ((Qfield.core.realLogarithm x hx i).value.re) := by
        simp only [RealPacketField.scale, dif_pos hx]
      rw [hQ]
      simp only [Qfield, RealPacketField.ofCore]
      rw [hlog]
      exact hctx
    · intro x hx i
      have hxC : x ∈ context.core.realDomain := poly.actual.restriction.real_subset hx
      have hbg := restriction_realBackground_eq poly.actual.restriction hx i
      simp only [Qfield, RealPacketField.ofCore]
      rw [hbg]
      exact context_flag.backgrounds x hxC i
    · obtain ⟨R⟩ := packet_request_exists m n k b
      exact PacketRestriction.reference_covered context_flag poly.actual.restriction R
  refine ⟨{
    field := Qfield
    flag := hflag
    evalMap := poly.evaluationMap
    backgroundAtlas := poly.actual.restriction.backgroundAtlas
    background := poly.actual.restriction.background
    logarithm := poly.actual.restriction.logarithm
    lift := poly.actual.restriction.lift
    free_domain := poly.free_domain
  }, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ poly.core.realDomain := by
      simpa [Qfield, RealPacketField.ofCore] using hx
    exact poly.actual.restriction.real_subset hx'
  intro x hx
  have hx' : x ∈ poly.core.realDomain := by
    simpa [Qfield, RealPacketField.ofCore] using hx
  have hv := RealPacketField.ofCore_value (C := poly.core) (D := poly.data)
    (real := him) hfun_eq hx'
  simpa [Qfield, f] using hv

/-- A real constant is a residual packet on the context chart. -/
theorem constant_literal_packet
    (coordinates : RealFlagCoordinates F n b)
    (context : RealPacketField Tag F n b)
    (context_flag : FieldFlagIdentity context coordinates) (c : ℝ) :
    ∃ Q : LiteralPacketOn coordinates context,
      ∀ x ∈ Q.field.core.realDomain, Q.field.value x = c := by
  let leaf : Fin 0 → LiteralPacketOn coordinates context := Fin.elim0
  obtain ⟨Q, _, hQ⟩ := polynomial_literal_packet coordinates context context_flag leaf
    (.constant (c : ℂ)) (Complex.ofReal_im c)
  refine ⟨Q, ?_⟩
  intro x hx
  rw [hQ x hx]
  simp [polynomialRealEval]

/-- Sums of literal residual packets remain on the context chart. -/
theorem add_literal_packet
    (coordinates : RealFlagCoordinates F n b)
    (context : RealPacketField Tag F n b)
    (context_flag : FieldFlagIdentity context coordinates)
    (A B : LiteralPacketOn coordinates context) :
    ∃ Q : LiteralPacketOn coordinates context,
      ∀ x ∈ Q.field.core.realDomain,
        Q.field.value x = A.field.value x + B.field.value x := by
  let leaf : Fin 2 → LiteralPacketOn coordinates context :=
    Fin.cases A (fun _ => B)
  obtain ⟨Q, _, hQ⟩ := polynomial_literal_packet coordinates context context_flag leaf
    (.add (.input 0) (.input 1)) ⟨trivial, trivial⟩
  refine ⟨Q, ?_⟩
  intro x hx
  rw [hQ x hx]
  simp only [polynomialRealEval]
  have h0 : leaf 0 = A := by
    change Fin.cases A (fun _ => B) 0 = A
    exact Fin.cases_zero
  have h1 : leaf 1 = B := by
    have hone : (1 : Fin 2) = Fin.succ 0 := by decide
    rw [show leaf 1 = Fin.cases A (fun _ => B) 1 by rfl, hone]
    exact Fin.cases_succ 0
  rw [h0, h1]

/-- Products of literal residual packets remain on the context chart. -/
theorem mul_literal_packet
    (coordinates : RealFlagCoordinates F n b)
    (context : RealPacketField Tag F n b)
    (context_flag : FieldFlagIdentity context coordinates)
    (A B : LiteralPacketOn coordinates context) :
    ∃ Q : LiteralPacketOn coordinates context,
      ∀ x ∈ Q.field.core.realDomain,
        Q.field.value x = A.field.value x * B.field.value x := by
  let leaf : Fin 2 → LiteralPacketOn coordinates context :=
    Fin.cases A (fun _ => B)
  obtain ⟨Q, _, hQ⟩ := polynomial_literal_packet coordinates context context_flag leaf
    (.mul (.input 0) (.input 1)) ⟨trivial, trivial⟩
  refine ⟨Q, ?_⟩
  intro x hx
  rw [hQ x hx]
  simp only [polynomialRealEval]
  have h0 : leaf 0 = A := by
    change Fin.cases A (fun _ => B) 0 = A
    exact Fin.cases_zero
  have h1 : leaf 1 = B := by
    have hone : (1 : Fin 2) = Fin.succ 0 := by decide
    rw [show leaf 1 = Fin.cases A (fun _ => B) 1 by rfl, hone]
    exact Fin.cases_succ 0
  rw [h0, h1]

#print axioms restriction_realLogarithm_eq
#print axioms restriction_realBackground_eq
#print axioms packet_request_exists
#print axioms polynomial_literal_packet
#print axioms constant_literal_packet
#print axioms add_literal_packet
#print axioms mul_literal_packet

end Hilbert16.RawPacketCovers

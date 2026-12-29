import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.Matching.ReferenceCoverage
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

end Hilbert16.RawPacketCovers

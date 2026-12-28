import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallDepth
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonRadii
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The common width at analytic calls and inverted factors

Keep the same occurrence and the same projection in the two
calculations. On the ordinary room the error uses the width at
the variable argument. On the power ball it uses the width at
the selected hit.
Source: `05-elimination.tex:295–317,403–435,439–493,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' acc prec pw order depth : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {p : CommonInputs U W R.mode.fresh}
  {s t : AnalyticSite source} {σ : Fin s.call.arity ↪o Fin t.call.arity}
  {γ : Space U.m} {ν : Space W.m} {unit : W.Expression}
  {N : ℕ → ℕ}

theorem relative.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M) {old : Space (U.n + U.k) → ℝ}
    (cmp : R.relative V p R.ambientReferenceTransverse pw order prec old ν unit)
    (high : acc ≤ prec) :
    R.relative V p R.ambientReferenceWidth (R.mode.power * pw) order acc old ν unit := by
  obtain ⟨h, tail, radius, ε, K, hr, he, hK, near, c, hc, far⟩ := cmp
  obtain ⟨δ, hd, small⟩ := R.ordinary_power_small calculus h
  refine ⟨h, tail, min radius δ, ε, K, lt_min hr hd, he, hK, ?_, c, hc, ?_⟩
  · filter_upwards [near, small] with i hi hu x hx free
    obtain ⟨dom, target, inside, pos, low, up, err⟩ := hi x (hx.trans_le (min_le_left _ _)) free
    have le := hu x (hx.trans_le (min_le_right _ _)) free
    exact ⟨dom, target, inside, pos, low, up, err.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le le high) hK.le)⟩
  · filter_upwards [far, keep.hit_accuracy calculus high] with i hi le x hx
    rw [R.hit_radius] at hx
    obtain ⟨dom, target, pos, low, jets⟩ := hi x hx
    exact ⟨dom, target, pos, low, fun j hj =>
      (jets j hj).trans (mul_le_mul_of_nonneg_left le hK.le)⟩

theorem corrects.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M)
    (cmp : R.corrects V R.ambientReferenceTransverse pw order prec p γ ν unit)
    (high : acc ≤ prec) :
    R.corrects V R.ambientReferenceWidth (R.mode.power * pw) order acc p γ ν unit :=
  ⟨cmp.1, cmp.2.1, cmp.2.2.in_width calculus keep high⟩

theorem compareArguments.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M)
    (cmp : R.compareArguments V R.ambientReferenceTransverse pw order prec s t σ)
    (high : acc ≤ prec) :
    R.compareArguments V R.ambientReferenceWidth (R.mode.power * pw) order acc s t σ := by
  obtain ⟨q, h, tail, retain, left, right, value, room, ordinary, c, K, hc, hK, near⟩ := cmp
  refine ⟨q, h, tail, retain, left, right, value, room,
    ordinary.lower calculus high, c, K, hc, hK, ?_⟩
  filter_upwards [near, keep.hit_accuracy calculus high] with i hi le x hx
  rw [R.hit_radius] at hx
  obtain ⟨dom, target, inside, projected, jets⟩ := hi x hx
  exact ⟨dom, target, inside, projected, fun j hj =>
    (jets j hj).trans (mul_le_mul_of_nonneg_left le hK.le)⟩

theorem compareSite.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M)
    (cmp : R.compareSite V R.ambientReferenceTransverse pw order prec depth s t)
    (high : acc ≤ prec) :
    R.compareSite V R.ambientReferenceWidth (R.mode.power * pw) order acc depth s t := by
  obtain ⟨word, length, σ, call⟩ := cmp
  exact ⟨word, length, σ, call.in_width calculus keep high⟩

theorem compareCalls.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M)
    (cmp : R.compareCalls V R.ambientReferenceTransverse N order prec) (high : acc ≤ prec) :
    R.compareCalls V R.ambientReferenceWidth (fun i => R.mode.power * N i) order acc := by
  refine ⟨cmp.1, ?_⟩
  intro i hi
  obtain ⟨targets, sub, pairs⟩ := cmp.2 i hi
  refine ⟨targets, sub, ?_⟩
  exact List.Forall₂.imp (fun _ _ h => ⟨h.1, h.2.in_width calculus keep high⟩) pairs

#print axioms relative.in_width
#print axioms corrects.in_width
#print axioms compareArguments.in_width
#print axioms compareSite.in_width
#print axioms compareCalls.in_width

end Hilbert16.CleanRoom.LiftRequest

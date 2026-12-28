import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonRadii
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.OutputWidth
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.CleanRoom.TubeComparison
/-! # The common tubes and lower record estimates

Multiplying both the source exponent and the independent trial
exponent leaves the two regions unchanged. The same multiplication
on the inverse loss preserves the bound for the lower block.
Source: `05-elimination.tex:334–352,403–435,528–573,943–963`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' acc prec pw loss order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W U' W' : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'}

theorem graphTube.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M) {q d d' l l' : ℕ} {idx : Fin q → Fin (d+1)} {idx' : Fin q → Fin (d'+1)}
    (cmp : R.graphTube V U U' W W' R.ambientReferenceTransverse pw loss order prec l l' idx idx')
    (high : acc ≤ prec) :
    R.graphTube V U U' W W' R.ambientReferenceWidth (R.mode.power * pw)
      (R.mode.power * loss) order acc l l' idx idx' := by
  obtain ⟨old, lifted, start, tail, p, after, du, dw, hu, hw, h₁, h₂, last,
    c, t, K, hc, ht, hK, near⟩ := cmp
  refine ⟨old, lifted, start, tail, p, after, du, dw, hu, hw, h₁, h₂, last,
    c, t, K, hc, ht, hK, ?_⟩
  filter_upwards [near, keep.hit_accuracy calculus high] with i hi le
  dsimp only
  intro y hy
  rw [R.hit_radius] at hy
  obtain ⟨room, center, src, tgt, zero, solved, inputs, close, trial⟩ := hi y hy
  have cost := mul_le_mul_of_nonneg_left le hK.le
  refine ⟨room, center, src, tgt, zero, solved, inputs, close.trans cost, ?_⟩
  intro v hv
  rw [R.hit_radius] at hv
  obtain ⟨first, second, jets⟩ := trial v hv
  exact ⟨first, second, fun j hj => (jets j hj).trans cost⟩

theorem Tubes.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M) {N trial : ℕ → ℕ}
    (cmp : R.Tubes V R.ambientReferenceTransverse N trial order prec) (high : acc ≤ prec) :
    R.Tubes V R.ambientReferenceWidth (fun i => R.mode.power * N i)
      (fun i => R.mode.power * trial i) order acc := by
  intro i hi c hc active l q d b v idx read
  obtain ⟨j, hj, offset, target, l', d', b', idx', entry, tube⟩ :=
    cmp i hi c hc active l q d b v idx read
  exact ⟨j, hj, offset, target, l', d', b', idx', entry, tube.in_width calculus keep high⟩

theorem lowerRecords.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M) (cmp : R.lowerRecords M R.ambientReferenceTransverse pw loss prec)
    (high : acc ≤ prec) :
    R.lowerRecords M R.ambientReferenceWidth (R.mode.power * pw) (R.mode.power * loss) acc := by
  intro thick
  obtain ⟨c, K, hc, hK, near⟩ := cmp thick
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [near, keep.hit_accuracy calculus high] with i hi le
  dsimp only
  intro z hz
  rw [pow_mul, ← R.transverse_power] at hz
  obtain ⟨inside, inv, bound, err⟩ := hi z hz
  refine ⟨inside, inv, ?_, err.trans (mul_le_mul_of_nonneg_left le hK.le)⟩
  rw [pow_mul, ← R.transverse_power]
  exact bound

#print axioms graphTube.in_width
#print axioms Tubes.in_width
#print axioms lowerRecords.in_width

end Hilbert16.CleanRoom.LiftRequest

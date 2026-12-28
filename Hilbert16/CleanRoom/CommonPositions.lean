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
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TrialBlock
/-! # Comparison of the two lower maps in the common width

The same positions and projected coordinates work on the
same balls. Only the units used for the radius and the error
change. The transverse power is fixed for the entire family.
Source: `05-elimination.tex:233–245,319–332,403–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' acc prec pw order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'}

theorem CloseOn.in_width {N q : ℕ} {a : ℕ → Space N} {allowed : ℕ → Set (Space N)}
    {f g : ℕ → Space N → Space q}
    (calculus : Packages.FormulaPacketClosure source) (keep : R.keeps M)
    (close : CloseOn a (V.hitScale R.ambientReferenceTransverse) pw order prec allowed f g)
    (high : acc ≤ prec) :
    CloseOn a (V.hitScale R.ambientReferenceWidth) (R.mode.power * pw) order acc allowed f g := by
  obtain ⟨c, K, hc, hK, near⟩ := close
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [near, keep.hit_accuracy calculus high] with i hi le x hx
  rw [R.hit_radius] at hx
  obtain ⟨inside, all⟩ := hi x hx
  exact ⟨inside, fun j hj => (all j hj).trans (mul_le_mul_of_nonneg_left le hK.le)⟩

namespace LiftRequest

theorem compareAt.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M)
    (cmp : R.compareAt V U W R.ambientReferenceTransverse pw order prec) (high : acc ≤ prec) :
    R.compareAt V U W R.ambientReferenceWidth (R.mode.power * pw) order acc := by
  obtain ⟨old, new, tail, p, proj, retain, lower, near⟩ := cmp
  exact ⟨old, new, tail, p, proj, retain, lower, near.in_width calculus keep high⟩

theorem compareTrial.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M) {q d d' l l' : ℕ} {idx : Fin q → Fin (d+1)} {idx' : Fin q → Fin (d'+1)}
    (cmp : R.compareTrial V U W R.ambientReferenceTransverse pw order prec l l' idx idx')
    (high : acc ≤ prec) :
    R.compareTrial V U W R.ambientReferenceWidth (R.mode.power * pw) order acc l l' idx idx' := by
  obtain ⟨new, tail, p, du, dw, hu, hw, retain, last, near⟩ := cmp
  exact ⟨new, tail, p, du, dw, hu, hw, retain, last, near.in_width calculus keep high⟩

theorem Comparisons.in_width (calculus : Packages.FormulaPacketClosure source)
    (keep : R.keeps M) {N trial : ℕ → ℕ}
    (cmp : R.Comparisons V R.ambientReferenceTransverse N trial order prec) (high : acc ≤ prec) :
    R.Comparisons V R.ambientReferenceWidth (fun i => R.mode.power * N i)
      (fun i => R.mode.power * trial i) order acc := by
  obtain ⟨ordered, last, each⟩ := cmp
  refine ⟨ordered, last.in_width calculus keep high, ?_⟩
  intro i hi c hc active
  obtain ⟨j, hj, offset, target, before, after, solve⟩ := each i hi c hc active
  refine ⟨j, hj, offset, target, before.in_width calculus keep high, after.in_width calculus keep high, ?_⟩
  intro l q d b v idx read
  obtain ⟨l', d', b', idx', entry, test⟩ := solve l q d b v idx read
  exact ⟨l', d', b', idx', entry, test.in_width calculus keep high⟩

#print axioms CloseOn.in_width
#print axioms compareAt.in_width
#print axioms compareTrial.in_width
#print axioms Comparisons.in_width

end LiftRequest
end Hilbert16.CleanRoom

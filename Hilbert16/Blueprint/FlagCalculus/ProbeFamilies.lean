import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.JoinDecay
import Hilbert16.CleanRoom.Calculus.SolvedBackgroundDomains
noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

namespace Packages

end Packages

/-- Values of two representatives of the same lifted function coincide
at the same independent input. -/
theorem RepresentativeAt.value_eq_of_eq {s : ℕ} {g : LiftedFunction Tag s}
    {l l' : Tag} {x x' : ComplexSpace s} (r : RepresentativeAt g l x)
    (r' : RepresentativeAt g l' x') (lift : l = l') (point : x = x') :
    r.value = r'.value := by
  cases point
  cases lift
  exact g.overlap r.representative r'.representative
    (r.same_lift.trans r'.same_lift.symm) ⟨r.contains, r'.contains⟩

/-- Transporting a representative along equality of lifted functions
preserves its value at the unchanged independent input. -/
theorem RepresentativeAt.value_cast_function {s : ℕ} {g g' : LiftedFunction Tag s}
    {l : Tag} {x : ComplexSpace s} (eqn : g = g') (r : RepresentativeAt g l x) :
    (eqn ▸ r : RepresentativeAt g' l x).value = r.value := by
  cases eqn
  rfl

/-- Exact evaluation of the finite-chain normalization at an actual real
target. No convergence estimate or equality of unrelated witnesses enters
this representative comparison. -/
theorem FirstLeafIsolation.normalized_at_target {V : PacketPathSupply C D}
    {ν : Retest.FlagExponent m} {h : V.History} (I : FirstLeafIsolation V ν h)
    {R : PacketRequest m n k b} (T : PacketTargets C R) (q : ℕ) (z : ℂ)
    (input : I.terminal.next.test.input z = fun j => (T.point q j : ℂ))
    (lift : ((I.terminal.next.evaluation ()).lift true C.firstBand) = T.lift q)
    (inner : z ∈ coupledInterior I.terminal.next.test.geometry true
      C.firstBand (packetLastBand C))
    (domain : z ∈ terminalCoupledDomain I.terminal.narrowing.geometry true (packetLastBand C)) :
    I.terminal.value true z = T.normalizedValue ν q := by
  have band : T.firstBand = C.firstBand := by
    apply Fin.ext
    rw [T.firstBand_zero, C.firstBand_zero]
  let r : RepresentativeAt C.central
      ((I.terminal.next.evaluation ()).lift true C.firstBand) (I.terminal.next.test.input z) := by
    rw [input, lift]
    exact T.central q
  let L : ∀ j, RepresentativeAt (C.logarithm true C.firstBand j)
      ((I.terminal.next.evaluation ()).lift true C.firstBand) (I.terminal.next.test.input z) := by
    intro j
    rw [input, lift, ← band]
    exact T.logarithm q j
  have hr : r.value = (T.central q).value :=
    RepresentativeAt.value_eq_of_eq r (T.central q) lift input
  have hL : ∀ j, (L j).value = (T.logarithm q j).value := by
    intro j
    let eqn : C.logarithm true T.firstBand j = C.logarithm true C.firstBand j :=
      congrArg (fun node => C.logarithm true node j) band
    let L' : RepresentativeAt (C.logarithm true C.firstBand j) (T.lift q)
        (fun i => (T.point q i : ℂ)) := eqn ▸ T.logarithm q j
    have heq := RepresentativeAt.value_eq_of_eq (L j) L' lift input
    exact heq.trans (RepresentativeAt.value_cast_function eqn (T.logarithm q j))
  rw [I.normalization true z inner domain r L]
  simp only [PacketTargets.normalizedValue, PacketTargets.actualValue, hr, hL]

end Hilbert16.Blueprint

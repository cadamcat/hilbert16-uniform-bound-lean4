import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Targets
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-!
# Regimes, targets and anchor tests under an affine ordinary change

Old real anchor sequences, regime witnesses and targets correspond to new ones
by the inverse change, and new targets to old ones by the change. Independent
anchor tests through old targets are carried to the new targets.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
  (L : Space n ≃L[ℝ] Space n)

theorem affinePacketInput_right_inv (x : Space (n + k)) :
    affinePacketInput k b c L (affinePacketInput k c b L.symm x) = x := by
  have h : (fun j => (affinePacketInput k b c L (affinePacketInput k c b L.symm x) j : ℂ)) =
      fun j => (x j : ℂ) := by
    rw [← complexAffinePacketInput_real, ← complexAffinePacketInput_real,
      complexAffinePacketInput_right_inv]
  funext j
  exact_mod_cast congrFun h j

theorem complexAffinePacketInput_injective {x y : ComplexSpace (n + k)}
    (h : complexAffinePacketInput k b c L x = complexAffinePacketInput k b c L y) : x = y := by
  rw [← complexAffinePacketInput_left_inv b c L x, h, complexAffinePacketInput_left_inv]

/-- Move a representative along an equality of points. -/
def moveRep {d : ℕ} {g : LiftedFunction Tag d} {lift : Tag} {x y : ComplexSpace d} (h : x = y)
    (r : RepresentativeAt g lift x) : RepresentativeAt g lift y where
  representative := r.representative
  contains := h ▸ r.contains
  same_lift := r.same_lift

theorem moveRep_value {d : ℕ} {g : LiftedFunction Tag d} {lift : Tag} {x y : ComplexSpace d}
    (h : x = y) (r : RepresentativeAt g lift x) : (moveRep h r).value = r.value := by
  subst h; rfl

variable {C : PacketCore Tag F n b}

/-- A real point carried by the inverse change. -/
theorem realPoint_eq (x : Space (n + k)) :
    (fun j => (x j : ℂ)) =
      fun j => (affinePacketInput k b c L (affinePacketInput k c b L.symm x) j : ℂ) := by
  rw [affinePacketInput_right_inv]

/-- An old representative at a real point gives a new representative at the
inversely carried point. -/
def pushRep {f : LiftedFunction Tag (n + k)} {lift : Tag} {x : Space (n + k)}
    (r : RepresentativeAt f lift (fun j => (x j : ℂ))) :
    RepresentativeAt (affinePull b c L f) lift
      (fun j => (affinePacketInput k c b L.symm x j : ℂ)) :=
  affineRepresentativeAt (moveRep (realPoint_eq b c L x) r)

theorem pushRep_value {f : LiftedFunction Tag (n + k)} {lift : Tag} {x : Space (n + k)}
    (r : RepresentativeAt f lift (fun j => (x j : ℂ))) : (pushRep b c L r).value = r.value := by
  rw [pushRep, affineRepresentativeAt_value, moveRep_value]

theorem realLogarithm_value_congr {x y : Space (n + k)} (h : x = y) (hx : x ∈ C.realDomain)
    (hy : y ∈ C.realDomain) (i : Fin m) :
    (C.realLogarithm x hx i).value = (C.realLogarithm y hy i).value := by
  subst h; rfl

theorem realBackground_value_congr {x y : Space (n + k)} (h : x = y) (hx : x ∈ C.realDomain)
    (hy : y ∈ C.realDomain) (i : Fin m) :
    (C.realBackground x hx i).value = (C.realBackground y hy i).value := by
  subst h; rfl

/-- An old regime witness gives a new one along the inversely carried points. -/
def pushRegime (A : PacketRegimeWitness C) : PacketRegimeWitness (affineCore b c L C) where
  point q := affinePacketInput k c b L.symm (A.point q)
  admissible q := by
    change affinePacketInput k b c L (affinePacketInput k c b L.symm (A.point q)) ∈ C.realDomain
    rw [affinePacketInput_right_inv]
    exact A.admissible q
  ordinary_converges := by
    have hcont := (affineOrdinaryMap_continuous c b L.symm).tendsto b
    rw [affineOrdinaryMap_base] at hcont
    refine (hcont.comp A.ordinary_converges).congr fun q => ?_
    exact (affinePacketInput_ordinary_block (b := c) (c := b) (L := L.symm) (A.point q)).symm
  flag := A.flag
  flag_saturated := A.flag_saturated
  flag_scale q i := by
    rw [A.flag_scale q i]
    change _ = Real.exp (affineRepresentativeAt (C.realLogarithm _ _ i)).value.re
    rw [affineRepresentativeAt_value]
    exact congrArg (fun v : ℂ => Real.exp v.re)
      (realLogarithm_value_congr b (affinePacketInput_right_inv b c L (A.point q)).symm _ _ i)
  flag_background q i := by
    rw [A.flag_background q i]
    change _ = (affineRepresentativeAt (C.realBackground _ _ i)).value.re
    rw [affineRepresentativeAt_value]
    exact congrArg (fun v : ℂ => v.re)
      (realBackground_value_congr b (affinePacketInput_right_inv b c L (A.point q)).symm _ _ i)

theorem pushRegime_point (A : PacketRegimeWitness C) (q : ℕ) :
    affinePacketInput k b c L ((pushRegime b c L A).point q) = A.point q :=
  affinePacketInput_right_inv b c L (A.point q)

/-- Old targets give new targets along the inversely carried points. -/
def pushTargets {W : PacketRequest m n k b} (T : PacketTargets C W) :
    PacketTargets (affineCore b c L C) (pullRequest b c L W) where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point q := affinePacketInput k c b L.symm (T.point q)
  point_admissible q := by
    change affinePacketInput k b c L (affinePacketInput k c b L.symm (T.point q)) ∈ C.realDomain
    rw [affinePacketInput_right_inv]
    exact T.point_admissible q
  lift := T.lift
  lift_real q := by
    change T.lift q = C.realLift (affinePacketInput k b c L (affinePacketInput k c b L.symm _))
    rw [affinePacketInput_right_inv]
    exact T.lift_real q
  central q := pushRep b c L (T.central q)
  logarithm q i := pushRep b c L (T.logarithm q i)
  background q i := pushRep b c L (T.background q i)
  logarithm_real q i :=
    (congrArg Complex.im (pushRep_value b c L (T.logarithm q i))).trans (T.logarithm_real q i)
  background_real q i :=
    (congrArg Complex.im (pushRep_value b c L (T.background q i))).trans (T.background_real q i)
  ordinary_range q := by
    change complexAffineOrdinary b c L _ ∈ W.ordinary.smaller
    have h := T.ordinary_range q
    have hreal : complexAffineOrdinary b c L
        (fun j => (affinePacketInput k c b L.symm (T.point q) (Fin.castAdd k j) : ℂ)) =
        fun j => (T.point q (Fin.castAdd k j) : ℂ) := by
      have := complexAffineOrdinary_real b c L
        (fun j => affinePacketInput k c b L.symm (T.point q) (Fin.castAdd k j))
      rw [this, ← affinePacketInput_ordinary_block, affinePacketInput_right_inv]
    rw [hreal]
    exact h
  flag := T.flag
  flag_saturated := T.flag_saturated
  flag_scale q i := (T.flag_scale q i).trans
    (congrArg (fun v : ℂ => Real.exp v.re) (pushRep_value b c L (T.logarithm q i)).symm)
  flag_background q i := (T.flag_background q i).trans
    (congrArg Complex.re (pushRep_value b c L (T.background q i)).symm)

theorem pull_smaller_affine {W : PacketRequest m n k b} (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈ (pullRequest b c L W).ordinary.smaller) :
    (fun j => (affineOrdinaryMap b c L t j : ℂ)) ∈ W.ordinary.smaller := by
  change complexAffineOrdinary b c L (fun j => (t j : ℂ)) ∈ W.ordinary.smaller at ht
  rwa [complexAffineOrdinary_real] at ht

/-- Anchor tests through the old targets of new targets, carried to the new targets. -/
def pullAnchorTests (P : AffineDatumSource Tag F n b) {W : PacketRequest m n k b}
    {expressions : List (RateExpression m)}
    {T : PacketTargets (affineCore b c L P.core) (pullRequest b c L W)}
    (I : IndependentAnchorTests (affineTargets c L P (pull_smaller_affine b c L) T) expressions) :
    IndependentAnchorTests T expressions :=
  have hb : T.firstBand = P.core.firstBand :=
    Fin.ext (T.firstBand_zero.trans P.core.firstBand_zero.symm)
  { subsequence := I.subsequence
    strictMono := I.strictMono
    family := pullControlled b c L I.family
    evaluation q := pullEvaluation b c L (I.evaluation q)
    comparisons := I.comparisons
    coverage := I.coverage
    anchor_input := by
      intro q
      apply complexAffinePacketInput_injective b c L
      exact (pullPacketTest_input b c L (I.family.test q) _).trans
        ((I.anchor_input q).trans (complexAffinePacketInput_real b c L _).symm)
    anchor_room := by
      intro q sign
      rw [hb]
      exact I.anchor_room q sign
    anchor_lift := by
      intro q sign
      rw [hb]
      exact I.anchor_lift q sign
    anchors_far := I.anchors_far
    threshold_clockFree := I.threshold_clockFree }

/-- Carried tests of equal requests are heterogeneously equal when the old ones are. -/
theorem heq_pullPacketTest {R R' : PacketRequest m n k b} (hR : R = R') {T : PacketTest F n b R}
    {T' : PacketTest F n b R'} (h : HEq T T') :
    HEq (pullPacketTest b c L T) (pullPacketTest b c L T') := by
  subst hR
  cases eq_of_heq h
  rfl

end Hilbert16.OrdinaryPacketPackages

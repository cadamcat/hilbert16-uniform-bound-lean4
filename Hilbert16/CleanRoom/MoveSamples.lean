import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveCoverage
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
/-! # The real flag of an exact change of ordinary variables -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}

/-- Pull the value back on an actual pair of independent points
with matching real lifts. Source: `04-calculus.tex:95–109`. -/
theorem Stage.localPullback.value
    {π : ComplexSpace (l + k) → ComplexSpace (n + k)}
    {old : LiftedFunction Tag (n + k)} {new : LiftedFunction Tag (l + k)}
    (p : Stage.localPullback π old new)
    {t u : Tag} {x : ComplexSpace (n + k)} {y : ComplexSpace (l + k)}
    (s : RepresentativeAt old t x) (r : RepresentativeAt new u y)
    (point : π y = x) (mark : u = t) : r.value = s.value := by
  subst x t
  obtain ⟨q,eq⟩ := p.2 u y s
  exact (r.same_germ q).self_of_nhds.trans eq.self_of_nhds

namespace Move

variable (M : Move b c) (Y : Fin (d + 1) → RealPacketField Tag F n b)
  (ok : (M.calculate Y).isSome)

theorem real_input (x : Space (l + k)) :
    M.complexInput k (fun j => (x j : ℂ)) = fun j => (M.input k x j : ℂ) := by
  cases M with
  | affine b c L => exact complexAffinePacketInput_real b c L x
  | passive => rfl
  | «section» n =>
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · induction i using Fin.lastCases with
      | last => simp [complexInput,input,insert]
      | cast => simp [complexInput,input,insert]
    · simp [complexInput,input,insert]

theorem real_background (ok : (M.calculate Y).isSome)
    (x : Space (l + k)) (hx : x ∈ (M.slots Y ok 0).core.realDomain) (i : Fin m) :
    (M.slots Y ok 0).core.realBackgroundFunction x i =
      (Y 0).core.realBackgroundFunction (M.input k x) i := by
  let Z := (M.slots Y ok 0).core
  have inside := (M.actual Y ok 0 hx).1
  have same : (Y 0).core.firstBand = Z.firstBand :=
    Fin.ext ((Y 0).core.firstBand_zero.trans Z.firstBand_zero.symm)
  have pull := M.background_pullback Y ok 0 true (Y 0).core.firstBand i
  rw [same] at pull
  let old := (Y 0).core.realBackground _ inside i
  have compatible : Z.realLift x = (Y 0).core.realLift (M.input k x) :=
    congrFun (((M.calculate Y).get ok).property.2 0).2.2.2.1 x
  have pull' : Stage.localPullback (M.complexInput k)
      ((Y 0).core.background true (Y 0).core.firstBand i)
      (Z.background true Z.firstBand i) := by
    rw [same]
    exact pull
  have value := pull'.value old (Z.realBackground x hx i) (M.real_input x) compatible
  apply Complex.ofReal_injective
  exact (Z.realBackground_identity x hx i).symm.trans
    (value.trans ((Y 0).core.realBackground_identity _ inside i))

/-- If the new samples project to the old ones, then the original
flag itself certifies the regime at every sample, with no change
of the independently specified passive coordinates.
Source: `04-calculus.tex:1109–1135`, `05-elimination.tex:48–58`. -/
theorem regime_at_hits (ok : (M.calculate Y).isSome) (B : PacketRegimeWitness (Y 0).core)
    (x : ℕ → Space (l + k))
    (hit : ∀ a, M.input k (x a) = B.point a)
    (ord : Tendsto (fun a i => x a (Fin.castAdd k i)) atTop (𝓝 c)) :
    RegimeAt (M.slots Y ok 0).core x := by
  have step := ((M.calculate Y).get ok).property.2 0
  have inside (a) : x a ∈ (M.slots Y ok 0).core.realDomain :=
    (step.2.1 _).mpr ((hit a).symm ▸ B.admissible a)
  refine ⟨⟨x,inside,ord,B.flag,B.flag_saturated,?_,?_⟩,rfl⟩
  · intro a i
    rw [← (M.slots Y ok 0).core.realScale_identity]
    have eq : (M.slots Y ok 0).core.realScaleFunction (x a) = (Y 0).scale (B.point a) :=
      (step.2.2.1 _ (inside a)).2.trans (congrArg (Y 0).scale (hit a))
    rw [eq,RealPacketField.scale,dite_eq_left (B.admissible a)]
    exact B.flag_scale _ _
  · intro a i
    rw [(M.slots Y ok 0).core.realBackground_identity, Complex.ofReal_re,
      M.real_background Y ok _ (inside a),hit]
    have h := B.flag_background a i
    rw [(Y 0).core.realBackground_identity,Complex.ofReal_re] at h
    exact h

#print axioms regime_at_hits

end Move
end Hilbert16.CleanRoom

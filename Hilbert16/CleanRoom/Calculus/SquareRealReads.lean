import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.CleanRoom.Calculus.RealPathInput
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RealRays
import Hilbert16.CleanRoom.Calculus.LeftSlackTwoPath
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.RateFamily
/-! # The real square equation at far real points

The angular laws of the old equations bound the real derivatives of the square equation at every far
real point of a family of strip tests. The unknown coordinates of the point are ordinary coordinates
of the old chart. One common threshold serves all equations and all derivatives of a finite order,
and the value of the equation is close to its limiting value.
Source: `04-calculus.tex:46–77,197–241,540–605,675–687`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.ImplicitRoots Hilbert16.TerminalModels
open scoped Topology ContDiff

section Rays

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {gap : ℝ}

/-- The points of a served ray beyond a common threshold of the given family are targets of the served
family. Source: `04-calculus.tex:46–77`. -/
theorem RealRays.targets {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far : RateThreshold m}
    (S : RealRays C mark W A O far gap) {late : RateThreshold m} (common : CommonFar S.actual late) :
    ∃ late' : RateThreshold m, CommonFar A late' ∧ ∀ a, late'.Ready (A.test a.member).path a.time →
      ForwardTarget S.actual late a (a.time : ℂ) := by
  classical
  have ownCommon : CommonFar S.actual ⟨S.actual.threshold.comparisons.filter
      (fun e => decide (RateGapExpression e.1))⟩ :=
    fun e he => of_decide_eq_true (List.mem_filter.mp he).2
  obtain ⟨late', commonLate', pays⟩ := S.levels _ (common.append ownCommon)
  refine ⟨late', commonLate', fun a ready => ?_⟩
  obtain ⟨here, own⟩ := (RateThreshold.ready_append late _).mp (pays a ready)
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.ofReal_re]
    exact (S.actual.test a).geometry_backstep.symm.le.trans (S.before a).le
  · rw [Complex.ofReal_re]
    exact fun e he shape => own e (List.mem_filter.mpr ⟨he, decide_eq_true shape⟩)
  · rw [Complex.ofReal_re]
    exact here

/-- The free logarithms of a served ray are those of the given member. -/
theorem RealRays.free_reference {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b₁ R₁ ι} {O : StripTests n b ι} {far : RateThreshold m}
    (S : RealRays C mark W A O far gap) (a : RealPoint C A O far gap) (l : Fin k) :
    (S.actual.test a).path.referenceLog (F.freeNode l) a.time =
      (A.test a.member).path.referenceLog (F.freeNode l) a.time := by
  have here : (S.actual.test a).path.start < a.time :=
    (S.actual.test a).geometry.path_start.trans_lt (S.before a)
  have there : (A.test a.member).path.start < a.time :=
    ((A.test a.member).path_backstep.trans a.cut).trans_lt a.before
  rw [FreePath.free_agreement _ l _ here, FreePath.free_agreement _ l _ there, S.free_log]

end Rays

variable {Tag T₀ : Type} {m n n₀ k q : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

end Hilbert16.CleanRoom

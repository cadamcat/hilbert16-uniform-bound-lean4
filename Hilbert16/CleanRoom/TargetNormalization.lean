import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Division
import Hilbert16.EliminationCenterPackages.Pending.FlagMonomialDecay
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.PositivePackets.Pending.FixedOrdinaryRegimeTargets
import Hilbert16.Retest.PrefixSupport
/-! # The real determination and normalization at actual targets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {R : PacketRequest m n k b}

namespace Target

/-- The selected real logarithms realize the exact old triangular
relations with the current backgrounds. Source: `02-flags.tex:25–49`,
`04-calculus.tex:141–158`. -/
theorem dependent (C : PacketCore T F n b) (x : Space (n + k))
    (hx : x ∈ C.realDomain) (i : Fin m) (dep : i ∉ range F.freeNode) :
    Real.log (C.realScaleFunction x i) =
      ∑ j, F.coefficient i j * C.realScaleFunction x j + C.realBackgroundFunction x i := by
  have law := (C.flag_identity true C.firstBand (C.realLift x)
    (fun j => (x j : ℂ)) (C.realLogarithm x hx) (C.realBackground x hx)).2 i dep
  have real := congrArg Complex.re law
  simpa [C.realScale_identity x hx, C.real_logarithm_values x hx,
    C.realBackground_identity x hx, Complex.exp_re, Complex.mul_re] using real

theorem independent (C : PacketCore T F n b) (x : Space (n + k))
    (hx : x ∈ C.realDomain) (j : Fin k) :
    C.realScaleFunction x (F.freeNode j) = x (Fin.natAdd n j) :=
  (C.realScale_identity x hx _).trans (packet_real_free_scale C hx j)

/-- Test the original independent free values at each ordinary
point of a fixed neighborhood. Only the subsequence depends on
the point. Source: `04-calculus.tex:561–586,607–615`. -/
theorem nearby (C : PacketCore T F n b) (A : PacketRegimeWitness C)
    (R : PacketRequest m n k b) :
    ∀ᶠ t in 𝓝 b, ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ Q : PacketTargets C R,
      ∀ a, Q.point a = Fin.append t (packetFreeInput (A.point (s a))) := by
  have inside := C.ordinaryDomain_open.mem_nhds C.ordinary_contains
  have continuous : Continuous (fun t : Space n => fun j => (t j : ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have room := (continuous.tendsto b).eventually
    (R.ordinary.smaller_open.mem_nhds R.ordinary.contains_germ)
  filter_upwards [inside,room] with t ht hr
  exact Hilbert16.PositivePackets.exists_fixed_ordinary_regime_targets C A
    (independent C) (dependent C) R t ht hr

variable (Q : PacketTargets P.core R)

theorem actual (a : ℕ) : Q.actualValue a = (P.value (Q.point a) : ℂ) := by
  let v := P.core.realCentral (Q.point a) (Q.point_admissible a)
  have mark : P.core.central.tag (Q.central a).representative = P.core.central.tag v.representative :=
    (Q.central a).same_lift.trans ((Q.lift_real a).trans v.same_lift.symm)
  exact (P.core.central.overlap (Q.central a).representative v.representative mark
    ⟨(Q.central a).contains,v.contains⟩).trans (P.actual _ (Q.point_admissible a))

/-- The exponential multiplying the actual value uses the real
scales of the very target, on both sides of the comparison.
Source: `03-separation.tex:228–253`, `04-calculus.tex:607–615`. -/
theorem normalized (ν : Retest.FlagExponent m) (a : ℕ) :
    Q.normalizedValue ν a =
      ((Real.exp (∑ j, exponentCoordinates m ν j * Q.flag.scale a j) * P.value (Q.point a) : ℝ) :
        ℂ) := by
  have real (j : Fin m) : Complex.exp (Q.logarithm a j).value = (Q.flag.scale a j : ℂ) := by
    have eq : (Q.logarithm a j).value = ((Q.logarithm a j).value.re : ℂ) :=
      Complex.ext rfl (by simpa using Q.logarithm_real a j)
    rw [eq, ← Complex.ofReal_exp, Q.flag_scale]
  rw [PacketTargets.normalizedValue, actual (P := P) Q, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_sum]
  simp only [real, Complex.ofReal_mul]

theorem normalized_real (ν : Retest.FlagExponent m) (a : ℕ) :
    (Q.normalizedValue ν a).im = 0 := by
  rw [normalized (P := P) Q, Complex.ofReal_im]

#print axioms nearby
#print axioms dependent
#print axioms normalized_real

end Target
end Hilbert16.CleanRoom

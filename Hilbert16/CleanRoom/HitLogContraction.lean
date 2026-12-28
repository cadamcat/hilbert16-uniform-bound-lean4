import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HitLogRoom
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WidthContraction
/-! # The transverse distance on the ordinary hit ball

Compare the physical transverse slot with its defining width at
the center. The width feedback contracts the full displacement
at common free inputs. The other coordinates have smaller error
than the prescribed transverse scale.
Source: `05-elimination.tex:120–135,233–245,283–302,319–332,345–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E : Endpoint source}
  {w : ℕ → ℝ} (h : I.Earlier E)

private theorem contract_dist {d u r a w : ℝ} (positive : 0 < w)
    (bound : |u| < |a| + 1) (lower : d ≤ max w |r|)
    (feedback : dist (w * u) r ≤ d / 2) : d < 2 * (|a| + 1) * w := by
  rcases le_max_iff.mp lower with h | h
  · nlinarith [abs_nonneg a]
  have estimate := abs_sub_abs_le_abs_sub r (w * u)
  rw [abs_mul, abs_of_pos positive, abs_sub_comm, ← Real.dist_eq] at estimate
  nlinarith [mul_lt_mul_of_pos_left bound positive]

theorem ordinaryBall_of_equation (calculus : Packages.FormulaPacketClosure source)
    {v : StageWidth I} (reg : v.Regular I) {power : ℕ} (hp : 0 < power)
    {x : ℕ → Space (I.n + I.k)} {σ s : ℕ → ℕ} {u : ℕ → ℝ} {a : ℝ}
    (tr : Tracks I.anchors.point I.b x σ)
    (inside : ∀ᶠ i in atTop, x i ∈ I.field.core.realDomain)
    (free : ∀ᶠ i in atTop, (I.inputAt E h ∘ E.anchors.point ∘ s) i ∈ frozenSlice id x i)
    (near : Tendsto (fun i => I.inputAt E h (E.anchors.point (s i)) - x i) atTop (𝓝 0))
    (limit : Tendsto u atTop (𝓝 a))
    (positive : ∀ᶠ i in atTop, 0 < w (s i))
    (scale : ∀ i, v.current I (I.inputAt E h (E.anchors.point i)) ^ power = w i)
    (j : Fin (I.n + I.k))
    (equation : ∀ᶠ i in atTop, x i j = v.current I (x i) ^ power * u i)
    (lower : ∀ᶠ i in atTop, dist (I.inputAt E h (E.anchors.point (s i))) (x i) ≤
      max (w (s i)) |x i j|) :
    ∀ᶠ i in atTop, x i ∈ h.ordinaryBall w (2 * (|a| + 1)) (s i) := by
  have move := reg.contract calculus hp tr inside free near limit
  filter_upwards [move, free, positive, equation, lower,
    limit.abs.eventually (gt_mem_nhds (lt_add_one |a|))] with i hi hf hw he hl hu
  refine ⟨mem_ball.mpr ?_, fun l => (hf l).symm⟩
  simp only [Function.comp_apply, scale, ← he] at hi
  rw [dist_comm, pow_one]
  exact contract_dist hw hu hl hi

#print axioms ordinaryBall_of_equation

end Hilbert16.CleanRoom.Endpoint.Earlier

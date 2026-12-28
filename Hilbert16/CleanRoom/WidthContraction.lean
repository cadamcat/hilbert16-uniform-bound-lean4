import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TransportWidth
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthFormation
/-! # Contraction of the transverse equation at a calibrated parameter

Every prescribed positive power of the regular width remains strict.
Multiply its small derivative by any converging sequence of parameters.
The factor one half then holds on a tail at the common free inputs.
Source: `05-elimination.tex:120–135,283–302,345–352,389–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I : Endpoint source}
  {x y : ℕ → Space (I.n + I.k)} {s : ℕ → ℕ} {v : StageWidth I} {power : ℕ}

theorem Width.Regular.contract (calculus : Packages.FormulaPacketClosure source)
    (reg : v.Regular I) (hp : 0 < power)
    (tr : Tracks I.anchors.point I.b x s)
    (inside : ∀ᶠ i in atTop, x i ∈ I.field.core.realDomain)
    (free : ∀ᶠ i in atTop, y i ∈ frozenSlice id x i)
    (near : Tendsto (fun i => y i - x i) atTop (𝓝 0))
    {u : ℕ → ℝ} {a : ℝ} (limit : Tendsto u atTop (𝓝 a)) :
    ∀ᶠ i in atTop, dist (v.current I (y i) ^ power * u i) (v.current I (x i) ^ power * u i) ≤
      dist (y i) (x i) / 2 := by
  obtain ⟨p, rfl⟩ : ∃ p, power = p + 1 := ⟨power - 1, by omega⟩
  let f := v.formula.pow (p + 1)
  have wf : Stage.wellFormed I.slots I.anchors f :=
    PacketFormula.admissible_pow _ reg.admissible _
  obtain ⟨ok, _, _⟩ := (calculus.1 I).1 f wf
  have strict : PacketFormula.StrictArray ((I.history.packet f).get ok) :=
    reg.strict_power p (Option.some_get ok).symm
  have value (z) : I.history.value f z = v.current I z ^ (p + 1) :=
    PacketFormula.eval_power _ _ _ _ _
  let ε := 1 / (2 * (|a| + 1))
  have small := I.history.strict_segment f ok strict tr inside free near
    (by unfold ε; positivity : 0 < ε)
  filter_upwards [small, limit.abs.eventually (gt_mem_nhds (lt_add_one |a|))] with i hi hu
  rw [value, value] at hi
  rw [Real.dist_eq, ← sub_mul, abs_mul, ← Real.dist_eq]
  refine (mul_le_mul hi (le_of_lt hu) (abs_nonneg _) (by unfold ε; positivity)).trans_eq ?_
  unfold ε
  field_simp

#print axioms Width.Regular.contract

end Hilbert16.CleanRoom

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
import Hilbert16.CleanRoom.WidthContraction
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthFormation
/-! # The width derivative at tracking inputs

Both the transverse input and all records are differentiated
before the placements are composed with the width. The strict
power gives a small derivative in every one of these variables.
Source: `05-elimination.tex:120–135,283–302,345–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Width

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I : Endpoint source}
  {x y : ℕ → Space (I.n + I.k)} {s : ℕ → ℕ} {v : StageWidth I} {power : ℕ}

theorem Regular.derivative_segment (calculus : Packages.FormulaPacketClosure source)
    (reg : v.Regular I) (hp : 0 < power)
    (tr : Tracks I.anchors.point I.b x s)
    (inside : ∀ᶠ i in atTop, x i ∈ I.field.core.realDomain)
    (free : ∀ᶠ i in atTop, y i ∈ frozenSlice id x i)
    (near : Tendsto (fun i => y i - x i) atTop (𝓝 0)) {ε : ℝ} (pos : 0 < ε) :
    let f := fun z => v.current I z ^ power
    ∀ᶠ i in atTop, AnalyticAt ℝ f (x i) ∧ ‖fderiv ℝ f (x i)‖ ≤ ε ∧
      dist (f (y i)) (f (x i)) ≤ ε * dist (y i) (x i) := by
  obtain ⟨p, rfl⟩ : ∃ p, power = p + 1 := ⟨power - 1, by omega⟩
  let f := v.formula.pow (p + 1)
  have wf : Stage.wellFormed I.slots I.anchors f :=
    PacketFormula.admissible_pow _ reg.admissible _
  obtain ⟨ok, _, _⟩ := (calculus.1 I).1 f wf
  have strict : PacketFormula.StrictArray ((I.history.packet f).get ok) :=
    reg.strict_power p (Option.some_get ok).symm
  have value : I.history.value f = fun z => v.current I z ^ (p + 1) :=
    funext fun _ => PacketFormula.eval_power _ _ _ _ _
  have small := I.history.strict_derivative_segment f ok strict tr inside free near pos
  have lipschitz := I.history.strict_segment f ok strict tr inside free near pos
  rw [value] at small lipschitz
  filter_upwards [small, lipschitz] with i hi hl
  obtain ⟨diff, bound⟩ := hi _ (left_mem_segment ℝ _ _)
  exact ⟨diff, bound, hl⟩

#print axioms Regular.derivative_segment

end Hilbert16.CleanRoom.Width

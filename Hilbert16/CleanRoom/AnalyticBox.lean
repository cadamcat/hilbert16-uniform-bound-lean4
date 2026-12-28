import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A common ordinary margin at every analytic evaluation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)

/-- A computed operand which is bounded on the chosen ordinary
box is positive. Its value has the same limit on all saturated
regimes at this germ, even when the operand's free domain shrinks.
Source: `04-calculus.tex:197–205,561–586,607–615`. -/
theorem tendsto_on_regime (f : PacketFormula (d + 1) N M K)
    (ok : (H.packet f).isSome)
    (bounded : PacketFormula.BoundedNear B.point c (H.value f))
    (W : PacketRegimeWitness (Y 0).core) (sign : Bool) :
    Tendsto (fun q => (H.value f (W.point q) : ℂ)) atTop
      (𝓝 ((((H.packet f).get ok).core.coefficient sign 0).value (fun j => (c j : ℂ)))) := by
  let Q := (H.packet f).get ok
  have result := H.packet_result f (Option.some_get ok).symm
  obtain ⟨L⟩ := H.formula_limit f ok (result.2.2.2 bounded)
  rw [zero_representative]
  apply (limit_at_anchors (P := Y 0) (A := W) result.1 L sign).congr'
  filter_upwards [packetRestriction_eventually_mem_regime result.1 W
    (PacketRequest.nonempty M N K c).some] with q hq
  exact congrArg Complex.ofReal (result.2.2.1 hq)

#print axioms tendsto_on_regime

end Hilbert16.CleanRoom.RawStack

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

theorem tendsto_on_regime (f : PacketFormula (d + 1) N M K)
    (ok : (H.packet f).isSome)
    (bounded : PacketFormula.BoundedNear B.point c (H.value f))
    (W : PacketRegimeWitness (Y 0).core) (sign : Bool) :
    Tendsto (fun q => (H.value f (W.point q) : ℂ)) atTop
      (𝓝 ((((H.packet f).get ok).core.coefficient sign 0).value (fun j => (c j : ℂ)))) :=
  (RawStack.start H).tendsto_on_regime f ok bounded W sign

/-- The real argument tuple stays inside a fixed smaller complex
ball on a genuine ordinary box at the old free inputs. All operands
are evaluated there in their own calculated domains.
Source: `04-calculus.tex:206–209,623–652`, `05-elimination.tex:462–493`. -/
theorem analytic_box (fs : Fin s → PacketFormula (d + 1) N M K)
    (ok : ∀ i, (H.packet (fs i)).isSome) (f : ComplexSpace s → ℂ) (U : Set (ComplexSpace s))
    (adm : Stage.wellFormed Y B (.analytic s f U fs)) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ∀ᶠ q in atTop, ∀ t ∈ ball c r,
      let x := Fin.append t (packetFreeInput (B.point q))
      (∀ i, x ∈ ((H.packet (fs i)).get (ok i)).core.realDomain) ∧
        ball (fun i => (H.value (fs i) x : ℂ)) ε ⊆ U := by
  obtain ⟨compat,_,good⟩ := (RawStack.start H).analytic_inputs fs ok f U adm
  unfold Stage.wellFormed at adm
  rw [PacketFormula.Admissible] at adm
  obtain ⟨op,_,_,_,bounded,_⟩ := adm
  let Q := fun i => (H.packet (fs i)).get (ok i)
  let z : ComplexSpace s := fun i => ((Q i).core.coefficient true 0).value (fun j => (c j : ℂ))
  have hz : z ∈ U := good true
  obtain ⟨δ,pos,inside⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hz)
  let values := fun x i => (H.value (fs i) x : ℂ)
  have pay (W : PacketRegimeWitness (Y 0).core) :
      ∀ᶠ q in atTop, (∀ i, W.point q ∈ (Q i).core.realDomain) ∧
        ball (values (W.point q)) (δ/2) ⊆ U := by
    have conv : Tendsto (fun q => values (W.point q)) atTop (𝓝 z) :=
      tendsto_pi_nhds.mpr fun i => H.tendsto_on_regime (fs i) (ok i) (bounded i) W true
    have all (i : Fin s) := packetRestriction_eventually_mem_regime (compat i) W
      (PacketRequest.nonempty M N K c).some
    filter_upwards [Filter.eventually_all.mpr all,
      conv.eventually (ball_mem_nhds _ (half_pos pos))] with q hq near
    refine ⟨hq,fun y hy => inside ?_⟩
    exact mem_ball.mpr ((dist_triangle y (values (W.point q)) z).trans_lt
      ((add_lt_add (mem_ball.mp hy) (mem_ball.mp near)).trans_eq (add_halves δ)))
  obtain ⟨r,hr,box⟩ := ordinary_box B
    (fun x => (∀ i, x ∈ (Q i).core.realDomain) ∧ ball (values x) (δ/2) ⊆ U) pay
  exact ⟨r,δ/2,hr,half_pos pos,box⟩

#print axioms tendsto_on_regime
#print axioms analytic_box

end Hilbert16.CleanRoom.StageHistory

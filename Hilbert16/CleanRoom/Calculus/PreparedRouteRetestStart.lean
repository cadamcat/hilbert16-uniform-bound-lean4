import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRouteRetest
/-! # The initial position of a prepared saturated retest -/

noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

variable (positive : P.Positive)
  (recorded : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
  (ready : PreparedRawReady (@later m n k b) (fun _ : Fin 1 => prepareUniform P source.1.uniform))
  (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount)
  (eligible : FloorPlan.eligible S free) (ok : (Refinement.retest source S free).isSome)
  (retested : PreparedRawReady (@later S.scaleCount S.ordinaryCount S.freeCount S.flag.ordinaryLimit)
    (fun _ : Fin 1 => Refinement.field source S free ok))

/-- The retained ordinary coordinates converge to their original
limiting values. Source: `02-flags.tex:94–130`. -/
theorem prepared_retest_ordinary_limit (j : Fin n) : S.flag.ordinaryLimit (S.retainedOrdinary j) = b j := by
  have limit := tendsto_pi_nhds.mp S.flag.ordinary_converges (S.retainedOrdinary j)
  have old := (tendsto_pi_nhds.mp A.ordinary_converges j).comp S.strictMono.tendsto_atTop
  exact tendsto_nhds_unique (limit.congr fun a => S.retained_values a j) old

/-- Read both signed terminal arrays of the actual test with the
ordinary germ pullback. Source: `04-calculus.tex:1107–1137`. -/
theorem prepared_retest_terminal_germs {Tag' : Type} (C : PacketAtlas T F n b)
    (D : PacketAtlas Tag' S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (terminal : Refinement.Terminal S C D) :
    let L := Refinement.ordinary S
    let pull := ComplexOrdinaryGerm.pullback L (L.analyticAt _) (funext (prepared_retest_ordinary_limit S))
    (∀ side μ, (D.tree.array side).coeff (raiseExponent S.oldNode μ) = pull ((C.tree.array side).coeff μ)) ∧
      ∀ side ν, ν ∉ range (raiseExponent S.oldNode) → (D.tree.array side).coeff ν = 0 := by
  intro L pull
  constructor
  · intro sign μ
    let g := (C.tree.array sign).coeff μ
    apply Subtype.ext
    change ((D.tree.array sign).coeff (raiseExponent S.oldNode μ)).val = (pull g).val
    have pullback : (pull g).val =
        ((Quotient.out g.val ∘ Refinement.ordinary S) : Germ (𝓝 S.flag.ordinaryLimit) ℂ) := by
      let Z := Refinement.ordinary S
      have hit : Z S.flag.ordinaryLimit = b := funext (prepared_retest_ordinary_limit S)
      have tends := Z.continuous.tendsto S.flag.ordinaryLimit
      rw [hit] at tends
      change g.val.compTendsto Z tends = _
      conv_lhs => rw [← Quotient.out_eq g.val]
      exact Germ.coe_compTendsto _ _
    rw [pullback]
    have h := terminal.1 sign (exponentCoordinates m μ)
    dsimp only at h
    have eq := congrArg (fun e : FlagExponent m => (C.tree.array sign).coeff e)
      (exponentOfCoordinates_coordinates m μ)
    exact h.trans (congrArg
      (fun f : ComplexOrdinaryGerm b => ((Quotient.out f.val ∘ Refinement.ordinary S) :
        Germ (𝓝 S.flag.ordinaryLimit) ℂ)) eq)
  · intro sign ν fresh
    obtain ⟨z, outside, nonzero⟩ : ∃ z, z ∉ range S.oldNode ∧ exponentCoordinates S.scaleCount ν z ≠ 0 := by
      by_contra! h
      obtain ⟨μ, hμ⟩ := raiseExponent_of_supported S.oldNode ν h
      exact fresh ⟨μ, hμ⟩
    have h := terminal.2 sign (exponentCoordinates S.scaleCount ν) z outside nonzero
    exact (congrArg (fun e : FlagExponent S.scaleCount => (D.tree.array sign).coeff e)
      (exponentOfCoordinates_coordinates S.scaleCount ν).symm).trans h

section Retested

open Hilbert16.OneRateLayers

variable {C : RealFlagCoordinates F n b} {flag : T = FlagLift F}
  {e : Joint.Presented T C}
  (selected : Joint.PreparedTested (P := P) (A := A) flag e S free)

end Retested

end Hilbert16.CleanRoom.Route

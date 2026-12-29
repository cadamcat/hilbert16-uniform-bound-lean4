import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.CleanRoom.SolveScalarNear
import Hilbert16.CleanRoom.OrdinaryPull
/-! # Regularity of a replayed square system

Use the analytic representatives of the lifted slots themselves. The
first-order comparison at the lifted anchors identifies their base
values and their Jacobian in the unknown block with those of the center
system. This tests regularity before solving on the lifted chart.
Source: `04-calculus.tex:197–220,675–687`, `05-elimination.tex:319–328`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

variable {n n' q : ℕ} {u : Space q} {b : Space n} {b' : Space n'}

/-- The entries of the partial Jacobian are ordinary partials of the
component functions in the final block. -/
theorem solved_jacobian_entry {L : Space (n + q) → Space q}
    (h : AnalyticAt ℝ L (Fin.append b u)) (i j : Fin q) :
    fderiv ℝ (fun x => L (Fin.append b x)) u (Pi.single j 1) i =
      fderiv ℝ (fun z => L z i) (Fin.append b u) (Pi.single (Fin.natAdd n j) 1) := by
  have single : unkIncl n q (Pi.single j 1) = Pi.single (Fin.natAdd n j) 1 := by
    funext l
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · have ne : Fin.castAdd q k ≠ Fin.natAdd n j := by
        intro e
        have := congrArg Fin.val e
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      simp [ne]
    · by_cases eq : k = j <;> simp [eq]
  let p := (ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ)
  have row : fderiv ℝ (fun z => L z i) (Fin.append b u) =
      p.comp (fderiv ℝ L (Fin.append b u)) :=
    (p.hasFDerivAt.comp _ h.differentiableAt.hasFDerivAt).fderiv
  rw [row, fderiv_append_right h.differentiableAt, ContinuousLinearMap.comp_apply, single]
  rfl

namespace StageHistory

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A₀ : PacketRegimeWitness P.core}
  {source : RootCertificate P A₀}
  {TU : Type} {MU KU dU : ℕ} {GU : FlagSignature MU KU}
  {YU : Fin (dU + 1) → RealPacketField TU GU (n + q) (Fin.append b u)}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW KW dW : ℕ} {GW : FlagSignature MW KW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (n' + q) (Fin.append b' u)}
  {BW : PacketRegimeWitness (YW 0).core}

end StageHistory

end Hilbert16.CleanRoom

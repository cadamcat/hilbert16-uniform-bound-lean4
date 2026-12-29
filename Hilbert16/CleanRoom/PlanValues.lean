import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.RealizationPlan
/-! # Evaluation of a floor on the selected extension -/

noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I X V : Endpoint source}
  (R : FloorPlan I)

theorem logUnit_value {d : ℕ} (a : ℝ) (v : Space n)
    (base : Fin d → Space (n + k) → ℝ) (scale : Space (n + k) → Space m)
    (x : Space (n + k)) :
    (PacketFormula.logUnit a v).eval base scale x =
      Real.exp (-(a + ∑ j, v j * x (Fin.castAdd k j))) := by
  simp only [PacketFormula.logUnit, PacketFormula.eval]
  rw [PacketFormula.sum_logInputs v (fun j => (v j : ℂ) * (x (Fin.castAdd k j) : ℂ))
      (fun j zero => by rw [zero, Complex.ofReal_zero, zero_mul]),
    ← Complex.ofReal_re (Real.exp _), Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_add, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]

end Hilbert16.CleanRoom.FloorPlan

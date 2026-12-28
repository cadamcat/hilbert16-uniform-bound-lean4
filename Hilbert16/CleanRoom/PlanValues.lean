import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Evaluation of a floor on the selected extension -/

set_option autoImplicit false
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

/-- At the hit, the exponential and the bounded remainder are
read on the very same selected inputs. Source: `05-elimination.tex:593–605`. -/
theorem current_value {U : Type}
    {Y : Fin (I.d + 1) → RealPacketField U R.extension.signature
      R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
    {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
    (a q : ℕ) (point : B.point a = Refinement.point R.extension q)
    (scale : B.flag.scale a = R.extension.flag.sequence.scale q) :
    R.width.current H.endpoint (B.point a) = R.value q := by
  have eq : (Y 0).scale (B.point a) = R.extension.flag.sequence.scale q := by
    rw [← scale]
    funext j
    rw [RealPacketField.scale, dite_eq_left (B.admissible a)]
    exact (B.flag_scale _ j).symm
  have ord (j : Fin R.extension.ordinaryCount) :
      B.point a (Fin.castAdd R.extension.freeCount j) = R.extension.flag.ordinary q j := by
    rw [point]
    exact Fin.append_left _ _ j
  change R.width.formula.eval (fun i => (Y i).value) (Y 0).scale (B.point a) = _
  simp only [Width.formula, PacketFormula.eval, eq]
  unfold value
  refine congrArg (· * _) ?_
  unfold width unit
  split
  · rfl
  · simp only [logUnit_value, ord]

/-- At the selected clock the logarithmic comparison is the original
numerical one. Source: `05-elimination.tex:593–605,636–649`. -/
theorem realized_tail {B : Segment X I V} {δ : NumericalWidth}
    (h : R.Realizes B δ) {s : ℕ → ℕ} (strict : StrictMono s) :
    Tendsto (R.value ∘ s) atTop (𝓝 0) ∧
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ a in atTop,
      let M := |Real.log (δ.value (B.clock (R.extension.subsequence (s a))))|
      0 < R.value (s a) ∧ R.value (s a) ≤ 1 ∧ c * M ≤ |Real.log (R.value (s a))| ∧
        |Real.log (R.value (s a))| ≤ K * M := by
  obtain ⟨lim,c,K,hc,hK,hcomp⟩ := h
  refine ⟨lim.comp strict.tendsto_atTop, c, K, hc, hK, ?_⟩
  filter_upwards [strict.tendsto_atTop.eventually hcomp,
    strict.tendsto_atTop.eventually (lim.eventually (gt_mem_nhds zero_lt_one))] with a ha small
  exact ⟨R.positive _, le_of_lt small, ha⟩

#print axioms current_value
#print axioms realized_tail

end Hilbert16.CleanRoom.FloorPlan

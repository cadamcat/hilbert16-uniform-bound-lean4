import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticBox
import Hilbert16.CleanRoom.AnalyticInput
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
/-! # Real bounds and limiting values in the ordinary analytic calculus -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  (fs : Fin s → PacketFormula (d + 1) N M K)
  (ok : ∀ i, (H.packet (fs i)).isSome) (f : ComplexSpace s → ℂ) (U : Set (ComplexSpace s))
  (adm : Stage.wellFormed Y B (.analytic s f U fs))

include adm in
theorem analytic_value_limit (W : PacketRegimeWitness (Y 0).core) (sign : Bool) :
    let z := fun i => (((H.packet (fs i)).get (ok i)).core.coefficient sign 0).value
      (fun j => (c j : ℂ))
    Tendsto (fun q => (H.value (.analytic s f U fs) (W.point q) : ℂ)) atTop (𝓝 (f z)) := by
  intro z
  have inside : z ∈ U := (H.analytic_inputs fs ok f U adm).2.2 sign
  unfold Stage.wellFormed at adm
  rw [PacketFormula.Admissible] at adm
  obtain ⟨op,analytic,real,_,bounded,_⟩ := adm
  let values := fun q i => (H.value (fs i) (W.point q) : ℂ)
  have conv : Tendsto values atTop (𝓝 z) :=
    tendsto_pi_nhds.mpr fun i => H.tendsto_on_regime (fs i) (ok i) (bounded i) W sign
  refine ((analytic z inside).continuousAt.tendsto.comp conv).congr' ?_
  filter_upwards [conv.eventually (op.mem_nhds inside)] with q hq
  change f (values q) = ((f (values q)).re : ℂ)
  apply Complex.ext
  · exact (Complex.ofReal_re _).symm
  · rw [Complex.ofReal_im]
    exact real _ hq (fun _ => Complex.ofReal_im _)

include ok adm in
/-- Uniform real boundedness is checked on an ordinary ball
before requiring an output packet. It follows from convergence
of the calculated arguments and continuity at their common
limit. Source: `04-calculus.tex:197–209,607–615,623–652`. -/
theorem analytic_bounded :
    PacketFormula.BoundedNear B.point c (H.value (.analytic s f U fs)) := by
  let z := fun i => (((H.packet (fs i)).get (ok i)).core.coefficient true 0).value
    (fun j => (c j : ℂ))
  let bound := ‖f z‖ + 1
  have positive : 0 < bound := by unfold bound; positivity
  have test (W : PacketRegimeWitness (Y 0).core) :
      ∀ᶠ q in atTop, |H.value (.analytic s f U fs) (W.point q)| ≤ bound := by
    have lim := H.analytic_value_limit fs ok f U adm W true
    filter_upwards [lim.norm.eventually (gt_mem_nhds (lt_add_one ‖f z‖))] with q hq
    simpa only [Complex.norm_real,Real.norm_eq_abs] using le_of_lt hq
  obtain ⟨r,hr,tail⟩ := ordinary_box B
    (fun x => |H.value (.analytic s f U fs) x| ≤ bound) test
  exact ⟨r,bound,hr,positive,tail⟩

include ok adm in
theorem analytic_positive (computed : (H.packet (.analytic s f U fs)).isSome) :
    ((H.packet (.analytic s f U fs)).get computed).Positive :=
  (H.packet_result _ (Option.some_get computed).symm).2.2.2 (H.analytic_bounded fs ok f U adm)

#print axioms analytic_value_limit
#print axioms analytic_bounded
#print axioms analytic_positive

end Hilbert16.CleanRoom.RawStack

import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryGrowth
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionInside
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomRestrict
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Limits of the analytic arguments of a stored formula

An admissible formula of a stage history has bounded analytic arguments
whose values converge at the anchors to a point of the domain. With the
formula closure each argument is a positive calculated packet, so it
grows with no loss on the power rooms about the anchors. These are the
limits of the region calculus at the anchors of the history.
Source: `05-elimination.tex:319–332`, `04-calculus.tex:561–615`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A limit of real values is the complexification of a real point. -/
theorem real_limit {s : ℕ} {v : ℕ → Space s} {z : ComplexSpace s}
    (h : Tendsto (fun q l => (v q l : ℂ)) atTop (𝓝 z)) :
    (fun l => (((z l).re : ℝ) : ℂ)) = z ∧ Tendsto v atTop (𝓝 (fun l => (z l).re)) := by
  have hl : ∀ l, Tendsto (fun q => (v q l : ℂ)) atTop (𝓝 (z l)) := tendsto_pi_nhds.mp h
  refine ⟨funext fun l => ?_, tendsto_pi_nhds.mpr fun l => ?_⟩
  · have t := (Complex.continuous_im.tendsto _).comp (hl l)
    have e : (fun q => ((v q l : ℂ)).im) = fun _ => (0 : ℝ) := funext fun q => Complex.ofReal_im _
    simp only [Function.comp_def, e] at t
    have him : (z l).im = 0 := (tendsto_nhds_unique tendsto_const_nhds t).symm
    exact Complex.ext (by simp) (by simp [him])
  · have t := (Complex.continuous_re.tendsto _).comp (hl l)
    simpa only [Function.comp_def, Complex.ofReal_re] using t

namespace StageHistory

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

/-- The analytic arguments of a well-formed formula converge at the anchors
to real points of their domains and grow with no loss on the rooms. -/
theorem limitsIn_of_wellFormed (H : StageHistory source Y B)
    (closure : ∀ g : PacketFormula (d + 1) N M K, Stage.wellFormed Y B g → H.Formed g)
    {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space (N + K))}
    (lim : Tendsto ρ atTop (𝓝 0)) (positive : ∀ᶠ a in atTop, 0 < ρ a)
    (unit : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1)
    (room : RoomIn B.point ρ power slice (Y 0).core.realDomain) :
    ∀ f : PacketFormula (d + 1) N M K, Stage.wellFormed Y B f →
      PacketFormula.LimitsIn B.point ρ power slice (fun _ i => (Y i).value) (fun _ => (Y 0).scale) f
  | .base _, _ => trivial
  | .ordinary _, _ => trivial
  | .const _, _ => trivial
  | .monomial _, _ => trivial
  | .add f g, h => ⟨limitsIn_of_wellFormed H closure lim positive unit room f h.1,
      limitsIn_of_wellFormed H closure lim positive unit room g h.2⟩
  | .mul f g, h => ⟨limitsIn_of_wellFormed H closure lim positive unit room f h.1,
      limitsIn_of_wellFormed H closure lim positive unit room g h.2⟩
  | .deriv _ f, h => limitsIn_of_wellFormed H closure lim positive unit room f h
  | .freeDeriv _ f, h => limitsIn_of_wellFormed H closure lim positive unit room f h
  | .analytic s G U args, ⟨hU, hG, _, hargs, bounded, z, hz, hlim⟩ => by
    obtain ⟨hre, hv⟩ := real_limit hlim
    refine ⟨fun l => limitsIn_of_wellFormed H closure lim positive unit room (args l) (hargs l),
      hU, hG, fun l => (z l).re, ?_, hv, fun l => ?_⟩
    · show (fun l => (((z l).re : ℝ) : ℂ)) ∈ U
      rw [hre]
      exact hz
    · obtain ⟨ok, result, -⟩ := closure (args l) (hargs l)
      have pos := result.2.2.2 (bounded l)
      have roomf := RoomIn.of_restriction result.1 B room unit
      exact H.growIn_value (args l) ok pos 1 lim positive slice roomf

end StageHistory

#print axioms real_limit
#print axioms StageHistory.limitsIn_of_wellFormed

end Hilbert16.CleanRoom

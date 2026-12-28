import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
/-! # Horizontal phase bounds on retained response domains -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R S : PacketRequest m n k b}
  {A : ControlledPacketTests F b R ℕ} {B : ControlledPacketTests F b S ℕ}

/-- Restricting the rooms preserves the same uniform horizontal phase
bound when the analytic determinations and real reference logarithms
are retained. The derivatives agree locally on each open new room.
Source: 02-flags.tex:352–364,581–597; 03-separation.tex:91–112,1335–1374. -/
theorem uniformHorizontalPhase_of_restriction (phase : UniformHorizontalPhase A)
    (domains : ∀ q sign j, ((B.test q).geometry.room sign j).domain ⊆ ((A.test q).geometry.room sign j).domain)
    (reference : ∀ q, (B.test q).path.referenceLog = (A.test q).path.referenceLog)
    (log : ∀ q sign j z, z ∈ ((B.test q).geometry.room sign j).domain →
      ((B.test q).geometry.determination sign j).logarithm j z =
        ((A.test q).geometry.determination sign j).logarithm j z) : UniformHorizontalPhase B := by
  obtain ⟨c, U, bound⟩ := phase
  refine ⟨c, U, fun q sign j z inside after => ?_⟩
  have localLog : (fun w => (((B.test q).geometry.determination sign j).logarithm j w).im)
      =ᶠ[𝓝 z] (fun w => (((A.test q).geometry.determination sign j).logarithm j w).im) := by
    filter_upwards [((B.test q).geometry.room sign j).isOpen_domain.mem_nhds inside] with w hw
    exact congrArg Complex.im (log q sign j w hw)
  rw [localLog.fderiv_eq (𝕜 := ℝ), reference q]
  exact bound q sign j z (domains q sign j inside) after

theorem FlagPacketResponse.uniformHorizontalPhase {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (O : FlagPacketResponse A seed) (phase : UniformHorizontalPhase A) : UniformHorizontalPhase O.family :=
  uniformHorizontalPhase_of_restriction phase O.domain_subset (fun q => (O.same_inputs q).2.1.symm)
    O.family_logarithm

#print axioms uniformHorizontalPhase_of_restriction
#print axioms FlagPacketResponse.uniformHorizontalPhase

end Hilbert16.CleanRoom

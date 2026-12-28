import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems

/-!
# `packetRealCoefficientGerm`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Positive`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

def packetRealCoefficientGerm (f : Space n → ℝ) (hf : AnalyticAt ℝ f b) :
    ComplexOrdinaryGerm b :=
  ComplexOrdinaryGerm.ofFun (fun t => (f t : ℂ))
    (((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt _).comp hf)

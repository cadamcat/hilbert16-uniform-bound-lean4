import Hilbert16.Blueprint.FlagCalculus.PrefixLimits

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

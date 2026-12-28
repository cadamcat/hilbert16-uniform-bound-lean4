import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.Analytic.TupleIncrementSupport
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra

/-!
# `tupleIncrementSupport_prefix`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Analytic`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem tupleIncrementSupport_prefix (A : PacketTuple C s) (sign : Bool) :
    Retest.PrefixLeftFinite (tupleIncrementSupport A sign) := by
  have h : Retest.PrefixLeftFinite
      (⋃ i ∈ (Set.univ : Set (Fin s)), Function.support ((A.core i).tree.array sign).coeff) :=
    Retest.PrefixLeftFinite.biUnion Set.finite_univ
      (fun i _ => ((A.core i).tree.array sign).prefixLeftFinite)
  apply h.mono
  intro ν hν
  obtain ⟨i, hi⟩ := hν.2
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Set.mem_univ i, hi⟩⟩

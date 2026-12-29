import Hilbert16.Blueprint.FlagCalculus.Analytic.TupleIncrementSupport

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

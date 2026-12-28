import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
/-! # Pulling back a prepared source through its retained original source

Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Classical in
/-- Use the actual original source's whole mechanism and cost, together with
the prepared source's value, precision and prefactor. Restriction to the
original room and prepared threshold retains the original source support.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–452. -/
def retainedSourcePullback {C Q : PacketCore Tag F n b}
    {R W : PacketRequest m n k b} (hRW : R.Refines W) (hback : R.backstep = W.backstep)
    {T : PacketTest F n b W} {E : PacketEvaluation C T}
    {E' : PacketEvaluation Q (T.weaken hRW)} {sign : Bool} {j : Fin m}
    {HB HO : RateThreshold m}
    (base : PacketSource E sign j HB) (out : PacketSource E' sign j HO)
    (hcost : out.cost = base.cost)
    (hactive : ∀ z ∈ (T.geometry.room sign j).domain,
      HO.Ready T.path z.re → out.value z ≠ 0 → base.value z ≠ 0) :
    PacketSource E sign j ⟨HB.comparisons ++ HO.comparisons⟩ where
  mechanism := base.mechanism
  value := fun z => if z ∈ (T.geometry.room sign j).domain ∧ HO.Ready T.path z.re then
    out.value z else 0
  support := by
    intro z hz
    have hv := Function.mem_support.mp hz
    by_cases h : z ∈ (T.geometry.room sign j).domain ∧ HO.Ready T.path z.re
    · rw [if_pos h] at hv
      exact base.support (Function.mem_support.mpr (hactive z h.1 h.2 hv))
    · exact False.elim (hv (if_neg h))
  cost := base.cost
  costLower := base.costLower
  costLower_positive := base.costLower_positive
  cost_comparison := by
    intro z hz hr hv
    have hO : HO.Ready T.path z.re := fun e he => hr e (List.mem_append_right _ he)
    have hB : HB.Ready T.path z.re := fun e he => hr e (List.mem_append_left _ he)
    rw [if_pos ⟨hz, hO⟩] at hv
    exact base.cost_comparison z hz hB (hactive z hz hO hv)
  cost_positive := by
    intro z hz hr hv
    have hO : HO.Ready T.path z.re := fun e he => hr e (List.mem_append_right _ he)
    have hB : HB.Ready T.path z.re := fun e he => hr e (List.mem_append_left _ he)
    rw [if_pos ⟨hz, hO⟩] at hv
    exact base.cost_positive z hz hB (hactive z hz hO hv)
  prefactor := out.prefactor
  prefactor_positive := out.prefactor_positive
  precision := out.precision
  precision_positive := out.precision_positive
  estimate := by
    intro z hz hr
    have hO : HO.Ready T.path z.re := fun e he => hr e (List.mem_append_right _ he)
    rw [if_pos ⟨hz, hO⟩, ← hcost]
    exact out.estimate z (by rw [T.weaken_room_of_backstep hRW hback]; exact hz) hO

end Hilbert16.IndependentDerivatives

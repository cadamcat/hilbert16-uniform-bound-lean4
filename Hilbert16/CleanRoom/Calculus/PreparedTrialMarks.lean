import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
/-! # The marks and real references of a prepared trial

The serving has the logarithms of its reference paths and covers
their real inputs. An evaluation at these marks needs no further
transfer of germs.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,93–109,795–812`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {ι : Type}

/-- At the path marks both directions of the germ read have the empty
additional threshold. -/
theorem germ_reads_of_marked_seeds {A : ControlledPacketTests F b R ι}
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (same : ∀ i, (seed i).lift = mark (A.test i).path.freeLog) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → H.Ready (A.test i).path z.re →
        SameGerms C sign j ((seed i).lift sign j) (mark (A.test i).path.freeLog sign j) ((A.test i).input z) ∧
          SameGerms C sign j (mark (A.test i).path.freeLog sign j) ((seed i).lift sign j) ((A.test i).input z) := by
  refine ⟨⟨[]⟩, fun _ mem => (List.not_mem_nil mem).elim, fun i sign j z _ _ => ?_⟩
  rw [← same i]
  have refl : SameGerms C sign j ((seed i).lift sign j) ((seed i).lift sign j) ((A.test i).input z) :=
    ⟨fun _ _ => .refl _ _ _, fun _ _ _ => .refl _ _ _, fun _ => .refl _ _ _, fun _ => .refl _ _ _⟩
  exact ⟨refl, refl⟩

end Hilbert16.CleanRoom

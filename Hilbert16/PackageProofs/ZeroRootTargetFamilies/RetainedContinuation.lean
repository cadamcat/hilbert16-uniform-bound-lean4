import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
/-!
# Complete continuation after adjoining exact retained states

Source: 03-separation.tex:91–112,1211–1287,1335–1374; 04-calculus.tex:34–42.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

namespace RetainedStateClosure

theorem laterRequestExtension_trans {m n k : ℕ} {b : Space n}
    {R O Q : PacketRequest m n k b}
    (hRO : LaterRequestExtension R O) (hOQ : LaterRequestExtension O Q) :
    LaterRequestExtension R Q := by
  refine ⟨hRO.1.trans hOQ.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact le_trans (hRO.2.1 j hj) (hOQ.2.1 j (hRO.1.2.1 hj))
  · intro p hp
    exact hOQ.2.2.1 p (hRO.2.2.1 p hp)
  · exact le_trans hOQ.2.2.2.1 hRO.2.2.2.1
  · exact le_trans hRO.2.2.2.2.1 hOQ.2.2.2.2.1
  · intro r hr hrR j hj l hlj
    by_cases hrO : r ∈ O.normalizations
    · exact hRO.2.2.2.2.2.1 r hrO hrR j hj l hlj
    · exact hOQ.2.2.2.2.2.1 r hr hrO j (hRO.1.2.1 hj) l hlj
  · intro t ht hj
    exact hRO.2.2.2.2.2.2 t (hOQ.2.2.2.2.2.2 t ht (hRO.1.2.1 hj)) hj

theorem refines_withBackstep {m n k : ℕ} {b : Space n}
    (Q : PacketRequest m n k b) (B : ℝ) (hB : Q.backstep ≤ B) :
    Q.Refines (Q.withBackstep B hB) := by
  refine ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _, fun _ h => h,
    le_rfl, fun _ => le_rfl, fun _ h => h, Finset.Subset.refl _, le_rfl, le_rfl, hB,
    subset_rfl, subset_rfl, fun _ h => h⟩

theorem laterRequestExtension_withBackstep {m n k : ℕ} {b : Space n}
    {R Q : PacketRequest m n k b} (later : LaterRequestExtension R Q)
    (B : ℝ) (hB : Q.backstep ≤ B) :
    LaterRequestExtension R (Q.withBackstep B hB) := by
  refine ⟨later.1.trans (refines_withBackstep Q B hB), ?_, ?_, ?_, ?_, ?_, later.2.2.2.2.2.2⟩
  · intro j hj
    exact later.2.1 j hj
  · intro p hp
    exact later.2.2.1 p hp
  · exact later.2.2.2.1
  · exact later.2.2.2.2.1
  · intro r hr hrR j hj l hlj
    exact later.2.2.2.2.2.1 r hr hrR j hj l hlj

end RetainedStateClosure

end Hilbert16.PackageProofs.ZeroRootTargetFamilies

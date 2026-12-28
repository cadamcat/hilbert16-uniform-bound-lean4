import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.ProfileTailStates
/-! # Geometry retained by a scalar-profiled passive tail -/

noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Unfold toState and the lift family, whose geometry is the restricted old
geometry. Copy the starts, epsilon and good clauses of passiveTailState_facts
from restriction.controlled.tests; use common_start and cut_ge for starts.
Copy passiveTailState_collars, using tests.collars and tests.start. Neither
argument reads a rational datum or any ordinary scalar estimates. -/
/-- Start restriction retains the old precisions, good contours and collars.
Source: 03-separation.tex:106–112,147–148,197–204. -/
theorem passiveProfileTailState_geometry {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {P : RealPacketField Tag F n b}
    {q : ℕ} {r : Space q} {S : PacketPathState P.core}
    {R : PacketRequest m (n + q) k (Fin.append b r)}
    {target : Space (n + q)} {scalar : OrdinaryTest 1 (0 : Space 1) R.jetOrder}
    (T : PassiveProfileTailState P q r S R target scalar) :
    (∀ sign j, ((S.family.test ()).geometry.room sign j).start ≤
      ((T.toState.family.test ()).geometry.room sign j).start) ∧
    (T.toState.family.test ()).geometry.epsilon = (S.family.test ()).geometry.epsilon ∧
    (∀ sign j, ((T.toState.family.test ()).geometry.room sign j).good =
      ((S.family.test ()).geometry.room sign j).good) ∧
    (∀ sign j z, z ∈ ((T.toState.family.test ()).geometry.room sign j).collar ↔
      z ∈ ((S.family.test ()).geometry.room sign j).collar ∧
        ((T.toState.family.test ()).geometry.room sign j).start < z.re) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign j
    change ((S.family.test ()).geometry.room sign j).start ≤
      ((T.restriction.controlled.family.test ()).geometry.room sign j).start
    calc
      ((S.family.test ()).geometry.room sign j).start =
          (S.family.test ()).geometry.commonStart :=
            (S.family.test ()).geometry.common_start sign j
      _ ≤ T.cut := T.cut_ge
      _ = (T.restriction.controlled.family.test ()).geometry.commonStart :=
            (T.restriction.controlled.tests ()).start.symm
      _ = ((T.restriction.controlled.family.test ()).geometry.room sign j).start :=
            ((T.restriction.controlled.family.test ()).geometry.common_start sign j).symm
  · change (T.restriction.controlled.family.test ()).geometry.epsilon =
      (S.family.test ()).geometry.epsilon
    exact (T.restriction.controlled.tests ()).epsilon
  · intro sign j
    change ((T.restriction.controlled.family.test ()).geometry.room sign j).good =
      ((S.family.test ()).geometry.room sign j).good
    exact ((T.restriction.controlled.tests ()).rooms sign j).2.1
  · intro sign j z
    change z ∈ ((T.restriction.controlled.family.test ()).geometry.room sign j).collar ↔
        z ∈ ((S.family.test ()).geometry.room sign j).collar ∧
          ((T.restriction.controlled.family.test ()).geometry.room sign j).start < z.re
    rw [(T.restriction.controlled.tests ()).collars sign j]
    have hstart : ((T.restriction.controlled.family.test ()).geometry.room sign j).start =
        T.cut := by
      rw [((T.restriction.controlled.family.test ()).geometry.common_start sign j),
        (T.restriction.controlled.tests ()).start]
    rw [hstart]
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]

end Hilbert16.OrdinaryPacketPackages

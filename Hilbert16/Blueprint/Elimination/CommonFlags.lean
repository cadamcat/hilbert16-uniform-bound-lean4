import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenters.PacketDomains
/-! # Common ordinary rooms and actual packet flags -/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A common old flag together with the actual ordinary-domain inclusion
gives the required directed flag relation. The reverse real inclusion
alone is not used to infer this inclusion.
Source: 05-elimination.tex:731–759,776–790. -/
theorem SamePacketFlag.of_common_source {P Q R : RealPacketField Tag F n b}
    (hQ : SamePacketFlag P Q) (hR : SamePacketFlag P R)
    (ordinary : R.core.ordinaryDomain ⊆ Q.core.ordinaryDomain) : SamePacketFlag Q R := by
  have hfree : R.core.freeDomain = Q.core.freeDomain := hR.free_eq.trans hQ.free_eq.symm
  have hreal : R.core.realDomain ⊆ Q.core.realDomain := by
    intro x hx
    obtain ⟨ho, hf⟩ := (R.core.real_domain_product x).mp hx
    apply (Q.core.real_domain_product x).mpr
    exact ⟨ordinary ho, hfree ▸ hf⟩
  exact {
    ordinary_subset := ordinary
    free_eq := hfree
    domain_subset := hreal
    background_atlas := hR.background_atlas.trans hQ.background_atlas.symm
    background := hR.background.trans hQ.background.symm
    logarithm := hR.logarithm.trans hQ.logarithm.symm
    lift := fun x hx => (hR.lift x hx).trans (hQ.lift x (hreal hx)).symm
    scale := fun x hx => (hR.scale x hx).trans (hQ.scale x (hreal hx)).symm }

/-- In a common actual room the direction of the flag can be reversed;
nonempty free fibers supply the required ordinary inclusion. -/
theorem SamePacketFlag.reverse_on_common_room {P Q : RealPacketField Tag F n b}
    (flag : SamePacketFlag P Q) (room : P.core.realDomain ⊆ Q.core.realDomain) :
    SamePacketFlag Q P := by
  have hordinary := Hilbert16.EliminationCenters.ordinary_subset_of_real_subset
    (P := Q) (Q := P)
    (Hilbert16.EliminationCenters.freeDomain_nonempty_of_witness P.data.regime) room
  exact {
    ordinary_subset := hordinary
    free_eq := flag.free_eq.symm
    domain_subset := room
    background_atlas := flag.background_atlas.symm
    background := flag.background.symm
    logarithm := flag.logarithm.symm
    lift := fun x hx => (flag.lift x (room hx)).symm
    scale := fun x hx => (flag.scale x (room hx)).symm }

/-- The added common-room conditions are satisfiable at positive family
size on an actual packet domain, with full old data retained. -/
theorem common_coefficient_room_nonvacuity (P : RealPacketField Tag F n b) :
    ∃ Q : Fin 2 → RealPacketField Tag F n b,
      (∀ j, (Q j).core.ordinaryDomain ⊆ P.core.ordinaryDomain) ∧
      ∀ j, P.core.realDomain ⊆ (Q j).core.realDomain :=
  ⟨fun _ => P, fun _ => subset_rfl, fun _ => subset_rfl⟩

#print axioms SamePacketFlag.of_common_source
#print axioms SamePacketFlag.reverse_on_common_room
#print axioms common_coefficient_room_nonvacuity

end Hilbert16.Blueprint.Elimination

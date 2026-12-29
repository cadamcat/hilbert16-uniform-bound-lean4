import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceRadiusKeys
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.PlanFit
/-! # The finite source plan adds only fitted ordinary domains -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Metric
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem sourceRoomFit_of_coordinate (P : RealPacketField Tag F n b) (I : Input n b) (j : Fin n) :
    SourceRoomFit (I.core P) (fun R => (I.preplan P R).working)
      (fun R => I.prepare ((I.preplan P R).working)) := by
  intro K O hO
  set src := (I.preplan P K).working
  set ρ := I.sourceRadius P K
  set germ := fun j => (b j : ℂ)
  have hwork := fittedSourcePlan_working (I.core P) K ρ
    (I.sourceRadius_pos P K)
  have hwork' : src =
      (buildInitialSourcePlan (I.core P) K).working.withRoom
        (ballRoom (sourceFloor (I.core P) K.ordinary) ρ
          (I.sourceRadius_pos P K)) := by
    simpa [src, Input.preplan, ρ] using hwork
  have hlarger : O.ordinary.larger ⊆ (I.prepare src).ordinary.larger :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hreqO : ∀ U ∈ (I.prepare src).ordinaryDomainRequirements,
      U ∈ O.ordinaryDomainRequirements :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsub : O.ordinary.larger ⊆ ball germ (2 * ρ) := by
    intro z hz
    have hzO : z ∈ (I.prepare src).ordinary.larger := hlarger hz
    have hzprep : z ∈ src.ordinary.larger ∩ ball germ (2 * I.radius) := by
      simpa [Input.prepare, requestWithRoom, ballRoom, germ] using hzO
    have hzsrc : z ∈ (sourceFloor (I.core P) K.ordinary).larger ∩ ball germ (2 * ρ) := by
      simpa [hwork', PacketRequest.withRoom, ballRoom, germ] using hzprep.1
    exact hzsrc.2
  have hclosure : closure (K.overlay O).ordinary.larger ⊆ closedBall germ (2 * ρ) := by
    change closure O.ordinary.larger ⊆ closedBall germ (2 * ρ)
    exact (closure_mono hsub).trans closure_ball_subset_closedBall
  have hdomain : closure O.ordinary.larger ⊆ I.domain :=
    I.preplan_closure P (R := K) (O := O) ((I.refines _).trans hO)
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα _
    exact hdomain
  · intro U hU hfresh
    have hfresh' : U ∉ O.ordinaryDomainRequirements := by
      simpa [PacketRequest.overlay] using hfresh
    have hmem : U ∈ (I.prepare src).ordinaryDomainRequirements := by
      simpa [Input.prepare, requestWithRoom, coordinateSource] using hU
    exact absurd (hreqO U hmem) hfresh'
  · intro U hU
    rcases hU with ⟨t, ht, hnt, _⟩ | ⟨x, hx, hnx, hU⟩ | ⟨y, hy, hny, hU⟩
    · exfalso
      have htK : t ∈ K.transitions := by
        rw [← buildInitialSourcePlan_transitions (I.core P) K]
        have htS : t ∈ src.transitions := by simpa [src] using ht
        rw [hwork'] at htS
        simpa [PacketRequest.withRoom] using htS
      have hntK : t ∉ K.transitions := by
        simpa [PacketRequest.overlay] using hnt
      exact absurd htK hntK
    · rcases List.mem_cons.mp hU with rfl | listed
      · exact hdomain
      · exact hclosure.trans
          (coordinateSourceRadius_newLabel_subset P j K (min_le_left _ _) hx hnx listed)
    · rcases List.mem_cons.mp hU with rfl | listed
      · exact hdomain
      · exact hclosure.trans
          (coordinateSourceRadius_newUse_subset P j K (min_le_left _ _) hy hny listed)

/-- The prepared source room fits all demands added by its finite plan.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,623–652. -/
theorem Input.src_roomFit (I : Input n b) (P : RealPacketField Tag F n b) :
    SourceRoomFit (I.core P) (fun R => (I.preplan P R).working)
      (fun R => I.prepare (I.preplan P R).working) := by
  by_cases hn : n = 0
  · subst n
    intro K O hO
    refine ⟨?_, ?_, ?_⟩
    · intro sign α hα _ x _
      have hx : x = fun j => (b j : ℂ) := Subsingleton.elim _ _
      rw [hx]
      exact I.contains
    · intro U hU hfresh
      have hmem : U ∈ O.ordinaryDomainRequirements :=
        hO.2.2.2.2.2.2.2.2.2.2.2.2.2 U hU
      exact (hfresh hmem).elim
    · intro U hU x _
      have hx : x = fun j => (b j : ℂ) := Subsingleton.elim _ _
      rw [hx]
      rcases hU with ⟨t, _, _, ht⟩ | ⟨y, _, _, hy⟩ | ⟨u, _, _, hu⟩
      · exact mem_of_mem_nhds ((I.core P).transitionDomains_nhds t U ht)
      · exact mem_of_mem_nhds ((I.core P).labelDomains_nhds y U hy)
      · exact mem_of_mem_nhds ((I.core P).useDomains_nhds u U hu)
  · exact sourceRoomFit_of_coordinate P I ⟨0, Nat.pos_of_ne_zero hn⟩

end Hilbert16.OrdinaryPacketPackages.FunctionSource

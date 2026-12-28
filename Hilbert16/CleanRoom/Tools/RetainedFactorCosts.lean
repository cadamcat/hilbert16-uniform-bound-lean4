import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Inverted factors under a retained flag insertion -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source}

namespace Retention

variable (g : Retention E D)

/-- An old dependent row has the same coefficients, with zeros at
every added node. -/
theorem retained_coefficient_row (i : Fin E.m) (dep : i ∉ range E.F.freeNode) :
    D.F.coefficient (g.node i) = extendScaleCoefficient g.node (E.F.coefficient i) := by
  funext j
  by_cases kept : j ∈ range g.node
  · obtain ⟨l,rfl⟩ := kept
    rw [extendScaleCoefficient_old,g.coefficients i dep]
  · rw [extendScaleCoefficient_new _ _ _ kept,g.unused i dep j kept]

theorem retained_edge_lift {i : Fin E.m} {j : Fin D.m}
    (h : Factors.edge D.F (g.node i) j) :
    ∃ l : Fin E.m, g.node l=j ∧ Factors.edge E.F i l := by
  have dep : i ∉ range E.F.freeNode := by
    rintro ⟨l,rfl⟩
    exact h.1 ⟨g.free l,(g.freeNode l).symm⟩
  have kept : j ∈ range g.node := by
    by_contra absent
    exact h.2 (g.unused i dep j absent)
  obtain ⟨l,rfl⟩ := kept
  exact ⟨l,rfl,dep,by rw [← g.coefficients i dep l]; exact h.2⟩

theorem retained_reachable_lift {i : Fin E.m} {j : Fin D.m}
    (h : Relation.ReflTransGen (Factors.edge D.F) (g.node i) j) :
    ∃ l : Fin E.m, g.node l=j ∧ Relation.ReflTransGen (Factors.edge E.F) i l := by
  induction h with
  | refl => exact ⟨i,rfl,.refl⟩
  | tail h step ih =>
    obtain ⟨l,rfl,paths⟩ := ih
    obtain ⟨v,rfl,edge⟩ := g.retained_edge_lift step
    exact ⟨v,rfl,paths.tail edge⟩

/-- Every charged triangular row of an exponent supported on the
old flag is itself the zero extension of an old charged row. -/
theorem retained_rows_mem (γ : Space E.m) {ν : Space D.m}
    (h : ν ∈ Factors.rows D.F (extendScaleCoefficient g.node γ)) :
    ∃ μ ∈ Factors.rows E.F γ, ν = extendScaleCoefficient g.node μ := by
  classical
  unfold Factors.rows at h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  obtain ⟨dep,i,active,path⟩ := of_decide_eq_true (List.mem_filter.mp hj).2
  have kept : i ∈ range g.node := by
    by_contra absent
    exact active (extendScaleCoefficient_new _ _ _ absent)
  obtain ⟨i,rfl⟩ := kept
  obtain ⟨l,rfl,trace⟩ := g.retained_reachable_lift path
  have dep' : l ∉ range E.F.freeNode := by
    rintro ⟨a,rfl⟩
    exact dep ⟨g.free a,(g.freeNode a).symm⟩
  have active' : γ i ≠ 0 := by simpa only [extendScaleCoefficient_old] using active
  refine ⟨E.F.coefficient l, List.mem_map.mpr ⟨l,List.mem_filter.mpr
    ⟨List.mem_finRange _,decide_eq_true ⟨dep',i,active',trace⟩⟩,rfl⟩,?_⟩
  exact g.retained_coefficient_row l dep'

theorem retained_costs_mem (γ : Space E.m) {ν : Space D.m}
    (h : ν ∈ Factors.costs D.F (extendScaleCoefficient g.node γ)) :
    ∃ μ ∈ Factors.costs E.F γ, ν = extendScaleCoefficient g.node μ := by
  classical
  unfold Factors.costs at h ⊢
  split at h
  · rename_i negative
    have zero : extendScaleCoefficient g.node (0 : Space E.m) = 0 := by
      funext j
      by_cases hj : j ∈ range g.node
      · obtain ⟨l,rfl⟩ := hj
        rw [extendScaleCoefficient_old]
        rfl
      · exact extendScaleCoefficient_new _ _ _ hj
    have z : raiseExponent g.node (0 : Retest.FlagExponent E.m) = 0 := by
      unfold raiseExponent
      rw [← exponentOfCoordinates_zero E.m,exponentCoordinates_ofCoordinates,zero,exponentOfCoordinates_zero]
    have neg' : exponentOfCoordinates E.m γ < 0 := by
      apply (raiseExponent_strictMono g.node).lt_iff_lt.mp
      rw [z]
      simpa only [raiseExponent,exponentCoordinates_ofCoordinates] using negative
    rw [if_pos neg']
    rcases List.mem_cons.mp h with eq | row
    · refine ⟨-γ,List.mem_cons_self,?_⟩
      rw [eq]
      funext j
      by_cases hj : j ∈ range g.node
      · obtain ⟨l,rfl⟩ := hj
        simp only [Pi.neg_apply,extendScaleCoefficient_old]
      · rw [extendScaleCoefficient_new _ _ _ hj,Pi.neg_apply,
          extendScaleCoefficient_new _ _ _ hj,neg_zero]
    · obtain ⟨μ,hμ,eq⟩ := g.retained_rows_mem γ row
      exact ⟨μ,List.mem_cons_of_mem _ hμ,eq⟩
  · exact False.elim (List.not_mem_nil h)

end Retention

#print axioms Retention.retained_costs_mem

end Hilbert16.CleanRoom

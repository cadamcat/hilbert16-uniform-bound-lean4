import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PromotionPadding
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.PromotionGraphReader
import Hilbert16.CleanRoom.Tools.ResidualGraphOrder
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The promotion specified by a centered residual-chain floor

The selected residual is the last free scale or the one added
ordinary coordinate. The ambient logarithmic remainder appends a
zero coefficient for the physical transverse variable.
Source: `05-elimination.tex:103–117,138–155,836–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan.ChainShape

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I : Endpoint source} {R : FloorPlan I} (h : ChainShape R)

/-- The selected independent residual, before consuming the
additional transverse ordinary input. -/
def residual : Residual R.extension.ordinaryCount R.extension.freeCount := by
  classical
  exact if found : ∃ j, h.last = some j then .free found.choose else
    .bounded (show ∃ j, h.ordinary = some j from by
      have noLast : h.last = none := by
        cases e : h.last with
        | none => rfl
        | some a => exact (found ⟨a,e⟩).elim
      have present := h.terminal.mp noLast
      cases e : h.ordinary with
      | none => exact (present e).elim
      | some a => exact ⟨a,rfl⟩).choose

/-- The physical promotion uses the same exponent and affine
remainder as the floor on its center section. -/
def promotion (sign : Bool) : Promotion R.extension.ordinaryCount R.extension.scaleCount R.extension.freeCount where
  exponent := R.exponent
  strict := R.strict
  sign := sign
  remainder := Fin.snoc (R.remainder.map Prod.snd |>.getD 0) 0
  constant := R.remainder.map Prod.fst |>.getD 0
  residual := h.residual

theorem residual_free {j : Fin R.extension.freeCount} (eq : h.last = some j) : h.residual = .free j := by
  classical
  unfold residual
  split
  · rename_i found
    exact congrArg Residual.free (Option.some.inj (found.choose_spec.symm.trans eq))
  · rename_i found
    exact (found ⟨j,eq⟩).elim

theorem residual_bounded {j : Fin R.extension.ordinaryCount} (eq : h.ordinary = some j) : h.residual = .bounded j := by
  classical
  have none : h.last = none := h.terminal.mpr (by rw [eq]; exact Option.some_ne_none _)
  unfold residual
  split
  · rename_i found
    obtain ⟨a,ha⟩ := found
    exact (Option.some_ne_none _ (ha.symm.trans none)).elim
  · congr 1
    exact Option.some.inj (Classical.choose_spec (p := fun j => h.ordinary = some j) _ |>.symm.trans eq)

theorem free_terminal (sign : Bool) (j : Fin R.extension.freeCount)
    (eq : (h.promotion sign).residual = .free j) : h.last = some j := by
  cases last : h.last with
  | some a =>
    change h.residual = .free j at eq
    rw [h.residual_free last] at eq
    obtain rfl := Residual.free.inj eq
    rfl
  | none =>
    have existsOrd := h.terminal.mp last
    cases ord : h.ordinary with
    | none => exact (existsOrd ord).elim
    | some a =>
      change h.residual = .free j at eq
      rw [h.residual_bounded ord] at eq
      cases eq

theorem bounded_terminal (sign : Bool) (j : Fin R.extension.ordinaryCount)
    (eq : (h.promotion sign).residual = .bounded j) : h.ordinary = some j := by
  cases last : h.last with
  | some a =>
    change h.residual = .bounded j at eq
    rw [h.residual_free last] at eq
    cases eq
  | none =>
    have existsOrd := h.terminal.mp last
    cases ord : h.ordinary with
    | none => exact (existsOrd ord).elim
    | some a =>
      change h.residual = .bounded j at eq
      rw [h.residual_bounded ord] at eq
      obtain rfl := Residual.bounded.inj eq
      rfl

/-- A participating new scale in the promoted exponent is the
first scale of the chain. -/
theorem first_support (sign : Bool) (i : Fin R.extension.scaleCount) (fresh : i ∉ range R.extension.oldNode)
    (used : (h.promotion sign).exponent i ≠ 0) :
    ∀ j, j ∉ range R.extension.oldNode → i ≤ j := by
  rcases h.scalar with ⟨all,_,_,_,_⟩ | ⟨first,_,_,order,_⟩
  · exact (fresh (all i)).elim
  · have eq : i = first := by
      by_contra ne
      exact used ((order i fresh).2 ne)
    subst i
    exact fun j hj => (order j hj).1

/-- The first new scale has unit-modulus exponent. -/
theorem first_coefficient (sign : Bool) (i : Fin R.extension.scaleCount)
    (fresh : i ∉ range R.extension.oldNode) (first : ∀ j, j ∉ range R.extension.oldNode → i ≤ j) :
    |(h.promotion sign).exponent i| = 1 := by
  rcases h.scalar with ⟨all,_,_,_,_⟩ | ⟨head,news,unit,order,_⟩
  · exact (fresh (all i)).elim
  · have eq := le_antisymm (first head news) (order i fresh).1
    rwa [eq]

/-- The direct bounded residual has coefficient one if it is not
reached through a dependent scale. -/
theorem bounded_direct (sign : Bool) (j : Fin R.extension.ordinaryCount)
    (eq : (h.promotion sign).residual = .bounded j)
    (empty : (residualNodes R.extension.signature (range R.extension.oldNode)).card = 0) :
    |(h.promotion sign).remainder j.castSucc| = 1 := by
  rcases h.scalar with ⟨_,u,c,ord,rem⟩ | ⟨first,fresh,_,_,_⟩
  · have same := Option.some.inj (ord.symm.trans (h.bounded_terminal sign j eq))
    subst u
    simp [promotion,rem]
  · have ord := h.bounded_terminal sign j eq
    have none : h.last = none := h.terminal.mpr (by rw [ord]; exact Option.some_ne_none _)
    have dep : first ∉ range R.extension.signature.freeNode := by
      rintro ⟨a,rfl⟩
      have conflict := (h.graph.1 a).mp fresh
      rw [none] at conflict
      cases conflict
    have mem : first ∈ range (residualOrder R.extension.signature (range R.extension.oldNode)) := by
      rw [range_residualOrder]
      exact ⟨fresh,dep⟩
    obtain ⟨i,_⟩ := mem
    have := i.isLt
    omega

/-- A bounded residual reached via a chain has no direct ordinary
coefficient in the initial logarithmic expansion. -/
theorem bounded_indirect (sign : Bool) (j : Fin R.extension.ordinaryCount)
    (nonempty : 0 < (residualNodes R.extension.signature (range R.extension.oldNode)).card) :
    (h.promotion sign).remainder j.castSucc = 0 := by
  rcases h.scalar with ⟨all,_,_,_,_⟩ | ⟨_,_,_,_,rem⟩
  · exact ((residualOrder_mem (F := R.extension.signature) (S := range R.extension.oldNode)
        ⟨0,nonempty⟩).1 (all _)).elim
  · simp [promotion,rem]

/-- The free residual is outside the retained free input image. -/
theorem free_new (sign : Bool) (j : Fin R.extension.freeCount)
    (eq : (h.promotion sign).residual = .free j) : j ∉ range R.free := by
  rintro ⟨i,rfl⟩
  have fresh := (h.graph.1 (R.free i)).mpr (h.free_terminal sign _ eq)
  exact fresh ⟨I.F.freeNode i, R.preserves i⟩

#print axioms first_support
#print axioms first_coefficient
#print axioms bounded_direct
#print axioms bounded_indirect
#print axioms free_new

end Hilbert16.CleanRoom.FloorPlan.ChainShape

import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Room
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # An open selected numerical chart for the passive rows

An eventual test valid on every real regime holds on an ordinary
room and free neighborhoods along one common tail. This gives an
open numerical flag chart on which the prescribed row identities
are exact, with all selected numerical coordinates unchanged.
Source: `02-flags.tex:120–158`, `04-calculus.tex:1121–1133`,
`05-elimination.tex:593–605,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} (A : PacketRegimeWitness C)

/-- The selected tail has open real neighborhoods on every one of
which the common test is true. The same selection works for the
given finite-regime comparisons taken together. -/
theorem open_selected_tube {test : Space (n+k) → Prop}
    (pay : ∀ W : PacketRegimeWitness C, ∀ᶠ a in atTop, test (W.point a)) :
    ∃ (s : ℕ → ℕ) (hs : StrictMono s) (V : Set (Space (n+k))),
      IsOpen V ∧ V ⊆ C.realDomain ∧ (∀ a, A.point (s a) ∈ V) ∧ ∀ x ∈ V, test x := by
  obtain ⟨r,hr,room⟩ := ordinary_free_box A test pay 1
  have near := A.ordinary_converges.eventually (ball_mem_nhds b hr)
  obtain ⟨N,tail⟩ := eventually_atTop.mp (room.and near)
  let s (a : ℕ) := a+N
  have hs : StrictMono s := fun _ _ h => Nat.add_lt_add_right h _
  let U (a : ℕ) := productSet (ball b r) (ball (packetFreeInput (A.point (s a))) 1)
  let V := C.realDomain ∩ ⋃ a : ℕ, U a
  refine ⟨s,hs,V,C.realDomain_open.inter (isOpen_iUnion fun a => productSet_open _ _ isOpen_ball isOpen_ball),inter_subset_left,?_,?_⟩
  · intro a
    refine ⟨A.admissible _,mem_iUnion.mpr ⟨a,(tail _ (Nat.le_add_left _ _)).2, mem_ball_self one_pos⟩⟩
  · intro x hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hx.2
    apply (tail _ (Nat.le_add_left N a)).1 x hx.1
    · intro j
      exact (dist_le_pi_dist (packetOrdinaryInput x) b j).trans_lt ha.1
    · intro j
      have bound := dist_le_pi_dist (packetFreeInput x) (packetFreeInput (A.point (s a))) j
      rw [Real.dist_eq] at bound
      change |x (Fin.natAdd n j)-A.point (s a) (Fin.natAdd n j)| ≤ dist (packetFreeInput x) (packetFreeInput (A.point (s a))) at bound
      exact bound.trans ha.2.le

/-- An open numerical flag chart for the very same selected actual
packet coordinates, carrying the prescribed test everywhere. -/
theorem numerical_flag_on_test {test : Space (n+k) → Prop}
    (pay : ∀ W : PacketRegimeWitness C, ∀ᶠ a in atTop, test (W.point a)) :
    ∃ (s : ℕ → ℕ) (hs : StrictMono s) (V : Set (Space (n+m))) (ho : IsOpen V)
      (inside : ∀ a, Fin.append ((packetOrdinaryFlag C A).ordinary (s a)) (A.flag.scale (s a)) ∈ V),
      V ⊆ (packetOrdinaryFlag C A).chart ∧ ∀ x ∈ V, test (packetFlagProjection F n x) := by
  obtain ⟨s,hs,V,op,domain,anchors,all⟩ := open_selected_tube A pay
  let Q := packetFlagProjection F n ⁻¹' V
  refine ⟨s,hs,Q,op.preimage (packetFlagProjection F n).continuous,?_,?_,?_⟩
  · intro a
    change packetFlagProjection F n _ ∈ V
    exact (packetFlagProjection_anchor C A (s a)).symm ▸ anchors a
  · intro x hx
    exact domain hx
  · intro x hx
    exact all _ hx

#print axioms open_selected_tube
#print axioms numerical_flag_on_test

end Hilbert16.CleanRoom

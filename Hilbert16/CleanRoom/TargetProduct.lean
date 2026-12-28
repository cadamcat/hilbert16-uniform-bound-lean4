import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.TargetBox
import Hilbert16.EliminationCharts.OrdinaryRequestRooms
/-! # A cofinal product inside an open input region -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Target

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b}

/-- A test of the free domain alone, independent of any later
ordinary restriction. Source: `04-calculus.tex:34–77,223–241`. -/
def FreeTails (C : PacketCore T F n b) (W : Set (Space k)) : Prop :=
  ∀ {R : PacketRequest m n k b} (A : PacketTargets C R),
    ∀ᶠ a in atTop, packetFreeInput (A.point a) ∈ W

theorem FreeTails.cofinal {O : Set (Space n)} {W : Set (Space k)}
    (h : FreeTails C W) (openO : IsOpen O) (hb : b ∈ O) (R : PacketRequest m n k b) :
    ∃ Q : PacketRequest m n k b, R.Refines Q ∧
      ∀ A : PacketTargets C Q, ∀ᶠ a in atTop, A.point a ∈ productSet O W := by
  obtain ⟨Q,refines,inside⟩ := request_refine_ordinary_neighborhood R O openO hb
  refine ⟨Q,refines,fun A => ?_⟩
  filter_upwards [h A] with a ha
  exact ⟨inside _ (A.ordinary_range a),ha⟩

theorem FreeTails.restriction {O : Set (Space n)} {W : Set (Space k)}
    (h : FreeTails C W) (inside : Inside C O W) :
    PacketRestriction C (recut C O W inside) :=
  ⟨rfl,rfl,rfl,rfl,inside.2.2.2,h.cofinal inside.1 inside.2.1⟩

/-- On a smaller closed ordinary ball a full slice remains
admissible under small independent variations of the free
inputs. The resulting free room is open and retains every
target sequence on its own tail.
Source: `04-calculus.tex:34–77,197–209,623–652`. -/
theorem open_product (V : Set (Space (n+k))) (op : IsOpen V) {r : ℝ} (pos : 0 < r)
    (test : ∀ {S : PacketRequest m n k b} (A : PacketTargets C S),
      ∀ᶠ j in atTop, ∀ t ∈ ball b r, Fin.append t (packetFreeInput (A.point j)) ∈ V) :
    ∃ W : Set (Space k), IsOpen W ∧ FreeTails C W ∧ productSet (ball b (r/2)) W ⊆ V := by
  let W := {u : Space k | ∀ t ∈ closedBall b (r/2), Fin.append t u ∈ V}
  have openW : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
    let append : Space n × Space k → Space (n+k) := fun x => Fin.append x.1 x.2
    have cont : Continuous append := by
      apply continuous_pi
      intro i
      induction i using Fin.addCases with
      | left j =>
        simp only [append,Fin.append_left]
        exact (continuous_apply j).comp continuous_fst
      | right j =>
        simp only [append,Fin.append_right]
        exact (continuous_apply j).comp continuous_snd
    have fiber : closedBall b (r/2) ×ˢ {u} ⊆ append ⁻¹' V := by
      rintro ⟨t,v⟩ ⟨ht,hv⟩
      cases mem_singleton_iff.mp hv
      exact hu t ht
    obtain ⟨O,S,_,openS,whole,hit,room⟩ := generalized_tube_lemma
      (isCompact_closedBall _ _) isCompact_singleton (op.preimage cont) fiber
    exact mem_of_superset (openS.mem_nhds (hit (mem_singleton u)))
      fun w hw t ht => room (show (t,w) ∈ O ×ˢ S from ⟨whole ht,hw⟩)
  refine ⟨W,openW,?_,?_⟩
  · intro R A
    filter_upwards [test A] with j hj t ht
    exact hj t (closedBall_subset_ball (half_lt_self pos) ht)
  · intro x hx
    have inside : Fin.append (packetOrdinaryInput x) (packetFreeInput x) ∈ V :=
      hx.2 _ (ball_subset_closedBall hx.1)
    rwa [show Fin.append (packetOrdinaryInput x) (packetFreeInput x) = x
      from Fin.append_castAdd_natAdd] at inside

#print axioms FreeTails.restriction
#print axioms open_product

end Hilbert16.CleanRoom.Target

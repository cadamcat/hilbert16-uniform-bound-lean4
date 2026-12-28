import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Root
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.RealSlice
import Hilbert16.Retest.FormalArray
/-!
# A common complex room for finitely many terminal coefficients

The zero germs of the earlier children vanish on the whole smaller complex
room. A compact set containing the larger room remains inside every
coefficient domain used by the fixed finite transition budget.
Source: 03-separation.tex:93–94,1094–1099,1118–1122,1226–1238.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Hilbert16.Blueprint Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- The actual holomorphic representative of a zero ordinary germ vanishes
near the complex germ point. -/
theorem ordinaryCoefficient_eventually_zero {n : ℕ} {b : Space n}
    {c : ComplexOrdinaryGerm b} (K : OrdinaryCoefficient n b c) (hzero : c = 0) :
    ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), K.value z = 0 := by
  have hreal : ∀ᶠ t in 𝓝 b, K.value (fun j => (t j : ℂ)) = 0 := by
    have h : ((fun t : Space n => K.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) =
        ((0 : Space n → ℂ) : Germ (𝓝 b) ℂ) := by
      rw [K.coefficient_germ, hzero]
      rfl
    exact Germ.coe_eq.mp h
  exact eventually_zero_of_realSlice K.domain_open K.contains_germ K.analytic hreal

/-- One room and its compact coefficient supersets serve both sides and every
child in the finite budget, with no restriction on unrequested children. -/
theorem exists_coefficient_room {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a budget : ℝ) (hab : a < budget)
    (earlier : ∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      (C.tree.array sign).coeff (exponentOfCoordinates m (Function.update ell p c)) = 0) :
    ∃ room : OrdinaryRoom n b,
      room.smaller ⊆ G.request.ordinary.smaller ∧ room.larger ⊆ G.request.ordinary.larger ∧
      (∀ sign, room.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain) ∧
      (∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t, t ∈ room.larger →
        (C.coefficient sign (Function.update ell p c)).value t = 0) ∧
      ∀ sign, ∃ K : Set (ComplexSpace n), IsCompact K ∧ room.larger ⊆ K ∧
        ∀ c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
          c < max 0 budget + 1 →
            K ⊆ (C.coefficient sign (Function.update ell p c)).domain := by
  classical
  have haM : a < max 0 budget + 1 := by
    linarith [le_max_right (0 : ℝ) budget]
  set T : Set ℝ := insert a
    ((C.tree.children true p (prefixCoefficients ell p) ∪
      C.tree.children false p (prefixCoefficients ell p)) ∩ Set.Iic (max 0 budget + 1))
    with hTdef
  have hTfin : T.Finite :=
    Set.Finite.insert a
      ((((C.tree.children_left_finite true p (prefixCoefficients ell p)
          (max 0 budget + 1)).union
        (C.tree.children_left_finite false p (prefixCoefficients ell p)
          (max 0 budget + 1)))).subset
        (by
          intro x hx
          rcases hx with ⟨h1 | h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩))
  have hST : earlierChildSet C p ell a ⊆ T := by
    intro c hc
    change (c ∈ C.tree.children true p (prefixCoefficients ell p) ∨
      c ∈ C.tree.children false p (prefixCoefficients ell p)) ∧ c < a at hc
    obtain ⟨hc1, hc2⟩ := hc
    exact Set.mem_insert_of_mem _ ⟨hc1, (hc2.trans haM).le⟩
  -- every earlier terminal coefficient vanishes near the germ point
  have hvanish : ∀ c ∈ earlierChildSet C p ell a, ∀ sign,
      ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)),
        (C.coefficient sign (Function.update ell p c)).value z = 0 := by
    intro c hc sign
    exact ordinaryCoefficient_eventually_zero
      (C.coefficient sign (Function.update ell p c)) (earlier c hc sign)
  -- one ball around the germ point serving every listed open condition
  have hevT : ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), ∀ c ∈ T, ∀ sign : Bool,
      z ∈ (C.coefficient sign (Function.update ell p c)).domain ∧
      (c ∈ earlierChildSet C p ell a →
        (C.coefficient sign (Function.update ell p c)).value z = 0) := by
    rw [hTfin.eventually_all]
    intro c _
    have h1t := (C.coefficient true (Function.update ell p c)).domain_open.mem_nhds
      (C.coefficient true (Function.update ell p c)).contains_germ
    have h1f := (C.coefficient false (Function.update ell p c)).domain_open.mem_nhds
      (C.coefficient false (Function.update ell p c)).contains_germ
    have hdom : ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), ∀ sign : Bool,
        z ∈ (C.coefficient sign (Function.update ell p c)).domain := by
      filter_upwards [h1t, h1f] with z ht hf sign
      cases sign with
      | false => exact hf
      | true => exact ht
    by_cases hcs : c ∈ earlierChildSet C p ell a
    · filter_upwards [hdom, hvanish c hcs true, hvanish c hcs false] with z hd ht hf sign
      refine ⟨hd sign, fun _ => ?_⟩
      cases sign with
      | false => exact hf
      | true => exact ht
    · filter_upwards [hdom] with z hd sign
      exact ⟨hd sign, fun h => absurd h hcs⟩
  have hev : ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), z ∈ G.request.ordinary.smaller ∧
      ∀ c ∈ T, ∀ sign : Bool,
      z ∈ (C.coefficient sign (Function.update ell p c)).domain ∧
      (c ∈ earlierChildSet C p ell a →
        (C.coefficient sign (Function.update ell p c)).value z = 0) :=
    (show ∀ᶠ z in 𝓝 (fun j => (b j : ℂ)), z ∈ G.request.ordinary.smaller by
      exact G.request.ordinary.smaller_open.mem_nhds
        G.request.ordinary.contains_germ).and hevT
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hδmem : ∀ z ∈ Metric.ball (fun j => (b j : ℂ)) δ,
      z ∈ G.request.ordinary.smaller ∧ ∀ c ∈ T, ∀ sign : Bool,
      z ∈ (C.coefficient sign (Function.update ell p c)).domain ∧
      (c ∈ earlierChildSet C p ell a →
        (C.coefficient sign (Function.update ell p c)).value z = 0) := hδball
  -- the room: concentric balls with a fixed slack
  have hr : 0 < δ / 4 := by positivity
  have hclosed : ∀ x ∈ closure (Metric.ball (fun j => (b j : ℂ)) (δ / 4)),
      dist x (fun j => (b j : ℂ)) ≤ δ / 4 := fun x hx =>
    Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hx)
  have hball : ∀ ε, 0 < ε → ε ≤ δ →
      Metric.ball (fun j => (b j : ℂ)) ε ⊆ Metric.ball (fun j => (b j : ℂ)) δ :=
    fun ε _ hε => Metric.ball_subset_ball hε
  refine ⟨⟨Metric.ball (fun j => (b j : ℂ)) (δ / 4),
    Metric.ball (fun j => (b j : ℂ)) (δ / 2),
    Metric.isOpen_ball,
    Metric.isOpen_ball,
    convex_ball _ _,
    convex_ball _ _,
    Metric.mem_ball_self (by positivity),
    (isCompact_closedBall _ (δ / 4)).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall,
    (isCompact_closedBall (fun j => (b j : ℂ)) (δ / 2)).of_isClosed_subset
      isClosed_closure Metric.closure_ball_subset_closedBall,
    ?_,
    δ / 8,
    by positivity,
    ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply Metric.mem_ball.mpr
    have h := hclosed x hx
    linarith
  · intro x hx z hz
    apply Metric.mem_ball.mpr
    have hx' := hclosed x hx
    have hz' := Metric.mem_ball.mp hz
    have htriangle := dist_triangle z x (fun j => (b j : ℂ))
    linarith
  · intro z hz
    exact (hδmem z (hball (δ / 4) hr (by linarith) hz)).1
  · intro z hz
    exact G.request.ordinary.closure_inside
      (subset_closure (hδmem z (hball (δ / 2) (by positivity) (by linarith) hz)).1)
  · intro sign z hz
    exact ((hδmem z (hball (δ / 2) (by positivity) (by linarith) hz)).2 a
      (Set.mem_insert a _) sign).1
  · intro c hc sign t ht
    exact ((hδmem t (hball (δ / 2) (by positivity) (by linarith) ht)).2 c (hST hc) sign).2 hc
  · intro sign
    refine ⟨Metric.closedBall (fun j => (b j : ℂ)) (δ / 2), isCompact_closedBall _ _,
      Metric.ball_subset_closedBall, ?_⟩
    intro c hc1 hc2
    have hcT : c ∈ T := by
      rcases hc1 with hca | hch
      · rw [hca]; exact Set.mem_insert a _
      · refine Set.mem_insert_of_mem _ ⟨?_, hc2.le⟩
        cases sign with
        | true => exact Or.inl hch
        | false => exact Or.inr hch
    intro z hz
    apply ((hδmem z ?_).2 c hcT sign).1
    exact Metric.closedBall_subset_ball (by linarith) hz

end Hilbert16.PackageProofs.TerminalIsolation

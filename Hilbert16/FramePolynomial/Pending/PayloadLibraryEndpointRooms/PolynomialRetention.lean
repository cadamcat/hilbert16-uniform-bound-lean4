import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.PreparationRooms.Pending.OfItemwise
import Hilbert16.Retest.FormalArray
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}



open Metric Set in
private theorem lt_mul_foldr_min {l : List ℝ} {a x c : ℝ} (hc : 0 ≤ c)
    (ha : x < c * a) (hl : ∀ y ∈ l, x < c * y) :
    x < c * l.foldr min a := by
  induction l with
  | nil => exact ha
  | cons y ys ih =>
      rw [List.foldr_cons, mul_min_of_nonneg _ _ hc]
      exact lt_min (hl y List.mem_cons_self) (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))

open Metric Set in
private theorem polyUseBall_mem_polyUseLists (A : PacketTuple C s) (p : PacketPolynomial s)
    (u : PacketDomainUse m) :
    polyUseBall A p u ∈ polyUseLists A p u := by
  unfold polyUseLists
  exact List.mem_append_right _ (List.mem_singleton_self _)

open Metric Set in
private theorem polyUseBall_mem_polyLabelLists (A : PacketTuple C s) (p : PacketPolynomial s)
    (x : Bool × PacketLabel m) :
    polyUseBall A p (polyLabelUse C x) ∈ polyLabelLists A p x := by
  unfold polyLabelLists
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

open Metric Set in
private theorem polyUseBall_mem_polyTransitionLists_of_fringe (A : PacketTuple C s)
    (p : PacketPolynomial s) (t : TransitionRequest m) {u : PacketDomainUse m}
    (hu : u ∈ polyTransitionFringeUses A p t) :
    polyUseBall A p u ∈ polyTransitionLists A p t := by
  unfold polyTransitionLists
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, hu, polyUseBall_mem_polyUseLists A p u⟩))))

open Metric Set in
private theorem polyUseBall_parent_mem_polyTransitionLists (A : PacketTuple C s)
    (p : PacketPolynomial s) (t : TransitionRequest m) :
    polyUseBall A p (polyLabelUse C (polyTransitionParent t)) ∈ polyTransitionLists A p t := by
  unfold polyTransitionLists
  exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

open Metric Set in
private theorem keptBall_leaf_mem_polyTransitionLists (A : PacketTuple C s)
    (p : PacketPolynomial s) (t : TransitionRequest m)
    {leaf : PacketPolynomial s × Bool × Space m}
    (hleaf : leaf ∈ polyTransitionLeaves A p t) :
    keptBall b (polyTerminalCoefficient A leaf.1 leaf.2.1 leaf.2.2).domain ∈
      polyTransitionLists A p t := by
  unfold polyTransitionLists polyLeafBalls
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_map_of_mem hleaf)))

open Metric Set in
private theorem polySourceDomains_transitionClosure_dichotomy
    (A : PacketTuple C s) (p : PacketPolynomial s)
    {K L : PacketRequest m n k b}
    {U : Set (ComplexSpace n)}
    (hU : U ∈ polySourceDomains A p (polyTransitionClosure A p L)) :
    U ∈ polySourceDomains A p (polyTransitionClosure A p K) ∨
      PacketRequest.NewItemDomain (polyOrdinaryTerminalCore A p) K L (keptBall b U) := by
  rcases List.mem_append.mp hU with hU | hU
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hU
    rcases List.mem_append.mp hu with hu | hu
    · rcases List.mem_append.mp hu with hu | hu
      · by_cases huK : u ∈ K.domainUses
        · left
          exact List.mem_append_left _
            (List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ huK)))
        · right
          refine Or.inr (Or.inr ⟨u, hu, huK, ?_⟩)
          exact polyUseBall_mem_polyUseLists A p u
      · obtain ⟨t, htL, hut⟩ := List.mem_flatMap.mp hu
        by_cases htK : t ∈ K.transitions
        · left
          refine List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ ?_))
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, htK, hut⟩)
        · right
          refine Or.inl ⟨t, htL, htK, ?_⟩
          exact polyUseBall_mem_polyTransitionLists_of_fringe A p t hut
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      rw [Finset.mem_toList] at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · by_cases hxK : x ∈ K.labels
        · left
          refine List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ ?_))
          exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_union_left _ hxK))
        · right
          refine Or.inr (Or.inl ⟨x, hx, hxK, ?_⟩)
          exact polyUseBall_mem_polyLabelLists A p x
      · rw [polyTransitionLabels, List.mem_toFinset, List.mem_map] at hx
        obtain ⟨t, htL, rfl⟩ := hx
        by_cases htK : t ∈ K.transitions
        · left
          refine List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_right _ ?_))
          refine List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_union_right _ ?_))
          rw [polyTransitionLabels, List.mem_toFinset, List.mem_map]
          exact ⟨t, htK, rfl⟩
        · right
          refine Or.inl ⟨t, htL, htK, ?_⟩
          exact polyUseBall_parent_mem_polyTransitionLists A p t
  · obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hU
    obtain ⟨t, htL, hleaft⟩ := List.mem_flatMap.mp hleaf
    by_cases htK : t ∈ K.transitions
    · left
      refine List.mem_append_right _ (List.mem_map_of_mem ?_)
      exact List.mem_flatMap.mpr ⟨t, htK, hleaft⟩
    · right
      refine Or.inl ⟨t, htL, htK, ?_⟩
      exact keptBall_leaf_mem_polyTransitionLists A p t hleaft

open Metric Set in
private theorem dist_lt_polySourceRadius_transitionClosure
    (A : PacketTuple C s) (p : PacketPolynomial s)
    {K L : PacketRequest m n k b}
    {V : Set (ComplexSpace n)}
    (hnew : ∀ U, PacketRequest.NewItemDomain (polyOrdinaryTerminalCore A p) K L U → closure V ⊆ U)
    {z : ComplexSpace n} (hzV : z ∈ V)
    {c : ℝ} (hc : 0 ≤ c) (hc1 : 1 ≤ c)
    (hzK : dist z (fun j => (b j : ℂ)) < c * polySourceRadius A p (polyTransitionClosure A p K)) :
    dist z (fun j => (b j : ℂ)) < c * polySourceRadius A p (polyTransitionClosure A p L) := by
  have ha : dist z (fun j => (b j : ℂ)) < c * (1 / 8) := by
    have h8 := polySourceRadius_le_eighth A p (polyTransitionClosure A p K)
    calc dist z (fun j => (b j : ℂ)) < c * polySourceRadius A p (polyTransitionClosure A p K) := hzK
      _ ≤ c * (1 / 8) := by nlinarith [h8]
  refine lt_mul_foldr_min hc ha ?_
  intro r hr
  obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hr
  rcases polySourceDomains_transitionClosure_dichotomy A p hU with hU_old | hU_new
  · have hle := polySourceRadius_le A p (polyTransitionClosure A p K) hU_old
    calc dist z (fun j => (b j : ℂ)) < c * polySourceRadius A p (polyTransitionClosure A p K) := hzK
      _ ≤ c * keptRadius b U := by nlinarith [hle]
  · have h_subset : closure V ⊆ keptBall b U := hnew _ hU_new
    have hz_ball : z ∈ keptBall b U := h_subset (subset_closure hzV)
    rw [keptBall, Metric.mem_ball] at hz_ball
    have h_pos : 0 < keptRadius b U := by
      obtain ⟨h_open, h_germ⟩ := polySourceDomains_open_germ A p (polyTransitionClosure A p L) U hU
      exact keptRadius_pos h_open h_germ
    calc dist z (fun j => (b j : ℂ)) < keptRadius b U := hz_ball
      _ = 1 * keptRadius b U := by rw [one_mul]
      _ ≤ c * keptRadius b U := by nlinarith [hc1, h_pos]

/-- Both source boxes are retained by an itemwise fit, with no ordering of
numerical controls required. Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem payloadPolySource_keepsIn (A : PacketTuple C s) (p : PacketPolynomial s)
    (K L O : PacketRequest m n k b)
    (hsmall : O.ordinary.smaller ⊆ L.ordinary.smaller)
    (hlarge : O.ordinary.larger ⊆ L.ordinary.larger)
    (hfit : OrdinaryRoomFits (polyOrdinaryTerminalCore A p) (K.overlay O) L)
    (hold : (polyOrdinarySourceRequest A p (polyTransitionClosure A p K)).Refines O) :
    O.ordinary.smaller ⊆ (polyOrdinarySourceRequest A p (polyTransitionClosure A p L)).ordinary.smaller ∧
      O.ordinary.larger ⊆ (polyOrdinarySourceRequest A p (polyTransitionClosure A p L)).ordinary.larger := by
  rcases hold with ⟨_, _, _, _, _, _, _, _, _, _, _, hs, hl, _⟩
  have hnew : ∀ U, PacketRequest.NewItemDomain (polyOrdinaryTerminalCore A p) K L U →
      closure O.ordinary.larger ⊆ U := fun U hU => hfit.2.2 U hU
  constructor
  · intro z hz
    refine ⟨hsmall hz, ?_⟩
    have hdist : dist z (fun j => (b j : ℂ)) < 1 *
        polySourceRadius A p (polyTransitionClosure A p K) := by
      simpa only [one_mul] using Metric.mem_ball.mp (hs hz).2
    have hzlarge := O.ordinary.closure_inside (subset_closure hz)
    have hd := dist_lt_polySourceRadius_transitionClosure A p hnew hzlarge
      (by norm_num : (0 : ℝ) ≤ 1) le_rfl hdist
    exact Metric.mem_ball.mpr (by simpa only [one_mul] using hd)
  · intro z hz
    refine ⟨hlarge hz, ?_⟩
    exact Metric.mem_ball.mpr (dist_lt_polySourceRadius_transitionClosure A p hnew hz
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 2)
      (Metric.mem_ball.mp (hl hz).2))

#print axioms payloadPolySource_keepsIn

end Hilbert16.FramePolynomial

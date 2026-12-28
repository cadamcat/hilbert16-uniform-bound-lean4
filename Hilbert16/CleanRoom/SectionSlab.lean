import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NewLabelDomains
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.SectionRoomFits
import Hilbert16.CleanRoom.Tools.JointLawLaterDomainSlack
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.Retest.FormalArray
/-! # Slab rooms over the zero section

A compact set of the section whose image lies in an open set has a closed slab about it inside the
open set. A room of the section inside an old room gives an old room: a small ball, and the slab of
small radius over the larger set of the section room inside the old larger set. Its trace on the
section is the section room, and its closure lies in finitely many given open sets which contain the
section image of the closure of the section room. The domains which the fit of a room with a later
request tests, beyond the named requirements, are finitely many open sets.
Source: `03-separation.tex:91–112,1146–1162`; `04-calculus.tex:34–77,1089–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionLaw

open Set Filter Metric Hilbert16.Blueprint Hilbert16.OrdinaryProducers
open scoped Topology

variable {n : ℕ}

theorem complexify_zero_eq {a : ℕ} : complexify (0 : Space a) = 0 := by
  funext j
  simp [complexify]

theorem norm_sub_section_projection_le (z : ComplexSpace (n + 1)) :
    ‖z - complexOrdinarySection n (complexOrdinaryProjection n z)‖ ≤ ‖z (Fin.last n)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [complexOrdinarySection_apply]
  · simp [complexOrdinarySection_apply, complexOrdinaryProjection_apply]

theorem norm_projection_le (z : ComplexSpace (n + 1)) : ‖complexOrdinaryProjection n z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
    rw [complexOrdinaryProjection_apply]
    exact norm_le_pi_norm z _

/-- The tube lemma over the section. -/
theorem exists_slab_subset {Kc : Set (ComplexSpace n)} (hK : IsCompact Kc) {D : Set (ComplexSpace (n + 1))}
    (hD : IsOpen D) (h : ∀ y ∈ Kc, complexOrdinarySection n y ∈ D) :
    ∃ δ : ℝ, 0 < δ ∧ complexOrdinaryProjection n ⁻¹' Kc ∩ lastOrdinaryCoordinate n ⁻¹' closedBall (0 : ℂ) δ ⊆ D := by
  have hS : IsCompact (complexOrdinarySection n '' Kc) := hK.image (complexOrdinarySection n).continuous
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_cthickening_subset_open hD (by
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy)
  refine ⟨δ, hδ, fun z hz => hsub ?_⟩
  obtain ⟨hz1, hz2⟩ := hz
  refine mem_cthickening_of_dist_le z (complexOrdinarySection n (complexOrdinaryProjection n z)) δ _
    (mem_image_of_mem _ hz1) ?_
  rw [dist_eq_norm]
  refine (norm_sub_section_projection_le z).trans ?_
  have : lastOrdinaryCoordinate n z ∈ closedBall (0 : ℂ) δ := hz2
  rw [mem_closedBall, dist_zero_right, lastOrdinaryCoordinate_apply] at this
  exact this

/-- The tube lemma for finitely many open sets. -/
theorem exists_slab_subset_finite {Kc : Set (ComplexSpace n)} (hK : IsCompact Kc) {Ds : Set (Set (ComplexSpace (n + 1)))}
    (fin : Ds.Finite) (hopen : ∀ D ∈ Ds, IsOpen D) (h : ∀ D ∈ Ds, ∀ y ∈ Kc, complexOrdinarySection n y ∈ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D ∈ Ds,
      complexOrdinaryProjection n ⁻¹' Kc ∩ lastOrdinaryCoordinate n ⁻¹' closedBall (0 : ℂ) δ ⊆ D := by
  obtain ⟨δ, hδ, hsub⟩ := exists_slab_subset hK (fin.isOpen_biInter hopen) (fun y hy => mem_iInter₂.mpr fun D hD => h D hD y hy)
  exact ⟨δ, hδ, fun D hD => hsub.trans (biInter_subset_of_mem hD)⟩

/-! ### The slab room -/

section Slab

variable (Rr : OrdinaryRoom n 0) (Wa : OrdinaryRoom (n + 1) 0) (δ r : ℝ)

theorem room_smaller_subset_larger {a : ℕ} (O : OrdinaryRoom a 0) : O.smaller ⊆ O.larger :=
  fun _ h => O.closure_inside (subset_closure h)

variable {Rr Wa δ r}

theorem ball_subset_slab (hr : 0 < r) (hW : ball (0 : ComplexSpace (n + 1)) (2 * r) ⊆ Wa.smaller)
    (hR : ball (0 : ComplexSpace n) (2 * r) ⊆ Rr.smaller) (hrδ : 2 * r < δ) :
    ball (0 : ComplexSpace (n + 1)) (2 * r) ⊆ thickenedOrdinarySet n Rr.larger δ ∩ Wa.larger := by
  intro z hz
  have hz' : ‖z‖ < 2 * r := by simpa using hz
  refine ⟨⟨room_smaller_subset_larger Rr (hR ?_), ?_⟩, room_smaller_subset_larger Wa (hW hz)⟩
  · simpa using (norm_projection_le z).trans_lt hz'
  · exact (norm_le_pi_norm z _).trans_lt (hz'.trans hrδ)

/-- The slab room of radius `δ` over a section room inside an old room, with a ball of radius `r`. -/
def slabRoom (hr : 0 < r) (hW : ball (0 : ComplexSpace (n + 1)) (2 * r) ⊆ Wa.smaller)
    (hR : ball (0 : ComplexSpace n) (2 * r) ⊆ Rr.smaller) (hrδ : 2 * r < δ) : OrdinaryRoom (n + 1) 0 where
  smaller := ball 0 r
  larger := thickenedOrdinarySet n Rr.larger δ ∩ Wa.larger
  smaller_open := isOpen_ball
  larger_open := (thickenedOrdinarySet_open n Rr.larger_open δ).inter Wa.larger_open
  smaller_convex := convex_ball 0 r
  larger_convex := (thickenedOrdinarySet_convex n Rr.larger_convex δ).inter Wa.larger_convex
  contains_germ := by
    rw [show (fun j => ((0 : Space (n + 1)) j : ℂ)) = 0 from complexify_zero_eq]
    exact mem_ball_self hr
  compact_closure := by
    rw [closure_ball 0 hr.ne']
    exact isCompact_closedBall 0 r
  larger_compact_closure :=
    Wa.larger_compact_closure.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
  closure_inside := by
    refine (closure_ball_subset_closedBall).trans ?_
    refine (closedBall_subset_ball (by linarith)).trans (ball_subset_slab hr hW hR hrδ)
  slack := r
  slack_positive := hr
  slack_ball := by
    intro x hx y hy
    have hx' : ‖x‖ ≤ r := by
      have := closure_ball_subset_closedBall hx
      simpa using this
    have hy' : ‖y - x‖ < r := by simpa [dist_eq_norm] using hy
    refine ball_subset_slab hr hW hR hrδ ?_
    have : ‖y‖ < 2 * r := by
      calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ < 2 * r := by linarith
    simpa using this

variable (hr : 0 < r) (hW : ball (0 : ComplexSpace (n + 1)) (2 * r) ⊆ Wa.smaller)
  (hR : ball (0 : ComplexSpace n) (2 * r) ⊆ Rr.smaller) (hrδ : 2 * r < δ)

theorem slabRoom_smaller : (slabRoom hr hW hR hrδ).smaller ⊆ Wa.smaller :=
  (ball_subset_ball (by linarith)).trans hW

theorem slabRoom_larger : (slabRoom hr hW hR hrδ).larger ⊆ Wa.larger := inter_subset_right

theorem slabRoom_section_smaller : complexOrdinarySection n ⁻¹' (slabRoom hr hW hR hrδ).smaller ⊆ Rr.smaller := by
  intro y hy
  change complexOrdinarySection n y ∈ ball 0 r at hy
  rw [mem_ball, dist_zero_right, complexOrdinarySection_norm] at hy
  exact hR (by rw [mem_ball, dist_zero_right]; linarith)

theorem slabRoom_section_larger : complexOrdinarySection n ⁻¹' (slabRoom hr hW hR hrδ).larger ⊆ Rr.larger := by
  intro y hy
  have := hy.1.1
  rwa [complexOrdinaryProjection_section] at this

theorem section_mem_slabRoom (hWl : Rr.larger ⊆ complexOrdinarySection n ⁻¹' Wa.larger) :
    Rr.larger ⊆ complexOrdinarySection n ⁻¹' (slabRoom hr hW hR hrδ).larger := by
  intro y hy
  refine ⟨⟨by rw [complexOrdinaryProjection_section]; exact hy, ?_⟩, hWl hy⟩
  have : complexOrdinarySection n y (Fin.last n) = 0 := by simp [complexOrdinarySection_apply]
  rw [this, norm_zero]
  linarith

theorem slabRoom_projection : (slabRoom hr hW hR hrδ).larger ⊆ complexOrdinaryProjection n ⁻¹' Rr.larger :=
  fun _ hz => hz.1.1

theorem closure_slabRoom_subset :
    closure (slabRoom hr hW hR hrδ).larger ⊆
      complexOrdinaryProjection n ⁻¹' closure Rr.larger ∩ lastOrdinaryCoordinate n ⁻¹' closedBall (0 : ℂ) δ :=
  (closure_mono inter_subset_left).trans (thickenedOrdinarySet_closure_subset n Rr.larger δ)

end Slab

/-- Radii for a slab room below a given radius. -/
theorem exists_slab_radius (Rr : OrdinaryRoom n 0) (Wa : OrdinaryRoom (n + 1) 0) {δ : ℝ} (hδ : 0 < δ)
    (hW0 : (0 : ComplexSpace (n + 1)) ∈ Wa.smaller) :
    ∃ r : ℝ, 0 < r ∧ ball (0 : ComplexSpace (n + 1)) (2 * r) ⊆ Wa.smaller ∧
      ball (0 : ComplexSpace n) (2 * r) ⊆ Rr.smaller ∧ 2 * r < δ := by
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.mp Wa.smaller_open 0 hW0
  have hR0 : (0 : ComplexSpace n) ∈ Rr.smaller := by
    have := Rr.contains_germ
    rwa [show (fun j => ((0 : Space n) j : ℂ)) = 0 from complexify_zero_eq] at this
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.mp Rr.smaller_open 0 hR0
  refine ⟨min ε₁ (min ε₂ δ) / 4, by positivity, (ball_subset_ball ?_).trans h₁, (ball_subset_ball ?_).trans h₂, ?_⟩
  · have := min_le_left ε₁ (min ε₂ δ); linarith
  · have := min_le_right ε₁ (min ε₂ δ); have := min_le_left ε₂ δ; linarith
  · have := min_le_right ε₁ (min ε₂ δ); have := min_le_right ε₂ δ; linarith

/-! ### The domains of a fit -/

section Domains

variable {Tag : Type} {m k : ℕ} {F : FlagSignature m k} (K : PacketCore Tag F (n + 1) 0)
  (R R' : PacketRequest m (n + 1) k (0 : Space (n + 1)))

/-- The domains which the fit of a room with a later request tests, beyond the named requirements. -/
def fitDomains : Set (Set (ComplexSpace (n + 1))) :=
  {D | (∃ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m), PacketRequest.NewLabel K R R' sign α ∧
      D = (K.coefficient sign (α.terminalExponent hα)).domain) ∨ PacketRequest.NewItemDomain K R R' D}

theorem fitDomains_finite : (fitDomains K R R').Finite := by
  let covered : List (Set (ComplexSpace (n + 1))) :=
    R'.labels.toList.flatMap (PacketRequest.labelTerminalDomains K) ++
    R'.domainUses.flatMap (fun u => PacketRequest.labelTerminalDomains K (u.sign, u.label)) ++
    R'.transitions.flatMap (PacketRequest.transitionWindowDomains K) ++
    R'.transitions.flatMap K.transitionDomains ++ R'.labels.toList.flatMap K.labelDomains ++
    R'.domainUses.flatMap K.useDomains
  apply covered.finite_toSet.subset
  intro D hD
  change D ∈ covered
  simp only [covered, List.mem_append, List.mem_flatMap, Finset.mem_toList]
  rcases hD with ⟨sign, α, hα, hnew, rfl⟩ | hitem
  · rcases PacketRequest.newLabel_domain_mem K hα hnew with ⟨x, hx, -, hmem⟩ | ⟨u, hu, -, hmem⟩ | ⟨t, ht, -, hmem⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hx, hmem⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨u, hu, hmem⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨t, ht, hmem⟩)))
  · rcases hitem with ⟨t, ht, -, hmem⟩ | ⟨x, hx, -, hmem⟩ | ⟨u, hu, -, hmem⟩
    · exact Or.inl (Or.inl (Or.inr ⟨t, ht, hmem⟩))
    · exact Or.inl (Or.inr ⟨x, hx, hmem⟩)
    · exact Or.inr ⟨u, hu, hmem⟩

theorem fitDomains_open : ∀ D ∈ fitDomains K R R', IsOpen D := by
  rintro D (⟨sign, α, hα, -, rfl⟩ | ⟨t, -, -, hmem⟩ | ⟨x, -, -, hmem⟩ | ⟨u, -, -, hmem⟩)
  · exact (K.coefficient sign (α.terminalExponent hα)).domain_open
  · exact K.transitionDomains_open t D hmem
  · exact K.labelDomains_open x D hmem
  · exact K.useDomains_open u D hmem

end Domains

#print axioms exists_slab_subset_finite
#print axioms slabRoom
#print axioms fitDomains_finite

end Hilbert16.CleanRoom.SectionLaw

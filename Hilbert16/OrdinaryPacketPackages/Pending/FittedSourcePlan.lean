import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.InitialSourceFloor
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # The fitted room of an initial source plan

A source plan keeps its finite items, controls, comparisons and truncations when its room is
replaced by another room inside the original smaller box, in the real ordinary domain and within
distance one of the germ (`InitialSourcePlan.withRoom`). The fitted source plan of a request takes
the source floor of the request's room (one canonical room inside the smaller box and that domain,
chosen from the room alone and monotone in it) and cuts it to the ball about the germ of a given
radius. A caller chooses the radius from finitely many fixed item keys of the request, so the
fitted room shrinks only when the request adds items or its room shrinks.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158. -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The open set in which a source plan places its room: the complex points within distance one
of the germ whose real parts lie in the ordinary domain of the core. -/
def sourceRoomDomain (C : PacketCore Tag F n b) : Set (ComplexSpace n) :=
  ((fun z : ComplexSpace n => fun j => (z j).re) ⁻¹' C.ordinaryDomain) ∩
    Metric.ball (fun j => (b j : ℂ)) 1

theorem sourceRoomDomain_open (C : PacketCore Tag F n b) : IsOpen (sourceRoomDomain C) :=
  (C.ordinaryDomain_open.preimage (continuous_pi fun j =>
    Complex.continuous_re.comp (continuous_apply j))).inter Metric.isOpen_ball

theorem germ_mem_sourceRoomDomain (C : PacketCore Tag F n b) :
    (fun j => (b j : ℂ)) ∈ sourceRoomDomain C := by
  constructor
  · simpa only [mem_preimage, Complex.ofReal_re] using C.ordinary_contains
  · exact Metric.mem_ball_self zero_lt_one

/-- The source floor of an ordinary room: the monotone room of `initialSourceFloor_exists` for the
source domain of the core. -/
def sourceFloor (C : PacketCore Tag F n b) : OrdinaryRoom n b → OrdinaryRoom n b :=
  (initialSourceFloor_exists (sourceRoomDomain C) (sourceRoomDomain_open C)
    (germ_mem_sourceRoomDomain C)).choose

theorem sourceFloor_closure (C : PacketCore Tag F n b) (O : OrdinaryRoom n b) :
    closure (sourceFloor C O).larger ⊆ O.smaller ∩ sourceRoomDomain C :=
  ((initialSourceFloor_exists (sourceRoomDomain C) (sourceRoomDomain_open C)
    (germ_mem_sourceRoomDomain C)).choose_spec.1 O).1

theorem sourceFloor_bound (C : PacketCore Tag F n b) (O : OrdinaryRoom n b) :
    ∀ z ∈ (sourceFloor C O).larger, ‖z‖ ≤ ‖(fun j => (b j : ℂ))‖ + 1 :=
  ((initialSourceFloor_exists (sourceRoomDomain C) (sourceRoomDomain_open C)
    (germ_mem_sourceRoomDomain C)).choose_spec.1 O).2

/-- The source floor is monotone in the smaller box of the room. -/
theorem sourceFloor_mono (C : PacketCore Tag F n b) {O O' : OrdinaryRoom n b}
    (h : O'.smaller ⊆ O.smaller) :
    (sourceFloor C O').smaller ⊆ (sourceFloor C O).smaller ∧
      (sourceFloor C O').larger ⊆ (sourceFloor C O).larger :=
  (initialSourceFloor_exists (sourceRoomDomain C) (sourceRoomDomain_open C)
    (germ_mem_sourceRoomDomain C)).choose_spec.2 O O' h

/-- The source plan `P` on the room `O`: the finite items, controls, comparisons and truncations of
`P`, the room `O` inside the original smaller box, in the real ordinary domain and within distance
one of the germ, and the norm bound `M` of `O`. No subroom relation to the room of `P` is used.
See 03-separation.tex:91–112 and 04-calculus.tex:34–39,46–57,73–77. -/
def InitialSourcePlan.withRoom {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : InitialSourcePlan C R) (O : OrdinaryRoom n b) (hrange : O.larger ⊆ R.ordinary.smaller)
    (hsource : ∀ t : Space n, (fun j => (t j : ℂ)) ∈ O.larger → t ∈ C.ordinaryDomain)
    (hunit : ∀ z ∈ O.larger, dist z (fun j => (b j : ℂ)) < 1)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ z ∈ O.larger, ‖z‖ ≤ M) : InitialSourcePlan C R where
  working := P.working.withRoom O
  refines := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -, h14⟩ := P.refines
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      fun x hx => hrange (O.closure_inside (subset_closure hx)),
      fun x hx => R.ordinary.closure_inside (subset_closure (hrange hx)), h14⟩
  comparisons := P.comparisons
  comparisons_clockFree := P.comparisons_clockFree
  buffer_requests := P.buffer_requests
  safe_interval := P.safe_interval
  collar_window := P.collar_window
  truncation := P.truncation
  truncation_terms := P.truncation_terms
  child_use := P.child_use
  backgroundTruncation := P.backgroundTruncation
  backgroundTruncation_terms := P.backgroundTruncation_terms
  background_child_use := P.background_child_use
  retained_joins := P.retained_joins
  ordinary_range := hrange
  ordinary_source := hsource
  ordinary_unit_radius := hunit
  zero_prefix_requested := P.zero_prefix_requested
  parent_requested := P.parent_requested
  truncation_positive := P.truncation_positive
  background_truncation_positive := P.background_truncation_positive
  normBound := M
  normBound_positive := hM
  ordinary_bound := hbound

/-- The fitted source plan of `R` at radius `ρ`: the source plan of `R` on the source floor of the
room of `R` cut to the ball about the germ of radius `ρ`.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158. -/
def fittedSourcePlan (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (ρ : ℝ)
    (hρ : 0 < ρ) : InitialSourcePlan C R :=
  InitialSourcePlan.withRoom (buildInitialSourcePlan C R) (ballRoom (sourceFloor C R.ordinary) ρ hρ)
    (fun _ hz => (sourceFloor_closure C R.ordinary (subset_closure hz.1)).1)
    (fun t ht => by
      simpa only [mem_preimage, Complex.ofReal_re] using
        (sourceFloor_closure C R.ordinary (subset_closure ht.1)).2.1)
    (fun _ hz => Metric.mem_ball.mp (sourceFloor_closure C R.ordinary (subset_closure hz.1)).2.2)
    (‖(fun j => (b j : ℂ))‖ + 1) (by positivity)
    (fun z hz => sourceFloor_bound C R.ordinary z hz.1)

/-- The working request of the fitted source plan is the working request of the source plan on
the fitted room. -/
theorem fittedSourcePlan_working (C : PacketCore Tag F n b) (R : PacketRequest m n k b) (ρ : ℝ)
    (hρ : 0 < ρ) :
    (fittedSourcePlan C R ρ hρ).working =
      (buildInitialSourcePlan C R).working.withRoom (ballRoom (sourceFloor C R.ordinary) ρ hρ) :=
  rfl

end Hilbert16.OrdinaryPacketPackages

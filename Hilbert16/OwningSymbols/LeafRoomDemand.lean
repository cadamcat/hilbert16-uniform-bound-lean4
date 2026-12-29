import Hilbert16.OwningSymbols.Pending.LeafRoomSpec
/-!
# Demands cut into the terminal coefficient domains of several atlases

A tail built from other tails (a product, a sum, a derivative) meets the terminal
children of their transitions at the last band. A terminal raw is its ordinary
coefficient on the coefficient's domain, so along tests whose ordinary room lies in a
closed ball inside those domains its jets are bounded by compactness. Cutting a
demand successively by `leafRoomRequest` for each atlas keeps every finite demand
and control, so the facts of the demand carry over to the cut one.
Source: 03-separation.tex:62–76,91–112; 04-calculus.tex:90–109,157–158,280–303.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The request cut successively into the terminal coefficient domains of the atlases
of a list, at its terminal labels. -/
def leafRoomRequestAll (Vs : List (PacketAtlas Tag F n b)) (R : PacketRequest m n k b) :
    PacketRequest m n k b :=
  Vs.foldr leafRoomRequest R

theorem leafRoomRequestAll_labels (Vs : List (PacketAtlas Tag F n b))
    (R : PacketRequest m n k b) : (leafRoomRequestAll Vs R).labels = R.labels := by
  induction Vs with
  | nil => rfl
  | cons V Vs ih => exact ih

theorem leafRoomRequestAll_refines (Vs : List (PacketAtlas Tag F n b))
    (R : PacketRequest m n k b) : R.Refines (leafRoomRequestAll Vs R) := by
  induction Vs with
  | nil => exact PacketRequest.refines_refl R
  | cons V Vs ih => exact ih.trans (leafRoomRequest_refines V _)

theorem leafRoomRequestAll_raiseSideWeight (Vs : List (PacketAtlas Tag F n b))
    (R : PacketRequest m n k b) (W : ℝ) :
    leafRoomRequestAll Vs (R.raiseSideWeight W) = (leafRoomRequestAll Vs R).raiseSideWeight W := by
  induction Vs with
  | nil => rfl
  | cons V Vs ih =>
    change leafRoomRequest V (leafRoomRequestAll Vs (R.raiseSideWeight W)) =
      (leafRoomRequest V (leafRoomRequestAll Vs R)).raiseSideWeight W
    rw [ih, (leafRoomRequest_spec V).2.1]

/-- For every atlas of the list and every terminal label of the request, the larger
ordinary room of the cut request lies in a ball whose triple closed ball is inside the
coefficient domain. -/
theorem leafRoomRequestAll_terminal {Vs : List (PacketAtlas Tag F n b)}
    {V : PacketAtlas Tag F n b} (hV : V ∈ Vs) (R : PacketRequest m n k b) (sign : Bool)
    (ν : Space m) (hmem : (sign, PacketLabel.leaf m ν) ∈ R.labels) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (leafRoomRequestAll Vs R).ordinary.larger ⊆ Metric.ball (germPoint b) (2 * ρ) ∧
      Metric.closedBall (germPoint b) (3 * ρ) ⊆ (V.coefficient sign ν).domain := by
  induction Vs with
  | nil => cases hV
  | cons U Vs ih =>
    rcases List.mem_cons.mp hV with rfl | hV
    · exact (leafRoomRequest_spec V).2.2.2 (leafRoomRequestAll Vs R) sign ν
        (by rw [leafRoomRequestAll_labels]; exact hmem)
    · obtain ⟨ρ, hρ, h1, h2⟩ := ih hV
      exact ⟨ρ, hρ, ((leafRoomRequest_refines U _).2.2.2.2.2.2.2.2.2.2.2.2.1).trans h1, h2⟩

end Hilbert16.OwningSymbols

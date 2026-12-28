import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.BackgroundLeaves
import Hilbert16.FramePolynomial.BackgroundRooms
import Hilbert16.OwningSymbols.FiniteRequestUnion
/-! # Containment of the fixed background coefficient rooms -/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- The fitted room is the right fold of the fixed coefficient rooms onto the
input room cut by the fixed bounded room. -/
private def frameBackgroundFittedFold (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) (leaves : List (Fin m × Bool × Space m)) :
    OrdinaryRoom n b :=
  leaves.foldr
    (fun (x : Fin m × Bool × Space m) (O : OrdinaryRoom n b) =>
      OwningSymbols.roomInter (frameBackgroundCoefficientRoom C x) O)
    (OwningSymbols.roomInter R.ordinary (frameBackgroundBoundRoom n b))

/- Induct on the list of terminal leaves in `frameBackgroundFittedRoom`.
Each `roomInter` intersects both boxes; its right component carries the induction.
For leaf membership, split membership in a cons and use the left component
at the head or the induction hypothesis for the tail. -/
private theorem frameBackgroundFittedFold_contained (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) (leaves : List (Fin m × Bool × Space m)) :
    (frameBackgroundFittedFold C R leaves).smaller ⊆ R.ordinary.smaller ∧
    (frameBackgroundFittedFold C R leaves).larger ⊆ R.ordinary.larger ∧
    (frameBackgroundFittedFold C R leaves).smaller ⊆ (frameBackgroundBoundRoom n b).smaller ∧
    (frameBackgroundFittedFold C R leaves).larger ⊆ (frameBackgroundBoundRoom n b).larger ∧
    ∀ x ∈ leaves,
      (frameBackgroundFittedFold C R leaves).smaller ⊆
        (frameBackgroundCoefficientRoom C x).smaller ∧
      (frameBackgroundFittedFold C R leaves).larger ⊆
        (frameBackgroundCoefficientRoom C x).larger := by
  induction leaves with
  | nil =>
    have hsmaller : (frameBackgroundFittedFold C R []).smaller =
        R.ordinary.smaller ∩ (frameBackgroundBoundRoom n b).smaller := by
      unfold frameBackgroundFittedFold
      rfl
    have hlarger : (frameBackgroundFittedFold C R []).larger =
        R.ordinary.larger ∩ (frameBackgroundBoundRoom n b).larger := by
      unfold frameBackgroundFittedFold
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hsmaller]; exact inter_subset_left
    · rw [hlarger]; exact inter_subset_left
    · rw [hsmaller]; exact inter_subset_right
    · rw [hlarger]; exact inter_subset_right
    · intro _ hx
      cases hx
  | cons y ys ih =>
    have hsmaller : (frameBackgroundFittedFold C R (y :: ys)).smaller =
        (frameBackgroundCoefficientRoom C y).smaller ∩
          (frameBackgroundFittedFold C R ys).smaller := by
      unfold frameBackgroundFittedFold
      rfl
    have hlarger : (frameBackgroundFittedFold C R (y :: ys)).larger =
        (frameBackgroundCoefficientRoom C y).larger ∩
          (frameBackgroundFittedFold C R ys).larger := by
      unfold frameBackgroundFittedFold
      rfl
    obtain ⟨hs, hl, hbs, hbl, hmem⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hsmaller]; exact inter_subset_right.trans hs
    · rw [hlarger]; exact inter_subset_right.trans hl
    · rw [hsmaller]; exact inter_subset_right.trans hbs
    · rw [hlarger]; exact inter_subset_right.trans hbl
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨?_, ?_⟩
        · rw [hsmaller]; exact inter_subset_left
        · rw [hlarger]; exact inter_subset_left
      · refine ⟨?_, ?_⟩
        · rw [hsmaller]; exact inter_subset_right.trans (hmem x hx).1
        · rw [hlarger]; exact inter_subset_right.trans (hmem x hx).2

/-- The fitted room lies in the input room, the fixed bounded room and each
coefficient room used by the request.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–109. -/
theorem frameBackgroundFittedRoom_contained (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) :
    (frameBackgroundFittedRoom C R).smaller ⊆ R.ordinary.smaller ∧
    (frameBackgroundFittedRoom C R).larger ⊆ R.ordinary.larger ∧
    (frameBackgroundFittedRoom C R).smaller ⊆ (frameBackgroundBoundRoom n b).smaller ∧
    (frameBackgroundFittedRoom C R).larger ⊆ (frameBackgroundBoundRoom n b).larger ∧
    ∀ x ∈ frameBackgroundTerminalLeaves C R,
      (frameBackgroundFittedRoom C R).smaller ⊆ (frameBackgroundCoefficientRoom C x).smaller ∧
      (frameBackgroundFittedRoom C R).larger ⊆ (frameBackgroundCoefficientRoom C x).larger := by
  exact frameBackgroundFittedFold_contained C R (frameBackgroundTerminalLeaves C R)

end Hilbert16.FramePolynomial

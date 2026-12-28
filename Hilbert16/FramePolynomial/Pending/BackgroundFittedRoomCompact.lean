import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.BackgroundLeaves
import Hilbert16.FramePolynomial.BackgroundRooms
import Hilbert16.FramePolynomial.Pending.BackgroundFittedRoomContained
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.Retest.FormalArray
/-! # Compact envelopes of the fixed background coefficient rooms -/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The fold of coefficient rooms against the fixed bounded room has one compact
envelope inside every listed coefficient domain. The bounded-room envelope is
the starting set, so an empty leaf list still has a compact set. -/
private theorem frameBackgroundFitted_fold_compact
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (xs : List (Fin m × Bool × Space m)) :
    ∃ K : Set (ComplexSpace n), IsCompact K ∧
      (xs.foldr (fun x O => OwningSymbols.roomInter (frameBackgroundCoefficientRoom C x) O)
        (OwningSymbols.roomInter R.ordinary (frameBackgroundBoundRoom n b))).larger ⊆ K ∧
      ∀ x ∈ xs,
        K ⊆ ((C.backgroundAtlas x.1).coefficient x.2.1 x.2.2).domain := by
  obtain ⟨Kb, hKb, -, hbound⟩ :=
    canonicalRoom_larger_subset_compact (univ : Set (ComplexSpace n)) isOpen_univ
      (mem_univ (fun j => (b j : ℂ)))
  have hbound' : (frameBackgroundBoundRoom n b).larger ⊆ Kb := by
    simpa only [frameBackgroundBoundRoom] using hbound
  have hbase :
      (OwningSymbols.roomInter R.ordinary (frameBackgroundBoundRoom n b)).larger ⊆ Kb :=
    inter_subset_right.trans hbound'
  induction xs with
  | nil =>
      refine ⟨Kb, hKb, hbase, ?_⟩
      intro _ hx
      cases hx
  | cons y ys ih =>
      obtain ⟨Ky, hKy, hKyDom, hylarger⟩ :=
        canonicalRoom_larger_subset_compact
          ((C.backgroundAtlas y.1).coefficient y.2.1 y.2.2).domain
          ((C.backgroundAtlas y.1).coefficient y.2.1 y.2.2).domain_open
          ((C.backgroundAtlas y.1).coefficient y.2.1 y.2.2).contains_germ
      have hylarger' : (frameBackgroundCoefficientRoom C y).larger ⊆ Ky := by
        simpa only [frameBackgroundCoefficientRoom] using hylarger
      obtain ⟨K, hK, hfit, hdom⟩ := ih
      refine ⟨K ∩ Ky, hK.inter hKy, ?_, ?_⟩
      · intro z hz
        exact ⟨hfit hz.2, hylarger' hz.1⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact inter_subset_right.trans hKyDom
        · exact inter_subset_left.trans (hdom x hx)

/- `canonicalRoom_larger_subset_compact` gives one compact envelope for the
fixed bounded room and one for each of the finitely many coefficient rooms.
Intersect these envelopes, starting with the bounded room's envelope.
Containment supplies the range inclusion; each coefficient envelope lies
in its actual coefficient domain. The empty leaf list still has its first envelope. -/
/-- The fitted background room has one compact envelope within every terminal
coefficient domain of its request, including requests with no terminal leaves.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–50,101–109. -/
theorem frameBackgroundFittedRoom_compact (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) :
    ∃ K : Set (ComplexSpace n), IsCompact K ∧
      (frameBackgroundFittedRoom C R).larger ⊆ K ∧
      ∀ x ∈ frameBackgroundTerminalLeaves C R,
        K ⊆ ((C.backgroundAtlas x.1).coefficient x.2.1 x.2.2).domain := by
  simpa only [frameBackgroundFittedRoom] using
    frameBackgroundFitted_fold_compact C R (frameBackgroundTerminalLeaves C R)

end Hilbert16.FramePolynomial

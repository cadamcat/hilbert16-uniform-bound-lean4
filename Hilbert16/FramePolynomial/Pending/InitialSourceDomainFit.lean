import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.BackgroundItems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.SourceItemCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.Retest.FormalArray
/-! # Ordinary fits for the initial-source item domains of a frame polynomial -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus Set
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/- Unpack the same initial-source assignment.
Split NewBaseItemDomain into transition, label and use cases.
Use the ordinary fit's coefficient clause for terminal and window domains.
Use its item clause for the original lists and the appended assignment.
Keep the same polynomial tree and coefficients throughout. -/
/-- A fitted frame-polynomial room lies in every base item domain of the
same initial-source assignment at the original request pair.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–313. -/
theorem framePolyInitialSourceDomain_fit (A : PacketTuple C s) (p : PacketPolynomial s)
    (K L O : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits (framePolyCore A p) (K.overlay O) L)
    (U : Set (ComplexSpace n))
    (hU : PacketRequest.NewBaseItemDomain (polyOrdinaryTerminalCore A p)
      (framePolyInitialSourceDomains A p) K L U) :
    closure O.ordinary.larger ⊆ U := by
  rcases hU with ⟨t, ht, hnt, hU⟩ | ⟨x, hx, hnx, hU⟩ | ⟨u, hu, hnu, hU⟩
  · rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_append.mp hU with hU | hU
      · rw [PacketRequest.transitionWindowDomains] at hU
        split at hU
        · rename_i hfin
          rw [Finset.mem_toList, hfin.mem_toFinset] at hU
          obtain ⟨sign, α, hα, a, ha, hcases, rfl⟩ := hU
          exact hfit.1 sign α hα (Or.inr (Or.inr ⟨t, ht, hnt, a, ha, hcases⟩))
        · simp at hU
      · apply hfit.2.2 U
        refine Or.inl ⟨t, ht, hnt, ?_⟩
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hU))
    · apply hfit.2.2 U
      exact Or.inl ⟨t, ht, hnt, List.mem_append_left _ (List.mem_append_right _ hU)⟩
  · rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_append.mp hU with hU | hU
      · by_cases hlast : x.2.1 = Fin.last m
        · simp only [PacketRequest.labelTerminalDomains, dif_pos hlast,
            List.mem_singleton] at hU
          subst U
          exact hfit.1 x.1 x.2 hlast (Or.inl ⟨hx, hnx⟩)
        · simp [PacketRequest.labelTerminalDomains, hlast] at hU
      · exact hfit.2.2 U (Or.inr (Or.inl
          ⟨x, hx, hnx, List.mem_append_left _ (List.mem_append_left _ hU)⟩))
    · exact hfit.2.2 U (Or.inr (Or.inl
        ⟨x, hx, hnx, List.mem_append_left _ (List.mem_append_right _ hU)⟩))
  · rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_append.mp hU with hU | hU
      · by_cases hlast : u.label.1 = Fin.last m
        · simp only [PacketRequest.labelTerminalDomains, dif_pos hlast,
            List.mem_singleton] at hU
          subst U
          exact hfit.1 u.sign u.label hlast (Or.inr (Or.inl ⟨u, hu, hnu, rfl, rfl⟩))
        · simp [PacketRequest.labelTerminalDomains, hlast] at hU
      · apply hfit.2.2 U
        exact Or.inr (Or.inr ⟨u, hu, hnu, List.mem_append_left _ (List.mem_append_left _ hU)⟩)
    · apply hfit.2.2 U
      exact Or.inr (Or.inr ⟨u, hu, hnu, List.mem_append_left _ (List.mem_append_right _ hU)⟩)

end Hilbert16.FramePolynomial

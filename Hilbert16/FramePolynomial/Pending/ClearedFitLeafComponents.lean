import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.FormalArray
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.OneRateLayers
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- The larger ordinary room is convex and contains the germ point. The
terminal use and label clauses of the cleared fit put it in each coefficient
domain. Intersect with hU and apply subset_connectedComponentIn for each
factor of leafComponentRoom. No explicit ordinary requirement is inferred.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–109. -/
/-- Cleared coefficient fits put the whole larger box in the components of
the same terminal coefficients inside the prescribed set. -/
theorem frameClearedOrdinaryFit_leafComponents
    (C : PacketCore Tag F n b) (O : OrdinaryRoom n b)
    (W : PacketRequest m n k b) (U : Set (ComplexSpace n))
    (hU : O.larger ⊆ U)
    (hfit : OrdinaryRoomFits C (PacketRequest.empty O)
      { W with ordinaryDomainRequirements := [] }) :
    O.larger ⊆ leafComponentRoom C.toPacketAtlas W U := by
  classical
  have hg : (fun j => (b j : ℂ)) ∈ O.larger :=
    O.closure_inside (subset_closure O.contains_germ)
  intro x hx
  simp only [leafComponentRoom, Set.mem_inter_iff, Set.mem_iInter₂]
  constructor
  · intro u hu
    split_ifs with h
    · apply O.larger_convex.isPreconnected.subset_connectedComponentIn hg ?_ hx
      intro y hy
      refine ⟨?_, hU hy⟩
      exact hfit.1 u.sign u.label h
        (Or.inr (Or.inl ⟨u, hu, by simp [PacketRequest.empty], rfl, rfl⟩))
        (subset_closure hy)
    · exact Set.mem_univ x
  · intro l hl
    split_ifs with h
    · apply O.larger_convex.isPreconnected.subset_connectedComponentIn hg ?_ hx
      intro y hy
      refine ⟨?_, hU hy⟩
      exact hfit.1 l.1 l.2 h (Or.inl ⟨hl, by simp [PacketRequest.empty]⟩)
        (subset_closure hy)
    · exact Set.mem_univ x

end Hilbert16.FramePolynomial

import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.ContextBaseGuardNewItemFit
import Hilbert16.FramePolynomial.GeneratedSourceRequest
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Read the SAME original polynomialInitialSource_domains_exists witness.
Its generated-domain charge is a new base domain of the terminal core.
Embed those complete base lists into the original frame core by literal
append membership, then apply the fixed-guard new-base fit.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
/-- The actual generated source charges each new raw context domain to its fixed guard. -/
theorem framePolyGeneratedContextGuard_fit {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (K L O : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits
      (frameContextBaseGuardCore (framePolyCore A p) (framePolyInitialSourceDomains A p)) (K.overlay O) L)
    (U : Set (ComplexSpace n))
    (hnew : PacketRequest.NewItemDomain C
      (frameBackgroundSourceRequest C (polyOrdinarySourceRequest A p (polyTransitionClosure A p K)))
      (frameBackgroundSourceRequest C (polyOrdinarySourceRequest A p (polyTransitionClosure A p L))) U) :
    closure O.ordinary.larger ⊆ frameContextDomainGuard b U := by
  have hbase : PacketRequest.NewBaseItemDomain (polyOrdinaryTerminalCore A p)
      (framePolyInitialSourceDomains A p) K L U :=
    ((Classical.choose_spec
      (Hilbert16.OrdinaryPacketPackages.polynomialInitialSource_domains_exists A p)).2.2.2 K L).2.2 U hnew
  refine frameContextBaseGuardCore_newBaseFit (framePolyCore A p)
    (framePolyInitialSourceDomains A p) K L O hfit U ?_
  rcases hbase with ⟨t, htL, htK, hU⟩ | ⟨x, hxL, hxK, hU⟩ | ⟨u, huL, huK, hU⟩
  · refine Or.inl ⟨t, htL, htK, ?_⟩
    rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_append.mp hU with hU | hU
      · exact List.mem_append_left _ (List.mem_append_left _ hU)
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hU))))
    · exact List.mem_append_right _ hU
  · refine Or.inr (Or.inl ⟨x, hxL, hxK, ?_⟩)
    rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_append.mp hU with hU | hU
      · exact List.mem_append_left _ (List.mem_append_left _ hU)
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_append_left _ hU)))
    · exact List.mem_append_right _ hU
  · refine Or.inr (Or.inr ⟨u, huL, huK, ?_⟩)
    rcases List.mem_append.mp hU with hU | hU
    · rcases List.mem_append.mp hU with hU | hU
      · exact List.mem_append_left _ (List.mem_append_left _ hU)
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_left _ (List.mem_append_left _ hU)))
    · exact List.mem_append_right _ hU

end Hilbert16.FramePolynomial

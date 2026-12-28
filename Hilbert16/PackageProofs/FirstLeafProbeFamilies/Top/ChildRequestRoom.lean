import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.Retest.FormalArray
/-!
# Room fits for the actual finite child requests

The common item room includes each new label, both transition windows, and
both collar uses. No further choice of ordinary room depends on the join
precision or on the member of the test family.
Source: 03-separation.tex:91–112,1065–1116,1146–1162,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Hilbert16.Blueprint Set
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every selected or earlier child request fits the original common item room. -/
theorem probeChildRequest_room_fits (C : PacketCore Tag F n b) (ell : Space m)
    (R : PacketRequest m n k b) (p : Fin m) (a ε : ℝ) (hε : 0 < ε)
    (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    (items : ∀ U ∈ firstLeafItemDomains C ell, closure R.ordinary.larger ⊆ U) :
    OrdinaryRoomFits C R (probeChildRequest C ell R p a ε hε) := by
  classical
  have fits : ∀ U ∈ probeChildDomains C ell p a, closure R.ordinary.larger ⊆ U :=
    fun U hU => items U (probeChildDomains_item_mem C ell p a ha hU)
  have coeff (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
      (hx : (sign, α) ∈ probeChildLabels C ell p a) :
      closure R.ordinary.larger ⊆ (C.coefficient sign (α.terminalExponent hα)).domain := by
    apply fits
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨(sign, α), by simpa using hx, List.mem_append_left _ ?_⟩
    simp [PacketRequest.labelTerminalDomains, hα]
  have label (x : Bool × PacketLabel m) (hx : x ∈ probeChildLabels C ell p a)
      (U : Set (ComplexSpace n)) (hU : U ∈ C.labelDomains x) :
      closure R.ordinary.larger ⊆ U := by
    apply fits
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    exact ⟨x, by simpa using hx, List.mem_append_right _ hU⟩
  have trans (t : TransitionRequest m)
      (ht : t ∈ [probeChildTransition ell true p a, probeChildTransition ell false p a])
      (U : Set (ComplexSpace n)) (hU : U ∈ C.transitionDomains t) :
      closure R.ordinary.larger ⊆ U := by
    apply fits
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨t, ht, hU⟩
  have use (u : PacketDomainUse m)
      (hu : u ∈ [probeChildUse ell true p a, probeChildUse ell false p a])
      (U : Set (ComplexSpace n)) (hU : U ∈ C.useDomains u) :
      closure R.ordinary.larger ⊆ U := by
    apply fits
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨u, hu, hU⟩
  refine ⟨?_, fun U hU hn => (hn hU).elim, ?_⟩
  · intro sign α hα hnew
    rcases hnew with ⟨hx, hn⟩ | ⟨u, hu, hn, hs, hlabel⟩ | ⟨t, ht, hn, c, hc, hchild⟩
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact (hn hx).elim
      · exact coeff sign α hα hx
    · simp only [probeChildRequest, List.mem_append] at hu
      rcases hu with hu | hu
      · exact (hn hu).elim
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · subst sign
          subst α
          apply coeff _ _ hα
          simp [probeChildLabels]
        · subst sign
          subst α
          apply coeff _ _ hα
          simp [probeChildLabels]
    · simp only [probeChildRequest, List.mem_append] at ht
      rcases ht with ht | ht
      · exact (hn ht).elim
      · have hmem := probeTransitionLabels_contains C t sign α c hc hchild
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact coeff sign α hα (probeChildLabels_transition C ell p a true hmem)
        · exact coeff sign α hα (probeChildLabels_transition C ell p a false hmem)
  · intro U hnew
    rcases hnew with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
    · simp only [probeChildRequest, List.mem_append] at ht
      rcases ht with ht | ht
      · exact (hn ht).elim
      · exact trans t ht U hU
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact (hn hx).elim
      · exact label x hx U hU
    · simp only [probeChildRequest, List.mem_append] at hu
      rcases hu with hu | hu
      · exact (hn hu).elim
      · exact use u hu U hU

end Hilbert16.PackageProofs.FirstLeafProbeFamilies

import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NewItemDomainAnti
import Hilbert16.Blueprint.Pending.NewLabelAnti
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # The room-fit sidecar of a composite core from item-local domain lists

A composite core `Q` whose evaluation reads the base core `C` on the preparation `prep` of its
requests has the room-fit sidecar of `prep` when its item lists (`PacketCore.transitionDomains`,
`labelDomains`, `useDomains`) cover what the preparation generates item by item: every base
terminal label, every added requirement and every base item domain that the preparation of a later
request has beyond the preparation of the earlier one comes from an item that the later request
adds. The sidecar reads the fit on the room of the prepared request's refinement `O`, so no room
premise on the preparation is needed.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `prepare_refines := hmono`. For `prepare_roomFits`, `intro R R' O hRR' hfit hPO`
and write `hfit = ⟨_, hreq, hitems⟩`; the first request of `hfit` is `R.overlay O`, whose room and
requirements are those of `O` and whose labels, uses and transitions are those of `R`
(`PacketRequest.overlay`: `rfl`), so a new item domain of `R'` beyond `R` is one beyond `R.overlay O`.
(1) A terminal label new for `prep R'` beyond `O`: `PacketRequest.NewLabel_anti C hPO` makes it new
beyond `prep R`; `hlabels R R' hRR'` gives a new item domain of `R'` beyond `R` on `Q`; `hitems`.
(2) `U ∈ (prep R').ordinaryDomainRequirements`, `U ∉ O…`. If `U ∈ R'.ordinaryDomainRequirements`, then
`hreq U` (the requirements of `R.overlay O` are those of `O`). Otherwise `U ∉ (prep R)…` (the
requirement component of `hPO`, the last component of `Refines`), so `hrequirements R R' hRR'` and
`hitems`.
(3) A new item domain of `prep R'` beyond `O` on `C`: `PacketRequest.NewItemDomain_anti C hPO`,
then `hbase R R' hRR'` and `hitems`. -/
/-- A composite core whose item lists cover what a monotone preparation generates item by item has
the room-fit sidecar of that preparation.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,95–127,280–313. -/
theorem preparationRoomFit_of_itemDomains {C Q : PacketCore Tag F n b}
    (prep : PacketRequest m n k b → PacketRequest m n k b)
    (hmono : ∀ R R' : PacketRequest m n k b, R.Refines R' → (prep R).Refines (prep R'))
    (hlabels : ∀ R R' : PacketRequest m n k b, R.Refines R' →
      ∀ (sign : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m),
        PacketRequest.NewLabel C (prep R) (prep R') sign α →
          PacketRequest.NewItemDomain Q R R' (C.coefficient sign (α.terminalExponent hα)).domain)
    (hrequirements : ∀ R R' : PacketRequest m n k b, R.Refines R' →
      ∀ U ∈ (prep R').ordinaryDomainRequirements, U ∉ (prep R).ordinaryDomainRequirements →
        U ∉ R'.ordinaryDomainRequirements → PacketRequest.NewItemDomain Q R R' U)
    (hbase : ∀ R R' : PacketRequest m n k b, R.Refines R' → ∀ U : Set (ComplexSpace n),
      PacketRequest.NewItemDomain C (prep R) (prep R') U → PacketRequest.NewItemDomain Q R R' U) :
    PreparationRoomFit C Q prep := by
  refine ⟨hmono, ?_⟩
  intro R R' O hRR' hfit hPO
  unfold OrdinaryRoomFits at hfit ⊢
  obtain ⟨-, hreq, hitem⟩ := hfit
  refine ⟨?_, ?_, ?_⟩
  · intro sign α h hnew
    exact hitem _ (hlabels R R' hRR' sign α h (PacketRequest.NewLabel_anti C hPO hnew))
  · intro U hU hUO
    by_cases hR' : U ∈ R'.ordinaryDomainRequirements
    · exact hreq U hR' hUO
    · have hUR : U ∉ (prep R).ordinaryDomainRequirements := fun hmem =>
        hUO (hPO.2.2.2.2.2.2.2.2.2.2.2.2.2 U hmem)
      exact hitem U (hrequirements R R' hRR' U hU hUR hR')
  · intro U hU
    exact hitem U (hbase R R' hRR' U (PacketRequest.NewItemDomain_anti C hPO hU))

end Hilbert16.Blueprint

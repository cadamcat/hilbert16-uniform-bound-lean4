import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Requested occurrences of the factors of a tail product

Source: 03-separation.tex:91–147 and 04-calculus.tex:245–313,407–429.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

open private reachable_coord prodFiber_reachable
  from Hilbert16.OwningSymbols.Pending.FactorRequests

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R W : PacketRequest m n k b} {p : Fin m} {π π' : Space p.val}
  {V₁ V₂ : PacketAtlas Tag F n b}

/-- At the root the sole possible pair consists of the two normal prefixes.
Source: 04-calculus.tex:245–268. -/
theorem product_root_pair_unique (h₁ : NormalAtlas p π V₁)
    (h₂ : NormalAtlas p π' V₂) {sign : Bool} {q : Space p.val × Space p.val}
    (hq : q ∈ prodFiber V₁ V₂ sign p.castSucc (π + π')) : q = (π, π') := by
  obtain ⟨hl, hr⟩ := prodFiber_reachable V₁ V₂ sign p.castSucc (π + π') hq
  exact Prod.ext (funext fun l => reachable_coord h₁ hl (l := l) l.isLt)
    (funext fun l => reachable_coord h₂ hr (l := l) l.isLt)

open Classical in
/-- Each listed product label requests the two members of every pair.
The extra prefix roots are supplied by the two tail requests themselves.
Source: 04-calculus.tex:245–268,280–304. -/
theorem product_factor_listed (h₁ : NormalAtlas p π V₁)
    (h₂ : NormalAtlas p π' V₂) (left : Bool) {sign : Bool} {d : Fin (m+1)}
    {μ : Space d.val} {q : Space d.val × Space d.val}
    (hq : q ∈ prodFiber V₁ V₂ sign d μ)
    (h : (sign, ⟨d, μ⟩) ∈ (tailRequested p (π + π') R).labels) :
    (sign, ⟨d, if left then q.1 else q.2⟩) ∈
      (tailRequested p (if left then π else π') (factorRequest V₁ V₂ left R)).labels := by
  rcases Finset.mem_union.mp h with hl | hr
  · refine Finset.mem_union_left _ ?_
    exact Finset.mem_biUnion.mpr ⟨(sign, ⟨d, μ⟩), hl, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
  · have eq : (⟨d, μ⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      exact hr.elim (congrArg Prod.snd) (congrArg Prod.snd)
    obtain ⟨hd, hm⟩ := Sigma.ext_iff.mp eq
    change d = p.castSucc at hd
    subst d
    have e : μ = π + π' := eq_of_heq hm
    subst μ
    rw [product_root_pair_unique h₁ h₂ hq]
    exact tailRequested_root p _ _ sign

/-- A requested factor has the same owner even when requested only
on the preceding fringe. Source: 03-separation.tex:132–147 and
04-calculus.tex:101–109,245–268,280–304. -/
theorem product_factor_requested (h₁ : NormalAtlas p π V₁)
    (h₂ : NormalAtlas p π' V₂) (left : Bool) {sign : Bool} {d : Fin (m+1)}
    {μ : Space d.val} {q : Space d.val × Space d.val}
    (hq : q ∈ prodFiber V₁ V₂ sign d μ)
    (h : (tailRequested p (π + π') R).RequestedMainLabel sign ⟨d, μ⟩) :
    (tailRequested p (if left then π else π') (factorRequest V₁ V₂ left R)).RequestedMainLabel
      sign ⟨d, if left then q.1 else q.2⟩ := by
  classical
  rcases h with hl | ⟨v, hv, hb, hs, he, ho⟩
  · exact Or.inl (product_factor_listed h₁ h₂ left hq hl)
  · rcases v with ⟨sg, lab, bg, owner, region⟩
    dsimp only at hs he hb
    subst sg lab bg
    let out : PacketDomainUse m := ⟨sign, ⟨d, if left then q.1 else q.2⟩, none, owner, region⟩
    refine Or.inr ⟨out, ?_, rfl, rfl, rfl, ho⟩
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hv, ?_⟩)
    exact List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩

/-- The factor raw is demanded at the particular point at which the
convolution is evaluated. Source: 03-separation.tex:91–147 and
04-calculus.tex:101–109,245–268,280–304. -/
theorem product_factor_demand (h₁ : NormalAtlas p π V₁)
    (h₂ : NormalAtlas p π' V₂) (left : Bool) {sign : Bool} {d : Fin (m+1)}
    {μ : Space d.val} {q : Space d.val × Space d.val}
    (hq : q ∈ prodFiber V₁ V₂ sign d μ) {T : PacketTest F n b W} {z : ℂ}
    (h : T.MainDemandAt (tailRequested p (π + π') R) sign ⟨d, μ⟩ z) :
    T.MainDemandAt (tailRequested p (if left then π else π') (factorRequest V₁ V₂ left R))
      sign ⟨d, if left then q.1 else q.2⟩ z := by
  classical
  rcases h with ⟨j, α, heq, hl, hz⟩ | ⟨v, hv, hb, hs, he, ho, hr⟩
  · have lab := product_factor_listed h₁ h₂ left hq hl
    have ed : d = j.castSucc := congrArg Sigma.fst heq
    subst d
    exact Or.inl ⟨j, _, rfl, lab, hz⟩
  · rcases v with ⟨sg, lab, bg, owner, region⟩
    dsimp only at hs he hb
    subst sg lab bg
    let out : PacketDomainUse m := ⟨sign, ⟨d, if left then q.1 else q.2⟩, none, owner, region⟩
    refine Or.inr ⟨out, ?_, rfl, rfl, rfl, ho, hr⟩
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hv, ?_⟩)
    exact List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩

/-- In a terminal coefficient the two listed terminal factors are
read on their own domains. Source: 04-calculus.tex:245–268,407–415. -/
theorem product_factor_loss_demand (h₁ : NormalAtlas p π V₁)
    (h₂ : NormalAtlas p π' V₂) (left : Bool) {sign : Bool} {d : Fin (m+1)}
    {μ : Space d.val} {q : Space d.val × Space d.val}
    (hq : q ∈ prodFiber V₁ V₂ sign d μ) {T : PacketTest F n b W} {z : ℂ}
    (h : T.MainLossDemandAt (tailRequested p (π + π') R) sign ⟨d, μ⟩ z) :
    T.MainLossDemandAt (tailRequested p (if left then π else π') (factorRequest V₁ V₂ left R))
      sign ⟨d, if left then q.1 else q.2⟩ z := by
  rcases h with h | ⟨hd, hl⟩
  · exact Or.inl (product_factor_demand h₁ h₂ left hq h)
  · exact Or.inr ⟨hd, product_factor_listed h₁ h₂ left hq hl⟩

/-- Preparing the two additional prefix roots before taking fibers
creates no further demand. All use sites and transitions stay fixed.
Source: 04-calculus.tex:245–268,280–304. -/
theorem product_factor_request_at (h₁ : NormalAtlas p π V₁)
    (h₂ : NormalAtlas p π' V₂) (left : Bool) {sign : Bool} {α : PacketLabel m}
    {T : PacketTest F n b W} {z : ℂ}
    (h : T.MainDemandAt (factorRequest V₁ V₂ left (tailRequested p (π + π') R)) sign α z) :
    T.MainDemandAt (tailRequested p (if left then π else π') (factorRequest V₁ V₂ left R))
      sign α z := by
  classical
  rcases h with ⟨j, a, eq, hl, hz⟩ | hu
  · refine Or.inl ⟨j, a, eq, ?_, hz⟩
    rw [factorRequest] at hl
    obtain ⟨⟨sg, d, μ⟩, hμ, hh⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hh
    rw [← he]
    exact product_factor_listed h₁ h₂ left (sign := sg) (d := d) (μ := μ) hq hμ
  · exact Or.inr hu

end Hilbert16.OwningSymbols
